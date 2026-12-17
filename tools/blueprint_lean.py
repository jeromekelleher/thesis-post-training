"""Read Lean sources as text: find declarations, and digest what each one states.

This is a parser for the plain style of the Thesis modules. It serves two purposes. It gives
links a file and line, and it tells `approvals.json` when the text of a statement has changed.
Proofs and axioms are checked by Lean itself, in tools/audit_blueprint.py.
"""
import functools
import hashlib
import re


class Problem(Exception):
    """An input contradicts another input, so no view of it would be reliable."""


def require(condition, message):
    if not condition:
        raise Problem(message)


def sha(text):
    return hashlib.sha256(text if isinstance(text, bytes) else text.encode()).hexdigest()


TOKEN = re.compile(r"""/-|-/|--[^\n]*|(?<![\w.])r(?P<hashes>#*)"|(?<![\w'])'(?:\\.[^']*|[^\\'\n])'|"(?:\\.|[^"\\])*(?:"|\Z)""", re.S)
BOUNDARY = re.compile(r"/-|-/")


@functools.lru_cache(maxsize=512)
def strip_lean(text, strings=True):
    """Blank out comments and, optionally, the contents of string literals. Keep every newline."""
    def newlines(part):
        return "\n" * part.count("\n")

    out, position = [], 0
    while token := TOKEN.search(text, position):
        out.append(text[position:token.start()])
        found, position = token[0], token.end()
        if found == "/-":
            depth = 1
            while depth and (boundary := BOUNDARY.search(text, position)):
                depth += 1 if boundary[0] == "/-" else -1
                position = boundary.end()
            position = len(text) if depth else position
            out.append(newlines(text[token.start():position]))
        elif found == "-/":
            out.append(found)
        elif found.startswith("--"):
            pass
        elif token["hashes"] is not None:
            end = text.find('"' + token["hashes"], position)
            position = len(text) if end < 0 else end + 1 + len(token["hashes"])
            literal = text[token.start():position]
            out.append('"' + newlines(literal) + '"' if strings else literal)
        elif found[0] == "'":
            # A character literal such as '"' does not open a string.
            out.append("' '" if strings else found)
        else:
            out.append('"' + newlines(found) + '"' if strings else found)
    return "".join(out) + text[position:]


# A quick check only. The Lean audit decides which axioms a declaration uses.
BANNED = re.compile(r"\b(?:sorry|sorryAx|admit|native_decide|axiom)\b|\bdecide\s*\+native\b"
                    r"|^\s*(?:·\s*)?stop\s*$", re.M)
PREFIX = r"^\s*(?:(?:open\b[^\n]*?|set_option\s+\S+\s+\S+|variable\b[^\n]*?)\s+in\s+)*"
MODIFIERS = PREFIX + r"(?:@\[[^\]]*\]\s*)*((?:(?:public|private|protected|noncomputable|partial|unsafe|meta)\s+)*)"
SCOPE = re.compile(MODIFIERS + r"(namespace|section|mutual|end)\b[ \t]*(\S*)")
DECLARATION = re.compile(MODIFIERS + r"(theorem|lemma|def|abbrev|structure|inductive|class|opaque|axiom|instance)"
                         r"\s+(?!extends\b)([^\s:({\[]+)")
COMMAND = re.compile(r"(?:@\[|#|(?:theorem|lemma|def|abbrev|structure|inductive|class|opaque|axiom|instance|namespace"
                     r"|section|end|open|variable|universe|mutual|example|set_option|attribute|private|public|protected"
                     r"|noncomputable|partial|unsafe|meta|local|scoped|macro|syntax|notation|run_cmd|deriving|import"
                     r"|include|omit|module)\b)")


def module_path(module):
    return "lean/" + module.replace(".", "/") + ".lean"


def head(text):
    """The statement of a theorem, without its proof. Returns the whole text when unsure."""
    depth = 0
    for i, c in enumerate(text):
        depth += (c in "([{⟨") - (c in ")]}⟩")
        if depth == 0 and (text.startswith(":=", i) or re.match(r"\n\s+\| ", text[i:i+40])):
            return text if re.search(r"\b(?:let|have)\b", text[:i]) else text[:i]
    return text


@functools.lru_cache(maxsize=512)
def parse_module(path, text, quick_check=True):
    """Return [(qualified name, declaration)] for one file."""
    code = strip_lean(text)
    banned = BANNED.search(code)
    require(not (quick_check and banned), f"{path} contains {banned and ' '.join(banned[0].split())}")
    lines, full = code.splitlines(), strip_lean(text, strings=False).splitlines()
    # Each scope holds its namespace and the variable and open commands that apply inside it.
    scopes, found = [("", [])], []

    def extent(start):
        end = start + 1
        while end < len(lines) and not COMMAND.match(lines[end]):
            end += 1
        return end

    local_commands = []
    for i, line in enumerate(lines):
        if re.search(r"\bin\s*$", line) and re.match(r"(?:open|variable|set_option|attribute|include|omit)\b", line):
            local_commands.append(full[i])
            continue
        if match := SCOPE.match(line):
            if match[2] == "end":
                require(len(scopes) > 1, f"unbalanced end at {path}:{i + 1}")
                scopes.pop()
            else:
                scopes.append((match[3] if match[2] == "namespace" else "", []))
        elif match := DECLARATION.match(line):
            modifiers, kind, name = match.groups()
            name = re.sub(r"\.$", "", name)  # foo.{u} leaves a trailing dot
            body = "\n".join(full[i:extent(i)])
            context = [c for _, commands in scopes for c in commands] + local_commands
            stated = head(body) if kind in ("theorem", "lemma") else body
            found.append((".".join([s for s, _ in scopes if s] + [name]), dict(
                kind=kind, file=path, line=i + 1, private="private" in modifiers.split(),
                digest=sha("\n".join(" ".join(x.split()) for x in [*context, stated])))))
        elif re.match(r"(?:variable|open|universe|include|omit|local|scoped|notation|attribute|set_option)\b", line) and not re.search(r"\bin\s*$", line):
            scopes[-1][1].append("\n".join(full[i:extent(i)]))
        if line.strip() and not line.startswith((" ", "\t")):
            local_commands = []
    return found


def lean_library(read, quick_check=True, roots=("Thesis",)):
    """Follow the imports of lean/Thesis.lean. `read` maps a repository path to text or None."""
    declarations, modules, files, queue = {}, {}, {}, list(roots)
    while queue:
        module = queue.pop()
        if module in modules:
            continue
        path = module_path(module)
        text = read(path)
        require(text is not None, f"Lean module {module} is imported but {path} is missing")
        files[path] = sha(text)
        queue += re.findall(r"^\s*(?:public |meta )*import (?:all )?(Thesis\S*)", strip_lean(text), re.M)
        modules[module] = []
        for name, declaration in parse_module(path, text, quick_check):
            # A private name can repeat across modules, and nothing links to it.
            if declaration["private"]:
                declarations.setdefault(name, declaration)
                continue
            old = declarations.get(name)
            require(not old or old["private"], f"{name} is declared in {old and old['file']} and {path}")
            declarations[name] = declaration
            modules[module].append(name)
    return declarations, modules, files
