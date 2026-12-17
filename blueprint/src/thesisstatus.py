"""plasTeX package for the thesis blueprint's review states and its two graphs.

leanblueprint colours nodes by \\leanok, which has no state for a formalized statement that
the author has yet to review. This package colours nodes by the inventory's review state,
links declarations to the source files, and writes the candidate references as a second page.
"""
from pathlib import Path

import plastexdepgraph
from jinja2 import Template
from plasTeX import Command
from plasTeX.PackageResource import PackagePreCleanupCB, PackageTemplateDir
from plastexdepgraph.Packages.depgraph import DepGraph, item_kind

HERE = Path(__file__).resolve().parent
GRAPH_PAGE = Path(plastexdepgraph.__file__).parent / "templates/dep_graph.html"
CANDIDATE_PAGE = "dep_graph_candidates.html"
# key: (name, border, fill, graphviz style, meaning)
STATES = {
    "accepted": ("Accepted", "#146c43", "#a6dfbf", "filled",
                 "the author approved the reading and the linked Lean statements elaborate to what they did then"),
    "unreviewed": ("Unreviewed", "#9a5b00", "#ffd899", "filled",
                   "Lean declarations are linked and no current author approval covers the reading"),
    "partial": ("Partial", "#0b5394", "#b7d7f5", "filled",
                "the approval, the review or the Lean coverage extends to part of the item"),
    "bounded": ("Bounded", "#6a3d9a", "#dccbee", "filled",
                "finite evaluation over a stated range only"),
    "indexed": ("Still indexed", "#666666", "#ffffff", "filled,dashed",
                "source item with no Lean declaration linked in the inventory"),
}
SHAPES = {"definition": "box", "algorithm": "component", "tablerow": "note",
          "workedexample": "note", "prose": "note", "sourceequation": "note"}


class reviewstatus(Command):
    r"""\reviewstatus{key}{detail}"""
    args = "key:str self"

    def digest(self, tokens):
        Command.digest(self, tokens)
        self.state = STATES[self.attributes["key"].strip()]
        self.parentNode.setUserData("review_status", self.attributes["key"].strip())


class leansource(Command):
    r"""\leansource{declaration}{url}"""
    args = "decl:str url:url"

    def digest(self, tokens):
        Command.digest(self, tokens)
        self.target = self.attributes["url"].textContent
        urls = self.ownerDocument.userdata.setdefault("lean_source_urls", {})
        urls[self.attributes["decl"].strip()] = self.target


class candidates(Command):
    r"""\candidates{labels list}"""
    args = "labels:list:nox"

    def digest(self, tokens):
        Command.digest(self, tokens)
        self.parentNode.setUserData("candidates", [x.strip() for x in self.attributes["labels"]])


class SourceGraph(DepGraph):
    """A graph restricted to connected nodes, written in a fixed order."""

    def __init__(self, document, statement_edges, proof_edges, styles):
        super().__init__()
        self.document = document
        self.edges, self.proof_edges, self.styles = set(statement_edges), set(proof_edges), styles
        self.nodes = {node for edge in self.edges | self.proof_edges for node in edge}

    def to_dot(self, shapes):
        from pygraphviz import AGraph
        graph = AGraph(directed=True, strict=False, bgcolor="transparent")
        graph.graph_attr.update(rankdir="LR")
        graph.node_attr.update(penwidth="1.8")
        graph.edge_attr.update(arrowhead="vee")
        for node in sorted(self.nodes, key=lambda n: n.id):
            _, border, fill, style, _ = STATES[node.userdata["review_status"]]
            graph.add_node(node.id, label=node.id, shape=SHAPES.get(item_kind(node), "ellipse"),
                           color=border, fillcolor=fill, style=style)
        for edges, style in ((self.edges, self.styles[0]), (self.proof_edges, self.styles[1])):
            for s, t in sorted(edges, key=lambda e: (e[0].id, e[1].id)):
                graph.add_edge(s.id, t.id, style=style)
        return graph


def legend(*extra):
    shapes = [("Boxes", "definitions"), ("Components", "algorithm listings"),
              ("Notes", "table rows, worked examples and prose claims"),
              ("Ellipses", "theorems, lemmas and corollaries")]
    states = [(f'<span class="status-badge status-{key}">{state[0]}</span>', state[4])
              for key, state in STATES.items()]
    return shapes + states + list(extra)


# The marks replace leanblueprint's single check mark, which does not tell a statement from its proof.
BADGE_TPL = Template("""
    {% if obj.userdata.review_status %}
    <span class="status-badge status-{{ obj.userdata.review_status }}">{{ obj.ownerDocument.userdata.review_states[obj.userdata.review_status][0] }}</span>
    {% endif %}
    {% if obj.userdata.leanok %}
    <span class="formalized formalized-statement">✓ statement in Lean</span>
    {% endif %}
    {% if obj.userdata.proved_by and obj.userdata.proved_by.userdata.leanok %}
    <span class="formalized formalized-proof">✓ proof in Lean</span>
    {% endif %}
""")


def ProcessOptions(options, document):
    document.userdata["review_states"] = STATES
    document.addPackageResource(PackageTemplateDir(path=HERE / "templates"))
    document.userdata["thm_header_extras_tpl"] = [BADGE_TPL]
    document.rendererdata["html5"]["extra_toc_items"].append(
        {"text": "Candidate references", "url": CANDIDATE_PAGE})

    def replace_graphs():
        data = document.userdata["dep_graph"]
        original = data["graphs"][document]
        nodes, urls = original.nodes, document.userdata.get("lean_source_urls", {})
        for node in nodes:
            # A declaration has no link while its source is uncommitted.
            node.userdata["lean_urls"] = [(name, urls[name]) for name, _ in node.userdata["lean_urls"] if name in urls]
        data["graphs"][document] = SourceGraph(
            document, original.edges, original.proof_edges, ("dashed", "solid"))
        labels = document.context.labels
        document.userdata["candidate_graph"] = SourceGraph(
            document, {(labels[ref], node) for node in nodes
                       for ref in node.userdata.get("candidates", [])}, set(), ("dotted", "dotted"))
        data["legend"] = legend(
            ("Solid edges", "inspected dependency of a proof"),
            ("Dashed edges", "inspected dependency of a definition, listing or claim"),
            ("Missing nodes", "items with no inspected dependency in either direction. "
             "The chapters list every source item."))

    def candidate_page(document):
        data = document.userdata["dep_graph"]
        graph = document.userdata["candidate_graph"]
        Template(GRAPH_PAGE.read_text()).stream(
            graph=graph, dot=graph.to_dot({}).to_string(), context=document.context,
            title="Candidate references (not inspected)",
            legend=legend(("Dotted edges", "reference found in the thesis TeX. "
                           "It has not been recorded as a proof dependency."),
                          ("Not drawn", "references to labels outside the inventory, which each item lists")),
            extra_modal_links=data.get("extra_modal_links_tpl", []),
            document=document, config=document.config).dump(CANDIDATE_PAGE)
        return [CANDIDATE_PAGE]

    # leanblueprint builds its link and status data at priority 150.
    document.addPostParseCallbacks(160, replace_graphs)
    document.addPackageResource(PackagePreCleanupCB(data=candidate_page))
