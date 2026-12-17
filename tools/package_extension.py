"""Identify the exact package extension used to import the Rogers–Ramanujan theorems.

Both files must make the recorded transition together under the original toolchain.
This only permits a new compilation to be compared with a historical compilation.
Its declaration and axiom checks still have to pass.
"""

FILES = {
    "lean/lakefile.toml": ("af3801a45f1b304334ea070e6d02012250f34d2987fe09bbd9611f057a43f258",
                           "948f5644e708677ad28029b43c8378a8b2b5647da67bb3c388951d9a02d15de4"),
    "lean/lake-manifest.json": ("1f0d0ab2f2792ebe28739200d4beec7946772af96ef110d83416a71accc9d522",
                                "e6ebdf7ba57bb812596743b5154eb2e524376d3fe84368df6611322ed4d9cf9f"),
}
TOOLCHAIN = "lean/lean-toolchain"
COMPILER = "582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a"


def exact_extension(old, new):
    return (old.get(TOOLCHAIN) == new.get(TOOLCHAIN) == COMPILER
            and all((old.get(p), new.get(p)) == pair for p, pair in FILES.items()))
