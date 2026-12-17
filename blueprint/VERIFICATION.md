# Blueprint build verification

<!-- Generated from manifest.json by tools/build_blueprint.py --build. -->

[manifest.json](manifest.json) holds the SHA-256 of 19 inputs: the blueprint sources, the generator, the hashed Python lock and the lakefile. `tools/build_blueprint.py --check` compares them with the working tree.

Tools: Python 3.12.3, uv 0.13.6 (x86_64-unknown-linux-gnu), XeTeX 3.141592653-2.6-0.999995 (TeX Live 2023/Debian). The Python packages came from [requirements.txt](requirements.txt) with their hashes checked. The system supplied Python and TeX, which are recorded and not pinned.

The package code ran with a fresh home directory, none of the caller's environment variables and a time limit. This system does not let an ordinary user disable the network, so network access was available to it. It could read files that the user can read.

The build compared the generated pages with the inventory:

- each of 123 source items appears in one chapter, with the generator's review state in its own heading and text
- review states: 9 accepted, 97 unreviewed, 9 partial, 8 bounded, 0 still indexed
- each item links to its own thesis spans and Lean declarations by name and address, and to nothing else outside the site, 233 of 233 declaration names with a link
- 8 items show a formalized mark, on the statement and on any proof, and no other item shows one
- dependency graph: 152 inspected edges, equal to the inventory
- candidate page: 51 uninspected references between items, equal to the inventory
- 156 nodes on the two graph pages have the colour and panel of their own state
- 882 links inside the site resolve to a page and anchor. External links were not requested
- the local commit 702ccf5c40 holds 4 pinned thesis source files
- the local commit 49979ed2b9 holds 50 audited Thesis Lean files
- 233 declaration links use the line numbers reported by Lean
- PDF: 60 pages, no undefined references or missing characters in the LaTeX log

Outputs: 23 site files with combined SHA-256 `e51937ad24ce10057da92fc84378833e907ec8549ed409bc6de7a78e2441bd2b`. PDF SHA-256 `6229aee9286a2a8e3186f47bacd0070029288c717d4862d149b935cdfc0a19ea`.

This build did not run Lean. [lean-audit.json](lean-audit.json) records the separate Lean run, and the generator checked its input digests. An approval or a question is shown as the ledgers and DECISIONS.md record it. The build does not judge the mathematics.
