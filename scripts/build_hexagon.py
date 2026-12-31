#!/usr/bin/env python3
# Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
"""Build the flat Hexagon LaTeX source package lyasoff2016-hexagon.zip.

Hexagon compiles an uploaded zip with pdfLaTeX + BibTeX (no shell-escape), wants a
flat archive (no subdirectories, at most 99 files, no file over 4 MiB) and times out
on slow builds.  Starting from the generated arxiv.tex (run
scripts/build_arxiv_tex.sh, or the TeX stage of scripts/build_arxiv_pdf.sh, first),
this script

  * inlines every \\lstinputlisting{lean-listings/module-N.lean} (honouring
    firstline/lastline) as a lstlisting environment with the same options, so the
    listing chunks do not count against the file limit and the Lean code is
    still printed with the same highlighting;
  * rewrites figures/<name>.pdf (or .png) to the flat <name>.pdf / <name>.png;
  * writes hexagon/lyasoff2016.tex next to the figures and references.bib,
    and zips that directory flat to lyasoff2016-hexagon.zip.

Usage: python3 scripts/build_hexagon.py
"""
from __future__ import annotations

import re
import shutil
import sys
import zipfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
TEX = ROOT / "arxiv.tex"
OUT_DIR = ROOT / "hexagon"
MAIN = "lyasoff2016.tex"
ZIP = ROOT / "lyasoff2016-hexagon.zip"
MAX_FILES = 99
MAX_FILE_BYTES = 4 * 1024 * 1024

LST_RE = re.compile(
    r"\\lstinputlisting(?:\[([^\]]*)\])?\{lean-listings/([^}]+)\}"
)
FIG_RE = re.compile(
    r"(\\includegraphics(?:\[[^\]]*\])?\{)figures/([^}]+\.(?:pdf|png|jpe?g))\}",
    re.IGNORECASE,
)


def inline_listing(m: re.Match[str]) -> str:
    opts = [o.strip() for o in (m.group(1) or "").split(",") if o.strip()]
    first, last = 1, None
    keep = []
    for o in opts:
        k, _, v = o.partition("=")
        if k.strip() == "firstline":
            first = int(v)
        elif k.strip() == "lastline":
            last = int(v)
        else:
            keep.append(o)
    listing = ROOT / "lean-listings" / m.group(2)
    if not listing.is_file():
        sys.exit(f"missing listing {listing.relative_to(ROOT)}")
    lines = listing.read_text(encoding="utf-8").split("\n")
    if lines and lines[-1] == "":
        lines = lines[:-1]
    chunk = lines[first - 1 : last]
    body = "\n".join(chunk)
    if "\\end{lstlisting}" in body:
        sys.exit(f"{m.group(2)} contains \\end{{lstlisting}}; cannot inline")
    opt = ("[" + ",".join(keep) + "]") if keep else ""
    return "\\begin{lstlisting}" + opt + "\n" + body + "\n\\end{lstlisting}"


def main() -> int:
    if not TEX.is_file():
        sys.exit(
            "arxiv.tex not found; run scripts/build_arxiv_tex.sh "
            "(or bash scripts/build_arxiv_pdf.sh) first"
        )
    tex = TEX.read_text(encoding="utf-8")
    tex = tex.replace("included in this archive as LICENSE.", "included in this archive as anc/LICENSE.")
    tex, n_lst = LST_RE.subn(inline_listing, tex)
    figs: list[str] = []

    def fig(m: re.Match[str]) -> str:
        if m.group(2) not in figs:
            figs.append(m.group(2))
        return m.group(1) + m.group(2) + "}"

    tex, n_fig = FIG_RE.subn(fig, tex)
    for bad in (
        "lean-listings/",
        "figures/",
        "\\lstinputlisting",
        "\\input{",
        "\\include{",
    ):
        if bad in tex:
            sys.exit(f"unresolved external reference left in tex: {bad}")

    if OUT_DIR.exists():
        shutil.rmtree(OUT_DIR)
    OUT_DIR.mkdir()
    (OUT_DIR / MAIN).write_text(tex, encoding="utf-8")
    for f in figs:
        src = ROOT / "figures" / f
        if not src.is_file():
            sys.exit(f"missing figure {src.relative_to(ROOT)}")
        shutil.copy2(src, OUT_DIR / f)
    shutil.copy2(ROOT / "references.bib", OUT_DIR / "references.bib")
    # Apache License 2.0 text from leanprover/lean4 at commit b35cb10, required
    # because the preamble reproduces Lean's lstlean.tex (see the notice there).
    lic = ROOT / "scripts" / "LICENSE-lean4-lstlean"
    if not lic.is_file():
        sys.exit("missing scripts/LICENSE-lean4-lstlean")
    # Hexagon accepts LICENSE files only inside a folder named anc/.
    (OUT_DIR / "anc").mkdir()
    shutil.copy2(lic, OUT_DIR / "anc" / "LICENSE")

    files = sorted(p for p in OUT_DIR.iterdir() if p.is_file())
    files += sorted(p for p in (OUT_DIR / "anc").iterdir() if p.is_file())
    if any(p.is_dir() for p in OUT_DIR.iterdir() if p.name != "anc"):
        sys.exit("hexagon staging directory is not flat apart from anc/")
    if len(files) > MAX_FILES:
        sys.exit(f"{len(files)} files exceeds Hexagon's limit of {MAX_FILES}")
    for p in files:
        if p.stat().st_size > MAX_FILE_BYTES:
            sys.exit(f"{p.name} is larger than 4 MiB")
    with zipfile.ZipFile(ZIP, "w", zipfile.ZIP_DEFLATED) as z:
        for p in files:
            z.write(p, p.relative_to(OUT_DIR).as_posix())
    print(f"inlined {n_lst} listings, flattened {n_fig} figure references ({len(figs)} figures)")
    print(f"wrote {ZIP.relative_to(ROOT)} ({ZIP.stat().st_size} bytes, {len(files)} files)")
    largest = max(files, key=lambda p: p.stat().st_size)
    print(f"largest file: {largest.name} ({largest.stat().st_size} bytes)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
