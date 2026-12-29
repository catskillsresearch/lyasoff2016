#!/usr/bin/env python3
# Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
"""Build the flat Hexagon LaTeX source package lyasoff2016-hexagon.zip.

Hexagon compiles an uploaded zip with pdfLaTeX + BibTeX (no shell-escape), wants a
flat archive (no subdirectories, at most 99 files, no file over 4 MiB) and times out
on slow builds.  Starting from the generated arxiv.tex (run
scripts/build_arxiv_tex.sh, or the TeX stage of scripts/build_arxiv_pdf.sh, first),
this script

  * drops every printed Lean listing.  Each module keeps a hyperlink to its
    .lean file in the Palomar Archive snapshot below.  A listing that covered
    only part of a file becomes a link with a #Lstart-Lend anchor on the
    archived line numbers;
  * rewrites the relative ../../Lyasoff2016/*.lean links to those archive URLs;
  * removes the now-unused listings machinery;
  * rewrites figures/<name>.pdf (or .png) to the flat <name>.pdf / <name>.png;
  * writes hexagon/lyasoff2016.tex next to the figures and references.bib,
    and zips that directory flat to lyasoff2016-hexagon.zip.

arxiv.tex, Asian.pdf and the Lean sources are not modified.  Source-paper quote
boxes are left unchanged.

Before packaging, every linked path is checked against the Palomar Archive
commit, and each listing is aligned to that archived file.  A missing path or a
listing line that cannot be aligned stops the build.

Usage: python3 scripts/build_hexagon.py
"""
from __future__ import annotations

import re
import shutil
import subprocess
import sys
import zipfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SCRIPTS = Path(__file__).resolve().parent
TEX = ROOT / "arxiv.tex"
OUT_DIR = ROOT / "hexagon"
MAIN = "lyasoff2016.tex"
ZIP = ROOT / "lyasoff2016-hexagon.zip"
MAX_FILES = 99
MAX_FILE_BYTES = 4 * 1024 * 1024

ARCHIVE = (
    "https://github.com/PalomarArchive/"
    "catskillsresearch--lyasoff2016--8ca0f2d743aa"
)
ARCHIVE_COMMIT = "2c80684d62f4c38762b01519a0cc983d11951bb2"
ARCHIVE_GIT = ARCHIVE + ".git"
BLOB = f"{ARCHIVE}/blob/{ARCHIVE_COMMIT}/"
CACHE = ROOT / ".cache" / "palomar-lyasoff2016"

sys.path.insert(0, str(SCRIPTS))
from lean_listing_sanitize import sanitize_lean_for_arxiv  # noqa: E402

FIG_RE = re.compile(
    r"(\\includegraphics(?:\[[^\]]*\])?\{)figures/([^}]+\.(?:pdf|png|jpe?g))\}",
    re.IGNORECASE,
)
HREF_RE = re.compile(
    r"\\href\{\.\./\.\./(Lyasoff2016/[^}]+\.lean)\}\{([^}]*)\}"
)
LISTING_BLOCK_RE = re.compile(
    r"(?:\\noindent\\textcolor\{green!40!black\}\{\\textbf\{Lean 4 source "
    r"\(lines [^}]*\)\}\}\\par\\vspace\{[^}]*\}\n)?"
    r"\\lstinputlisting\[([^\]]*)\]\{lean-listings/([^}]+)\}\n?"
)


def die(msg: str) -> None:
    sys.exit("build_hexagon: " + msg)


def ensure_archive() -> Path:
    if (CACHE / ".git").is_dir():
        head = subprocess.check_output(
            ["git", "-C", str(CACHE), "rev-parse", "HEAD"], text=True
        ).strip()
        if head == ARCHIVE_COMMIT:
            return CACHE
        shutil.rmtree(CACHE)
    CACHE.parent.mkdir(parents=True, exist_ok=True)
    subprocess.check_call(
        ["git", "clone", "--quiet", "--no-checkout", ARCHIVE_GIT, str(CACHE)]
    )
    subprocess.check_call(
        ["git", "-C", str(CACHE), "checkout", "--quiet", ARCHIVE_COMMIT]
    )
    head = subprocess.check_output(
        ["git", "-C", str(CACHE), "rev-parse", "HEAD"], text=True
    ).strip()
    if head != ARCHIVE_COMMIT:
        die(f"archive checkout is {head}, expected {ARCHIVE_COMMIT}")
    return CACHE


def listing_lines(path: Path) -> list[str]:
    lines = path.read_text(encoding="utf-8").split("\n")
    if lines and lines[-1] == "":
        lines = lines[:-1]
    return lines


def align_listing(archive_text: str, listing: list[str], rel: str) -> list[int]:
    """Map each listing line to a 1-based line number in the archived file."""
    archive_lines = archive_text.split("\n")
    if archive_lines and archive_lines[-1] == "":
        archive_lines = archive_lines[:-1]
    sanitized = [
        sanitize_lean_for_arxiv(line, source_name=rel) for line in archive_lines
    ]
    mapping: list[int] = []
    ai = 0
    for listing_line in listing:
        found = False
        while ai < len(sanitized):
            if sanitized[ai] == listing_line:
                mapping.append(ai + 1)
                ai += 1
                found = True
                break
            # The Markdown pipeline drops some blank lines from the listing.
            if sanitized[ai].strip() == "" and listing_line.strip() != "":
                ai += 1
                continue
            # Copyright header and other leading lines precede the listing.
            if not mapping:
                ai += 1
                continue
            die(
                f"{rel}: listing line does not match archive line {ai + 1}: "
                f"{listing_line!r} vs {sanitized[ai]!r}"
            )
        if not found:
            die(f"{rel}: listing line not found in archived file: {listing_line!r}")
    return mapping


def parse_range(opts: str, line_count: int) -> tuple[int, int, bool]:
    first, last = 1, line_count
    partial = False
    for opt in (o.strip() for o in opts.split(",") if o.strip()):
        key, _, value = opt.partition("=")
        if key.strip() == "firstline":
            first = int(value)
            partial = True
        elif key.strip() == "lastline":
            last = int(value)
            partial = True
    if first < 1 or last > line_count or first > last:
        die(f"listing range {first}-{last} is outside 1-{line_count}")
    if first == 1 and last == line_count:
        partial = False
    return first, last, partial


def drop_listings_preamble(tex: str) -> str:
    start = tex.find("% Keyword / tactic / sort colors from the official Lean")
    end_marker = "\\lstset{style=leanbox}\n"
    end = tex.find(end_marker, start)
    if start < 0 or end < 0:
        die("listings preamble block not found")
    tex = tex[:start] + tex[end + len(end_marker) :]
    if tex.count("\\usepackage{listings}\n") != 1:
        die("\\usepackage{listings} not found exactly once")
    return tex.replace("\\usepackage{listings}\n", "")


def main() -> int:
    if not TEX.is_file():
        die(
            "arxiv.tex not found; run scripts/build_arxiv_tex.sh "
            "(or bash scripts/build_arxiv_pdf.sh) first"
        )
    archive = ensure_archive()
    tex = TEX.read_text(encoding="utf-8")

    listing_to_rel: dict[str, str] = {}
    current_rel: str | None = None
    for line in tex.splitlines():
        href = HREF_RE.search(line)
        if href:
            current_rel = href.group(1)
        listing = re.search(r"lean-listings/([^}]+)", line)
        if listing:
            if current_rel is None:
                die(f"{listing.group(1)} has no preceding Lean path link")
            prev = listing_to_rel.get(listing.group(1))
            if prev is not None and prev != current_rel:
                die(f"{listing.group(1)} maps to both {prev} and {current_rel}")
            listing_to_rel[listing.group(1)] = current_rel

    maps: dict[str, list[int]] = {}
    skipped_blanks = 0
    for listing_name, rel in sorted(listing_to_rel.items()):
        archived = archive / rel
        if not archived.is_file():
            die(f"missing in archive commit {ARCHIVE_COMMIT}: {rel}")
        listing_path = ROOT / "lean-listings" / listing_name
        if not listing_path.is_file():
            die(f"missing listing {listing_path.relative_to(ROOT)}")
        listing = listing_lines(listing_path)
        archive_text = archived.read_text(encoding="utf-8")
        mapping = align_listing(archive_text, listing, rel)
        maps[listing_name] = mapping

    n_links = 0

    def retarget(m: re.Match[str]) -> str:
        nonlocal n_links
        rel, label = m.group(1), m.group(2)
        if not (archive / rel).is_file():
            die(f"missing in archive commit {ARCHIVE_COMMIT}: {rel}")
        n_links += 1
        return "\\href{" + BLOB + rel + "}{" + label + "}"

    tex, n_href = HREF_RE.subn(retarget, tex)

    n_lst = 0
    n_partial = 0

    def replace_listing(m: re.Match[str]) -> str:
        nonlocal n_lst, n_links, n_partial
        listing_name = m.group(2)
        rel = listing_to_rel.get(listing_name)
        if rel is None:
            die(f"unmapped listing {listing_name}")
        listing = listing_lines(ROOT / "lean-listings" / listing_name)
        first, last, partial = parse_range(m.group(1), len(listing))
        mapping = maps[listing_name]
        n_lst += 1
        n_links += 1
        if partial:
            n_partial += 1
            start, end = mapping[first - 1], mapping[last - 1]
            # hyperref treats a raw # as a TeX parameter.
            url = f"{BLOB}{rel}\\#L{start}-L{end}"
            label = f"{rel} lines {start}--{end}"
        else:
            url = BLOB + rel
            label = rel
        return (
            "\\medskip\\noindent\\textbf{\\href{"
            + url
            + "}{"
            + label.replace("_", "\\_")
            + "}}\\par\\smallskip\n"
        )

    tex, n_replaced = LISTING_BLOCK_RE.subn(replace_listing, tex)
    if n_replaced != n_lst or n_lst == 0:
        die("listing replacement count mismatch")

    # The original path link no longer needs to be glued to a listing.
    tex = tex.replace("\\\\*\\nopagebreak\n", "\\par\\smallskip\n")

    tex = drop_listings_preamble(tex)

    figs: list[str] = []

    def fig(m: re.Match[str]) -> str:
        if m.group(2) not in figs:
            figs.append(m.group(2))
        return m.group(1) + m.group(2) + "}"

    tex, n_fig = FIG_RE.subn(fig, tex)

    for bad in (
        "lean-listings/",
        "figures/",
        "lstinputlisting",
        "lstlisting",
        "Lean 4 source",
        "\\usepackage{listings}",
        "../../Lyasoff2016/",
        "\\input{",
        "\\include{",
    ):
        if bad in tex:
            die(f"leftover in Hexagon tex: {bad}")

    if OUT_DIR.exists():
        shutil.rmtree(OUT_DIR)
    OUT_DIR.mkdir()
    (OUT_DIR / MAIN).write_text(tex, encoding="utf-8")
    for f in figs:
        src = ROOT / "figures" / f
        if not src.is_file():
            die(f"missing figure {src.relative_to(ROOT)}")
        shutil.copy2(src, OUT_DIR / f)
    shutil.copy2(ROOT / "references.bib", OUT_DIR / "references.bib")

    files = sorted(p for p in OUT_DIR.iterdir() if p.is_file())
    if any(p.is_dir() for p in OUT_DIR.iterdir()):
        die("hexagon staging directory is not flat")
    if len(files) > MAX_FILES:
        die(f"{len(files)} files exceeds Hexagon's limit of {MAX_FILES}")
    for p in files:
        if p.stat().st_size > MAX_FILE_BYTES:
            die(f"{p.name} is larger than 4 MiB")
    with zipfile.ZipFile(ZIP, "w", zipfile.ZIP_DEFLATED) as z:
        for p in files:
            z.write(p, p.name)
    print(
        f"replaced {n_lst} listings ({n_partial} partial) with archive links; "
        f"retargeted {n_href} path links; {n_links} archive links total; "
        f"flattened {n_fig} figure references ({len(figs)} figures)"
    )
    print(
        f"archive {ARCHIVE_COMMIT}: {len(listing_to_rel)} files aligned; "
        f"listings omit copyright headers and some blank lines"
    )
    print(f"wrote {ZIP.relative_to(ROOT)} ({ZIP.stat().st_size} bytes, {len(files)} files)")
    largest = max(files, key=lambda p: p.stat().st_size)
    print(f"largest file: {largest.name} ({largest.stat().st_size} bytes)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
