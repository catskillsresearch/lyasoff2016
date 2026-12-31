#!/usr/bin/env python3
# Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
"""Build the flat Hexagon LaTeX source package lyasoff2016-hexagon.zip.

Hexagon compiles an uploaded zip with pdfLaTeX + BibTeX (no shell-escape), wants a
flat archive (ancillary LICENSE files go in anc/; at most 99 files, no file over
4 MiB) and times out on slow builds.  Starting from the generated arxiv.tex (run
scripts/build_arxiv_tex.sh, or the TeX stage of scripts/build_arxiv_pdf.sh, first),
this script

  * replaces every Lean module's printed listings with a single hyperlink to that
    module in the Palomar Archive snapshot pinned below, after checking every
    path against that archive commit;
  * removes the listings preamble when no listing remains (otherwise keeps it
    together with anc/LICENSE);
  * rewrites figures/<name>.pdf (or .png) to the flat <name>.pdf / <name>.png;
  * writes hexagon/lyasoff2016.tex next to the figures and references.bib,
    and zips that directory flat to lyasoff2016-hexagon.zip.

arxiv.tex, Asian.pdf and the Lean sources are not modified.

Usage: python3 scripts/build_hexagon.py
"""
from __future__ import annotations

import hashlib
import re
import shutil
import subprocess
import sys
import zipfile
from pathlib import Path, PurePosixPath
from urllib.parse import quote

ROOT = Path(__file__).resolve().parent.parent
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
ARCHIVE_TREE = f"{ARCHIVE}/tree/{ARCHIVE_COMMIT}"
BLOB = f"{ARCHIVE}/blob/{ARCHIVE_COMMIT}/"
CACHE = ROOT / ".cache" / "palomar-lyasoff2016.git"

sys.path.insert(0, str(Path(__file__).resolve().parent))
from lean_listing_sanitize import sanitize_lean_for_arxiv  # noqa: E402

LST_RE = re.compile(
    r"\\lstinputlisting(?:\[([^\]]*)\])?\{lean-listings/([^}]+)\}"
)
FIG_RE = re.compile(
    r"(\\includegraphics(?:\[[^\]]*\])?\{)figures/([^}]+\.(?:pdf|png|jpe?g))\}",
    re.IGNORECASE,
)
CHUNK = (
    r"(?:\\noindent\\textcolor\{green!40!black\}\{\\textbf\{Lean 4 source "
    r"\(lines \d+--\d+\)\}\}\\par\\vspace\{[^}]*\}\n)?"
    r"\\lstinputlisting(?:\[[^\]]*\])?\{lean-listings/[^}]+\}\n"
)
MODULE_RE = re.compile(
    r"\\textbf\{\\href\{\.\./\.\./([^}]+\.lean)\}\{[^}]*\}\}\s*\n"
    r"((?:" + CHUNK + r")+)"
)
RELATIVE_LEAN_RE = re.compile(r"\\href\{\.\./\.\./([^}]+\.lean)\}\{([^}]*)\}")


def die(msg: str) -> None:
    sys.exit("build_hexagon: " + msg)


def git(*args: str) -> bytes:
    try:
        return subprocess.check_output(
            ["git", "--git-dir", str(CACHE), *args], stderr=subprocess.PIPE
        )
    except subprocess.CalledProcessError as e:
        die(
            f"git {' '.join(args)} failed: "
            + e.stderr.decode("utf-8", "replace").strip()
        )
        raise


def archive_files() -> dict[str, str]:
    """Return the regular files of the pinned archive commit and their blob IDs."""
    CACHE.parent.mkdir(parents=True, exist_ok=True)
    if not (CACHE / "HEAD").is_file():
        if CACHE.exists():
            shutil.rmtree(CACHE)
        subprocess.check_call(["git", "init", "--quiet", "--bare", str(CACHE)])
    have = subprocess.run(
        [
            "git", "--git-dir", str(CACHE), "cat-file", "-e",
            ARCHIVE_COMMIT + "^{commit}",
        ],
        stdout=subprocess.DEVNULL,
        stderr=subprocess.DEVNULL,
    )
    if have.returncode != 0:
        git("fetch", "--quiet", "--depth", "1", ARCHIVE + ".git", ARCHIVE_COMMIT)
    files: dict[str, str] = {}
    for entry in git("ls-tree", "-r", "-z", ARCHIVE_COMMIT).split(b"\0"):
        if not entry:
            continue
        meta, path = entry.decode("utf-8").split("\t", 1)
        mode, kind, sha = meta.split()
        if kind == "blob" and mode in ("100644", "100755"):
            files[path] = sha
    return files


def escape(text: str) -> str:
    table = {
        "\\": r"\textbackslash{}",
        "&": r"\&",
        "%": r"\%",
        "$": r"\$",
        "#": r"\#",
        "_": r"\_",
        "{": r"\{",
        "}": r"\}",
        "~": r"\textasciitilde{}",
        "^": r"\textasciicircum{}",
    }
    return "".join(table.get(c, c) for c in text)


def archive_url(rel: str) -> str:
    return BLOB + quote(rel, safe="/")


def replace_once(tex: str, old: str, new: str) -> str:
    if tex.count(old) != 1:
        die(f"expected exactly one occurrence of {old!r}, found {tex.count(old)}")
    return tex.replace(old, new)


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
    body = "\n".join(lines[first - 1 : last])
    if "\\end{lstlisting}" in body:
        sys.exit(f"{m.group(2)} contains \\end{{lstlisting}}; cannot inline")
    opt = ("[" + ",".join(keep) + "]") if keep else ""
    return "\\begin{lstlisting}" + opt + "\n" + body + "\n\\end{lstlisting}"


LISTINGS_USE_RE = re.compile(r"\\begin\{lstlisting\}|\\lst(?:inputlisting|listing|inline|set|Add\w*)\b|\\begin\{lstlisting\*\}")


def uses_listings(tex: str) -> bool:
    body = tex[tex.index("\\begin{document}") :]
    return bool(LISTINGS_USE_RE.search(body))


def drop_listings_preamble(tex: str) -> str:
    start = tex.find("% Keyword / tactic / sort colors from the official Lean")
    end_marker = "\\lstset{style=leanbox}\n"
    end = tex.find(end_marker, start) if start >= 0 else -1
    if start < 0 or end < 0:
        die("listings preamble block not found")
    tex = tex[:start] + tex[end + len(end_marker) :].lstrip("\n")
    tex = replace_once(tex, "\\usepackage{listings}\n", "")
    for leftover in ("lstlean", "anc/LICENSE", "\\lst", "leanbox"):
        if leftover in tex:
            die(f"leftover listings reference in Hexagon tex: {leftover}")
    return tex


def verify_module(rel: str, chunks: str, archived: dict[str, str]) -> int:
    """Check that the chunks cover one listing and agree with the archived file."""
    matches = list(LST_RE.finditer(chunks))
    if not matches:
        die(f"no listing found for {rel}")
    names = {m.group(2) for m in matches}
    if len(names) != 1:
        die(f"{rel} is followed by several different listings: {sorted(names)}")
    name = next(iter(names))
    listing = ROOT / "lean-listings" / name
    if not listing.is_file():
        die(f"missing listing {listing.relative_to(ROOT)}")
    lines = listing.read_text(encoding="utf-8").splitlines()
    expected = 1
    for m in matches:
        first, last = 1, len(lines)
        for o in (m.group(1) or "").split(","):
            k, _, v = o.partition("=")
            if k.strip() == "firstline":
                first = int(v)
            elif k.strip() == "lastline":
                last = int(v)
        if first != expected or last < first or last > len(lines):
            die(f"{rel}: listing chunks do not cover the whole module in order")
        expected = last + 1
    if expected != len(lines) + 1:
        die(f"{rel}: listing chunks do not cover the whole module")

    if rel in archived:
        data = git("cat-file", "blob", archived[rel])
        local = ROOT / rel
        if not local.is_file():
            die(f"missing local Lean file {rel}")
        blob = local.read_bytes()
        sha = hashlib.sha1(b"blob " + str(len(blob)).encode() + b"\0" + blob).hexdigest()
        if sha != archived[rel]:
            die(
                f"{rel} differs from the Palomar Archive snapshot {ARCHIVE_COMMIT}; "
                "the linked file would not match this writeup"
            )
        whole = iter(
            sanitize_lean_for_arxiv(data.decode("utf-8"), source_name=rel).splitlines()
        )
        if not all(
            any(line == candidate for candidate in whole)
            for line in lines
            if line.strip()
        ):
            # Also compare line by line, as some boundary whitespace may differ.
            separate = iter(
                sanitize_lean_for_arxiv(line, source_name=rel)
                for line in data.decode("utf-8").splitlines()
            )
            if not all(
                any(line == candidate for candidate in separate)
                for line in lines
                if line.strip()
            ):
                die(f"{rel}: listing {name} does not match the archived file")
    return len(matches)


def main() -> int:
    if not TEX.is_file():
        sys.exit(
            "arxiv.tex not found; run scripts/build_arxiv_tex.sh "
            "(or bash scripts/build_arxiv_pdf.sh) first"
        )
    archived = archive_files()
    tex = TEX.read_text(encoding="utf-8")
    tex = tex.replace("included in this archive as LICENSE.", "included in this archive as anc/LICENSE.")

    n_lst = 0
    modules: list[str] = []
    missing: list[str] = []

    def link_module(m: re.Match[str]) -> str:
        nonlocal n_lst
        rel = m.group(1)
        n_lst += verify_module(rel, m.group(2), archived)
        modules.append(rel)
        label = escape(rel).replace("/", "/\\allowbreak{}")
        if rel not in archived:
            missing.append(rel)
            print(f"warning: {rel} is not present in archive commit {ARCHIVE_COMMIT}")
            return (
                "\\par\\medskip\\noindent\\textbf{" + label + "}: "
                "this module is not present in the Palomar Archive snapshot at commit "
                + ARCHIVE_COMMIT[:7] + ".\\par\\smallskip\n"
            )
        return (
            "\\par\\medskip\\noindent\\textbf{Lean 4 source in the Palomar Archive:} "
            "\\textbf{\\href{" + archive_url(rel) + "}{" + label + "}}\\par\\smallskip\n"
        )

    tex = MODULE_RE.sub(link_module, tex)
    if not modules:
        die("no Lean modules found in arxiv.tex")

    def retarget(m: re.Match[str]) -> str:
        rel, label = m.group(1), m.group(2)
        if rel in archived:
            return "\\href{" + archive_url(rel) + "}{" + label + "}"
        return label + " (not present in the Palomar Archive snapshot)"

    tex = RELATIVE_LEAN_RE.sub(retarget, tex)

    # Keep any other (non-module) code snippets as printed listings.
    tex, _ = LST_RE.subn(inline_listing, tex)

    names = ["Lyasoff2016/TableParams.lean", "Lyasoff2016/TableClassical.lean",
             "Lyasoff2016/TableClaim.lean"]
    for name in names:
        old = "\\texttt{" + name + "}"
        notice_start = tex.index("\\begin{rightsnotice}")
        notice_end = tex.index("\\end{rightsnotice}", notice_start)
        notice = tex[notice_start:notice_end]
        if notice.count(old) != 1:
            die(f"expected {name} once in the rights notice")
        if name in archived:
            # Breakable label without changing the displayed file name.
            stem, _, rest = name.partition("/")
            new = (
                "\\href{" + archive_url(name) + "}{\\texttt{"
                + stem + "/\\allowbreak{}" + rest + "}}"
            )
        else:
            new = old
        tex = tex[:notice_start] + notice.replace(old, new) + tex[notice_end:]

    notice_start = tex.index(r"\begin{rightsnotice}")
    notice_end = tex.index(r"\end{rightsnotice}", notice_start)
    notice = replace_once(
        tex[notice_start:notice_end],
        "transcribed as data in the registered Lean listings",
        "transcribed as data in the linked Lean files preserved in the Palomar Archive",
    )
    tex = tex[:notice_start] + notice + tex[notice_end:]
    tex = replace_once(
        tex,
        "(and any numerical values from Tables 1--4 transcribed as data in the registered Lean listings)",
        "(and any numerical values from Tables 1--4 transcribed as data in the Lean files "
        "linked in this edition and preserved in the Palomar Archive)",
    )

    explanation = (
        r"\textbf{Lean source.} This Hexagon edition does not print the Lean source "
        "code. "
        + (
            "Each module present in the archive links"
            if missing
            else "Each module links"
        )
        + r" to its file in the \href{" + ARCHIVE_TREE
        + r"}{Palomar Archive snapshot} at commit \mbox{\texttt{"
        + ARCHIVE_COMMIT[:7]
        + "}}."
    )
    if missing:
        explanation += (
            " Modules that are not present in that snapshot are identified in their "
            "own subsections and are not linked."
        )
    intro = "\\section{Introduction}\\label{introduction}\n"
    tex = replace_once(
        tex,
        "The formalization source is available on GitHub \\cite{gh-lyasoff2016}.",
        "The formalization source is available on GitHub \\cite{gh-lyasoff2016}.\n\n"
        + explanation,
    )
    if intro not in tex:
        die("introduction heading not found")

    keep_listings = uses_listings(tex)
    if not keep_listings:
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
        "\\lstinputlisting",
        "\\href{../../",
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
    if keep_listings:
        # Apache License 2.0 text from leanprover/lean4 at commit b35cb10, required
        # because the preamble reproduces Lean's lstlean.tex (see the notice there).
        lic = ROOT / "scripts" / "LICENSE-lean4-lstlean"
        if not lic.is_file():
            sys.exit("missing scripts/LICENSE-lean4-lstlean")
        # Hexagon accepts LICENSE files only inside a folder named anc/.
        (OUT_DIR / "anc").mkdir()
        shutil.copy2(lic, OUT_DIR / "anc" / "LICENSE")

    files = sorted(p for p in OUT_DIR.iterdir() if p.is_file())
    if (OUT_DIR / "anc").is_dir():
        files += sorted(p for p in (OUT_DIR / "anc").iterdir() if p.is_file())
    if any(p.is_dir() for p in OUT_DIR.iterdir() if p.name != "anc"):
        sys.exit("hexagon staging directory is not flat apart from anc/")
    if len(files) > MAX_FILES:
        sys.exit(f"{len(files)} files exceeds Hexagon's limit of {MAX_FILES}")
    for p in files:
        if p.stat().st_size > MAX_FILE_BYTES:
            sys.exit(f"{p.name} is larger than 4 MiB")
        relp = p.relative_to(OUT_DIR)
        if len(relp.parts) == 1 and PurePosixPath(p.name).suffix.lower() not in {
            ".tex", ".bib", ".pdf", ".png", ".jpg", ".jpeg",
        }:
            sys.exit(f"{p.name} is not allowed at the top level of the Hexagon zip")
    with zipfile.ZipFile(ZIP, "w", zipfile.ZIP_DEFLATED) as z:
        for p in files:
            z.write(p, p.relative_to(OUT_DIR).as_posix())
    print(
        f"replaced {n_lst} listing chunks with links for {len(modules)} modules "
        f"({len(missing)} missing from archive {ARCHIVE_COMMIT}); "
        f"flattened {n_fig} figure references ({len(figs)} figures)"
    )
    print(f"wrote {ZIP.relative_to(ROOT)} ({ZIP.stat().st_size} bytes, {len(files)} files)")
    largest = max(files, key=lambda p: p.stat().st_size)
    print(f"largest file: {largest.name} ({largest.stat().st_size} bytes)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
