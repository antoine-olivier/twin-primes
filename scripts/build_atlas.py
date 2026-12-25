"""Deterministic zero-drift Lean 4 atlas and hygiene checker.

Scans all ``TwinPrimes/**/*.lean`` modules, enforces strict repository hygiene
(no ``sorry`` outside comments, no ``axiom`` declarations, no ``native_decide``,
no local filesystem paths), and generates ``MODULES.md`` and ``public-index.json``.

Usage:
    python scripts/build_atlas.py
    python scripts/build_atlas.py --check
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
from collections import defaultdict
from dataclasses import dataclass
from pathlib import Path

DECL_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*"
    r"(?:(?:private|protected|noncomputable|partial|unsafe|scoped|local)\s+)*"
    r"(theorem|lemma|structure|def)\s+"
    r"(«[^»]+»|[^\s:({\[<]+)"
)
PRIVATE_RE = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)*(?:[^\n]*\s)?private\b")
IMPORT_RE = re.compile(r"^\s*import\s+(.+)$")
AXIOM_DECL_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*"
    r"(?:(?:private|protected|noncomputable|partial|unsafe|scoped|local)\s+)*"
    r"axiom\b"
)
PRINT_AXIOMS_RE = re.compile(r"#print\s+axioms\b")
SORRY_RE = re.compile(r"\bsorry\b")
NATIVE_DECIDE_RE = re.compile(r"\bnative_decide\b")
LOCAL_PATH_RE = re.compile(r"(?<![A-Za-z0-9_])(?:[A-Za-z]:[\\/]|/(?:Users|home)/)")


@dataclass(frozen=True)
class ModuleRecord:
    path: str
    module: str
    domain: str
    sha256: str
    imports: list[str]
    counts: dict[str, int]
    main_declarations: list[str]
    hygiene_issues: list[str]


def strip_lean_comments_and_strings(text: str) -> str:
    """Replace Lean comments (nested ``/- -/``, line ``--``) and string literals with spaces, preserving newlines."""
    out: list[str] = []
    i = 0
    n = len(text)
    block_depth = 0
    in_line_comment = False
    in_string = False

    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""

        if in_line_comment:
            if ch == "\n":
                in_line_comment = False
                out.append("\n")
            else:
                out.append(" ")
            i += 1
        elif block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                out.append("  ")
                i += 2
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
        elif in_string:
            if ch == "\\" and i + 1 < n:
                out.append("  ")
                i += 2
            elif ch == '"':
                in_string = False
                out.append(" ")
                i += 1
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
        else:
            if ch == "-" and nxt == "-":
                in_line_comment = True
                out.append("  ")
                i += 2
            elif ch == "/" and nxt == "-":
                block_depth = 1
                out.append("  ")
                i += 2
            elif ch == '"':
                in_string = True
                out.append(" ")
                i += 1
            else:
                out.append(ch)
                i += 1

    return "".join(out)


def analyze_module(root: Path, file_path: Path) -> ModuleRecord:
    """Parse one Lean file and check strict hygiene rules."""
    rel = file_path.relative_to(root)
    rel_posix = rel.as_posix()
    parts = rel.parts
    domain = parts[1] if len(parts) >= 3 else "_root"
    module_name = ".".join(rel.with_suffix("").parts)

    raw_bytes = file_path.read_bytes().replace(b"\r\n", b"\n")
    sha256 = hashlib.sha256(raw_bytes).hexdigest()
    raw_text = raw_bytes.decode("utf-8")
    code = strip_lean_comments_and_strings(raw_text)

    imports: list[str] = []
    counts = {
        "theorem": 0,
        "lemma": 0,
        "structure": 0,
        "def": 0,
        "print_axioms": 0,
    }
    public_decls: list[str] = []
    all_decls: list[str] = []
    hygiene_issues: list[str] = []

    for lineno, (raw_line, code_line) in enumerate(
        zip(raw_text.splitlines(), code.splitlines()), start=1
    ):
        imp_match = IMPORT_RE.match(code_line)
        if imp_match:
            for tok in imp_match.group(1).split():
                imports.append(tok)

        decl_match = DECL_RE.match(code_line)
        if decl_match:
            kind, name = decl_match.group(1), decl_match.group(2)
            counts[kind] += 1
            all_decls.append(name)
            if not PRIVATE_RE.match(code_line):
                public_decls.append(name)

        counts["print_axioms"] += len(PRINT_AXIOMS_RE.findall(code_line))

        if SORRY_RE.search(code_line):
            hygiene_issues.append(f"{rel_posix}:{lineno}: forbidden `sorry` outside comments")
        if AXIOM_DECL_RE.match(code_line):
            hygiene_issues.append(f"{rel_posix}:{lineno}: forbidden `axiom` declaration")
        if NATIVE_DECIDE_RE.search(code_line):
            hygiene_issues.append(f"{rel_posix}:{lineno}: forbidden `native_decide`")
        if LOCAL_PATH_RE.search(raw_line):
            hygiene_issues.append(f"{rel_posix}:{lineno}: local filesystem path leaked")

    main_declarations = public_decls if public_decls else all_decls
    return ModuleRecord(
        path=rel_posix,
        module=module_name,
        domain=domain,
        sha256=sha256,
        imports=imports,
        counts=counts,
        main_declarations=main_declarations,
        hygiene_issues=hygiene_issues,
    )


def scan_repository(root: Path) -> list[ModuleRecord]:
    """Discover and analyze all Lean modules under ``TwinPrimes/`` deterministically."""
    tp_dir = root / "TwinPrimes"
    if not tp_dir.is_dir():
        raise FileNotFoundError(f"Missing directory: {tp_dir}")
    files = sorted(tp_dir.rglob("*.lean"), key=lambda p: p.relative_to(root).as_posix())
    return [analyze_module(root, p) for p in files]


def build_index_payload(records: list[ModuleRecord]) -> dict:
    """Build the deterministic JSON payload for ``public-index.json``."""
    domain_buckets: dict[str, list[ModuleRecord]] = defaultdict(list)
    for rec in records:
        domain_buckets[rec.domain].append(rec)

    corpus_hasher = hashlib.sha256()
    for rec in records:
        corpus_hasher.update(f"{rec.path}\0{rec.sha256}\n".encode("utf-8"))

    all_issues = [issue for rec in records for issue in rec.hygiene_issues]
    sorry_count = sum("`sorry`" in i for i in all_issues)
    axiom_count = sum("`axiom`" in i for i in all_issues)
    native_count = sum("`native_decide`" in i for i in all_issues)
    local_path_count = sum("local filesystem path" in i for i in all_issues)

    domains_payload = []
    for dom in sorted(domain_buckets):
        items = domain_buckets[dom]
        domains_payload.append(
            {
                "domain": dom,
                "module_count": len(items),
                "theorem_count": sum(r.counts["theorem"] for r in items),
                "lemma_count": sum(r.counts["lemma"] for r in items),
                "structure_count": sum(r.counts["structure"] for r in items),
                "def_count": sum(r.counts["def"] for r in items),
                "print_axioms_count": sum(r.counts["print_axioms"] for r in items),
                "modules": [r.path for r in items],
            }
        )

    return {
        "schema_version": 1,
        "corpus_sha256": corpus_hasher.hexdigest(),
        "summary": {
            "module_count": len(records),
            "domain_count": len(domain_buckets),
            "theorem_count": sum(r.counts["theorem"] for r in records),
            "lemma_count": sum(r.counts["lemma"] for r in records),
            "structure_count": sum(r.counts["structure"] for r in records),
            "def_count": sum(r.counts["def"] for r in records),
            "print_axioms_count": sum(r.counts["print_axioms"] for r in records),
            "hygiene": {
                "status": "pass" if not all_issues else "fail",
                "sorry_count": sorry_count,
                "axiom_decl_count": axiom_count,
                "native_decide_count": native_count,
                "local_path_count": local_path_count,
            },
        },
        "domains": domains_payload,
        "modules": [
            {
                "path": r.path,
                "module": r.module,
                "domain": r.domain,
                "sha256": r.sha256,
                "imports": r.imports,
                "counts": r.counts,
                "main_declarations": r.main_declarations,
                "hygiene_issues": r.hygiene_issues,
            }
            for r in records
        ],
    }


def format_decl_preview(decls: list[str], limit: int = 4) -> str:
    """Format a compact deterministic preview of main declarations for Markdown."""
    if not decls:
        return "—"
    shown = [f"`{d}`" for d in decls[:limit]]
    if len(decls) > limit:
        shown.append(f"+{len(decls) - limit} more")
    return ", ".join(shown)


def render_modules_md(payload: dict, records: list[ModuleRecord]) -> str:
    """Render ``MODULES.md`` grouped by domain with exact counts and cross-links."""
    s = payload["summary"]
    h = s["hygiene"]
    lines: list[str] = [
        "# Lean theorem index",
        "",
        "[Home](README.md) · [Combination Map](COMBINATION-MAP.md) · [Contribute](CONTRIBUTING.md) · [Name aliases](ALIASES.md)",
        "",
        "Generated deterministically by `scripts/build_atlas.py` (verify with `python scripts/build_atlas.py --check`). "
        "See [COMBINATION-MAP.md](COMBINATION-MAP.md) for cross-track combination routes and open conditional interfaces.",
        "",
        "## Summary",
        "",
        f"- **Modules**: **{s['module_count']}** across **{s['domain_count']}** domains",
        f"- **Theorems**: **{s['theorem_count']}** (`lemma`: {s['lemma_count']}, `structure`: {s['structure_count']}, `def`: {s['def_count']})",
        f"- **Axiom checks (`#print axioms`)**: **{s['print_axioms_count']}**",
        (
            f"- **Hygiene gate**: **{h['status'].upper()}** "
            f"(`{h['sorry_count']}` sorry, `{h['axiom_decl_count']}` axiom decls, "
            f"`{h['native_decide_count']}` native_decide, `{h['local_path_count']}` local paths)"
        ),
        f"- **Machine-readable index**: [`public-index.json`](public-index.json) (corpus SHA-256 `{payload['corpus_sha256'][:12]}`)",
        "",
        "## Domains",
        "",
        "| Domain | Modules | Theorems | Lemmas | Structures | Defs | `#print axioms` |",
        "| --- | ---: | ---: | ---: | ---: | ---: | ---: |",
    ]

    for d in payload["domains"]:
        anchor = d["domain"].lower()
        lines.append(
            f"| [`{d['domain']}`](#{anchor}) | {d['module_count']} | {d['theorem_count']} | "
            f"{d['lemma_count']} | {d['structure_count']} | {d['def_count']} | {d['print_axioms_count']} |"
        )

    by_domain: dict[str, list[ModuleRecord]] = defaultdict(list)
    for rec in records:
        by_domain[rec.domain].append(rec)

    for d in payload["domains"]:
        dom = d["domain"]
        lines.extend(
            [
                "",
                f"## {dom}",
                "",
                f"Folder: [`TwinPrimes/{dom}/`](TwinPrimes/{dom}/) · "
                f"{d['module_count']} modules · {d['theorem_count']} theorems · {d['print_axioms_count']} axiom checks",
                "",
                "| Module | Theorems | Lemmas | Structs | Defs | `#print axioms` | Main declarations |",
                "| --- | ---: | ---: | ---: | ---: | ---: | --- |",
            ]
        )
        for rec in by_domain[dom]:
            short_name = Path(rec.path).name
            c = rec.counts
            preview = format_decl_preview(rec.main_declarations)
            lines.append(
                f"| [`{short_name}`]({rec.path}) | {c['theorem']} | {c['lemma']} | "
                f"{c['structure']} | {c['def']} | {c['print_axioms']} | {preview} |"
            )

    lines.extend(
        [
            "",
            "## Verification",
            "",
            "Run `python scripts/build_atlas.py --check` to verify index determinism and static hygiene, "
            "or `lake build <Target>` (see `lakefile.toml` for per-domain targets such as `TwinPrimesUpper` or `TwinPrimesSieve`). "
            "See [CONTRIBUTING.md](CONTRIBUTING.md#reproduce-the-build) for full Lean build instructions.",
            "",
        ]
    )
    return "\n".join(lines)


def main() -> int:
    parser = argparse.ArgumentParser(description="Build or check TwinPrimes Lean atlas.")
    parser.add_argument(
        "--check",
        action="store_true",
        help="Verify MODULES.md, public-index.json, and strict hygiene without modifying files.",
    )
    parser.add_argument(
        "--root",
        type=Path,
        default=Path(__file__).resolve().parent.parent,
        help="Repository root path (defaults to parent of scripts/).",
    )
    args = parser.parse_args()
    root = args.root.resolve()

    records = scan_repository(root)
    payload = build_index_payload(records)
    index_text = json.dumps(payload, indent=2, ensure_ascii=False) + "\n"
    modules_text = render_modules_md(payload, records)

    all_issues = [issue for rec in records for issue in rec.hygiene_issues]
    index_path = root / "public-index.json"
    modules_path = root / "MODULES.md"

    if args.check:
        errors: list[str] = []
        if all_issues:
            errors.extend(all_issues)
        for path, expected in ((index_path, index_text), (modules_path, modules_text)):
            if not path.is_file():
                errors.append(f"Missing generated file: {path.relative_to(root).as_posix()}")
            else:
                current = path.read_bytes().replace(b"\r\n", b"\n").decode("utf-8")
                if current != expected:
                    errors.append(
                        f"Out-of-date generated file: {path.relative_to(root).as_posix()} "
                        "(run `python scripts/build_atlas.py`)"
                    )
        if errors:
            for err in errors:
                print(f"ERROR: {err}", file=sys.stderr)
            return 1
        s = payload["summary"]
        print(
            f"OK: {s['module_count']} modules, {s['domain_count']} domains, "
            f"{s['theorem_count']} theorems, {s['print_axioms_count']} #print axioms, "
            f"hygiene PASS."
        )
        return 0

    if all_issues:
        for issue in all_issues:
            print(f"ERROR: {issue}", file=sys.stderr)
        return 1

    index_path.write_text(index_text, encoding="utf-8", newline="\n")
    modules_path.write_text(modules_text, encoding="utf-8", newline="\n")
    s = payload["summary"]
    print(
        f"Generated MODULES.md and public-index.json: {s['module_count']} modules, "
        f"{s['domain_count']} domains, {s['theorem_count']} theorems, "
        f"{s['print_axioms_count']} #print axioms."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
