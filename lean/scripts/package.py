"""Write a deterministic standalone source archive for the current Lean import tree."""
import argparse
import hashlib
from pathlib import Path
import zipfile

ROOT = Path(__file__).resolve().parents[1]
COVER_INPUTS = (
    "dual_templates.json.gz",
    "dual_regridded.json.gz",
    "flat_cover.tsv",
    "endpoint_costs.json.gz",
    "lag_bounds.tsv",
    "range_templates.json.gz",
    "refined_moments.tsv",
)


def reachable_modules():
    seen = set()
    ordered = []

    def visit(file):
        if file in seen:
            return
        seen.add(file)
        for line in file.read_text().splitlines():
            if line.startswith("import Favard."):
                visit(ROOT / (line.split()[1].replace(".", "/") + ".lean"))
        ordered.append(file)

    visit(ROOT / "Favard.lean")
    return ordered


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path, nargs="?")
    parser.add_argument("--module-order", action="store_true", help="Print the Lake prerequisites in build order")
    args = parser.parse_args()
    modules = reachable_modules()
    if args.module_order:
        if args.archive is not None:
            parser.error("Choose an archive path or --module-order")
        for path in modules[:-1]:
            print(".".join(path.relative_to(ROOT / "Favard").with_suffix("").parts))
        return
    if args.archive is None:
        parser.error("Supply an archive path")
    output = args.archive.resolve()
    files = set(modules)
    files.update(ROOT / name for name in (
        "README.md", ".gitignore", "lean-toolchain", "lake-manifest.json",
        "lakefile.toml", "scripts/generate_cover.py", "scripts/verify.sh", "scripts/check_core.sh", "scripts/check_results.sh",
        "scripts/build-sequential.sh", "scripts/package.py", "scripts/generate_dual_rows.py",
        "scripts/check_dual_source.py", "scripts/check_spline_source.py",
        "scripts/assemble_audits.py", "scripts/generate_spline_rows.py",
        "scripts/check_lagged_source.py", "scripts/lagged_inverse_provenance.json",
        "scripts/check_lagged_schedule.py", "scripts/lagged_positive_provenance.json",
        "scripts/check_lagged_positive_source.py", "scripts/decimal_witnesses.py",
    ))
    files.add(ROOT.parent / "computation" / "dual_moments.py")
    files.add(ROOT.parent / "computation" / "audit_short_costs.py")
    files.update((ROOT / "Checks").glob("*.lean"))
    files.update(ROOT.parent / "computation" / "results" / name for name in COVER_INPUTS)
    output.parent.mkdir(parents=True, exist_ok=True)
    with zipfile.ZipFile(output, "w", compression=zipfile.ZIP_DEFLATED) as archive:
        for path in sorted(files):
            info = zipfile.ZipInfo(path.relative_to(ROOT.parent).as_posix(), (1980, 1, 1, 0, 0, 0))
            info.external_attr = 0o100644 << 16
            info.create_system = 3
            archive.writestr(info, path.read_bytes(), compress_type=zipfile.ZIP_DEFLATED)
    with zipfile.ZipFile(output) as archive:
        if archive.testzip() is not None:
            raise ValueError("Failed ZIP integrity check")
    checksum = hashlib.sha256()
    with output.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            checksum.update(chunk)
    digest = checksum.hexdigest()
    print(f"{len(files)} files, {output.stat().st_size} bytes, SHA-256 {digest}")
    Path(str(output) + ".sha256").write_text(f"{digest}  {output.name}\n")


if __name__ == "__main__":
    main()
