"""Assemble independent statement probes for a single Lean import."""
import argparse
from pathlib import Path
import re


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--plain", action="store_true", help="Use direct Lean type checks")
    parser.add_argument("files", type=Path, nargs="+")
    args = parser.parse_args()
    if not args.plain:
        print("import LeanTheoremAudit")
    print("import Favard")
    count = 0
    for index, path in enumerate(args.files):
        namespace = f"PaperAudit{index}"
        print(f"\nsection\n/- Independent statements from {path.name}. -/")
        for line in path.read_text().splitlines():
            if line.startswith("import "):
                continue
            if line == "namespace Paper":
                line = f"namespace {namespace}"
            elif line == "end Paper":
                line = f"end {namespace}"
            line = line.replace("against Paper.", f"against {namespace}.")
            if line.startswith("#audit_theorem "):
                match = re.fullmatch(r"#audit_theorem (\S+) against (\S+)", line)
                if not match:
                    parser.error(f"Invalid probe in {path}: {line!r}")
                theorem, expected = match.groups()
                count += 1
                if args.plain:
                    line = f"example : {expected} := {theorem}"
            print(line)
        print("end")
    if count == 0:
        parser.error("No theorem probes were supplied")
    print(f"\n/- Count: {count} independent probes. -/")


if __name__ == "__main__":
    main()
