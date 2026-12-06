"""Build the Section 5 target and check its transitive axioms."""

import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT.parent / "Lean" / "scripts"))
from verify import ROOT as TREFOIL_ROOT
from verify import module_name, parse_axioms, source_check


def main():
    directory = ROOT / "Section5"
    audit = directory / "Audit.lean"
    for path in sorted(directory.glob("*.lean")):
        source_check(path.read_text())
    expected = set(re.findall(r"^#print axioms (\S+)$", audit.read_text(), re.M))
    required = {
        "Trefoil.Section5.section5",
        "Trefoil.Section5Matching.section5_riley_positive",
        "Trefoil.Section5Matching.section5_matching_positive",
        "Trefoil.Section5Matching.section5_riley_negative",
        "Trefoil.Section5Matching.section5_matching_negative",
    }
    if not required <= expected:
        raise RuntimeError(f"Missing Section 5 axiom checks: {required - expected}")

    # The Section 2 witnesses can use substantial memory during a clean build.
    shard_dir = TREFOIL_ROOT / "Trefoil" / "Section2TriangulationData"
    witnesses = [
        module_name(path)
        for path in sorted(shard_dir.glob("*.lean"))
        if path.stem != "Base"
    ]
    witnesses.extend([
        "Trefoil.Section2DiagramDomainDataEven",
        "Trefoil.Section2DiagramDomainDataOdd",
        "Trefoil.Section2DiagramDomainDataSeed",
    ])
    for module in witnesses:
        subprocess.run(["lake", "build", f"@trefoil_audit/+{module}"], cwd=ROOT, check=True)

    subprocess.run(["lake", "build", "Section5Reference"], cwd=ROOT, check=True)
    result = subprocess.run(
        ["lake", "env", "lean", "-j", "1", str(audit.relative_to(ROOT))],
        cwd=ROOT, capture_output=True, text=True,
    )
    print(result.stdout, end="")
    print(result.stderr, end="")
    result.check_returncode()
    axioms = parse_axioms(result.stdout, expected)
    print(f"Checked {len(axioms)} Section 5 axiom reports.")


if __name__ == "__main__":
    main()
