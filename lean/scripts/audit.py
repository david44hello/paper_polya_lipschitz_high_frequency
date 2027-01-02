#!/usr/bin/env python3
# Copyright (C) Dave Goel 2026--now. See LICENSE.
"""Check the twelve targets and the output of PrintAxioms.lean."""
import csv
import json
from pathlib import Path
import re
import sys


ROOT = Path(__file__).resolve().parent.parent
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def targets():
    config = json.loads((ROOT / "comparator.json").read_text(encoding="utf-8"))
    names = config["theorem_names"]
    if set(config["permitted_axioms"]) != STANDARD:
        raise ValueError("Unexpected allowed axioms")
    if len(set(names)) != 12 or len(names) != 12:
        raise ValueError("Expected twelve distinct targets")
    with (ROOT / "CLAIM_MAP.tsv").open(encoding="utf-8") as source:
        mapped = [row["declaration"] for row in csv.DictReader(source, delimiter="\t")
                  if row["comparator"] == "yes"]
    if mapped != names:
        raise ValueError("The claim map and comparator targets differ")
    return names


def check_source(names):
    proof = ROOT / "DrumProof"
    paths = [ROOT / "DrumProof.lean", ROOT / "PrintAxioms.lean", *proof.rglob("*.lean")]
    for path in paths:
        text = path.read_text(encoding="utf-8")
        if re.search(r"\b(?:sorry|admit|native_decide|axiom|unsafe|implemented_by|extern)\b", text):
            raise ValueError(f"Unexpected proof token in {path.relative_to(ROOT)}")
    challenge = (ROOT / "RegistryChallenge.lean").read_text(encoding="utf-8")
    common = (proof / "Definitions.lean").read_text(encoding="utf-8")
    if not challenge.startswith(common):
        raise ValueError("The shared definitions differ")
    if challenge.count(":= by sorry") != len(names):
        raise ValueError("Expected one open reference statement per target")


def check_output(text, names):
    reports = re.findall(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]", text)
    if [name for name, _ in reports] != names:
        raise ValueError("Missing, extra or misordered axiom report")
    for name, dependencies in reports:
        unexpected = set("".join(dependencies.split()).split(",")) - STANDARD
        if unexpected:
            raise ValueError(f"Unexpected dependencies of {name} {unexpected}")


def test():
    check_source(targets())
    sample = "'test' depends on axioms: [propext, Classical.choice,\n Quot.sound]"
    check_output(sample, ["test"])
    for invalid in ("", sample + sample, sample.replace("propext", "sorryAx")):
        try:
            check_output(invalid, ["test"])
        except ValueError:
            continue
        raise AssertionError("Invalid report accepted")


def main():
    if sys.argv[1:] == ["--test"]:
        test()
        return
    if sys.argv[1:] == ["--scan"]:
        check_source(targets())
        return
    if sys.argv[1:]:
        raise SystemExit("Usage: audit.py [--test|--scan]")
    output = sys.stdin.read()
    sys.stdout.write(output)
    check_output(output, targets())


if __name__ == "__main__":
    main()
