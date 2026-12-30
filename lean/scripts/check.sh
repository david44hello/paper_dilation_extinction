#!/usr/bin/env bash
# Copyright (C) Dave Goel 2026--now. See LICENSE.
set -euo pipefail
cd -- "$(dirname -- "$0")/.."
if [[ ${1-} == --test ]]; then
  test -s RegistryChallenge.lean && test -s RegistrySolution.lean &&
    test -s comparator.json && test -s PrintAxioms.lean
  exit $?
fi
lake build RegistrySolution
report=$(mktemp)
trap 'rm -f "$report"' EXIT
lake env lean PrintAxioms.lean > "$report"
cat "$report"
python3 - "$report" <<'PY'
import json
import re
import sys
from pathlib import Path

def check(path):
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    goals = set(json.loads(Path("comparator.json").read_text())["theorem_names"])
    for file in Path("Dilation").glob("*.lean"):
        goals.update("Dilation." + name for name in re.findall(
            r"^(?:theorem|lemma) (\S+)", file.read_text(), flags=re.MULTILINE))
    results = dict(re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", path.read_text()))
    if goals - results.keys():
        raise SystemExit(f"Missing axiom reports for {sorted(goals - results.keys())}")
    for name, axioms in results.items():
        unexpected = {item.strip() for item in axioms.split(",")} - allowed
        if unexpected:
            raise SystemExit(f"Unexpected axioms in {name} {sorted(unexpected)}")
    print(f"Checked the axiom reports for {len(results)} declarations.")

if __name__ == "__main__":
    check(Path(sys.argv[1]))
PY
lake --no-cache comparator --config=comparator.json
