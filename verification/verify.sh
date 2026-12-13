#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
python3 -B - <<'PY'
from pathlib import Path
from subprocess import check_output
import json
import re
import sys
if not __debug__:
    raise RuntimeError("Assertions must be enabled.")
for name in ("trees", "residuals"):
    script = Path("verification", name + ".py")
    actual = json.loads(check_output([sys.executable, "-B", str(script)], text=True))
    expected = json.loads(script.with_suffix(".json").read_text())
    assert actual == expected, (name, actual)
    print(name, "matches the recorded exact output")
for path in Path("lean").glob("*.lean"):
    if re.search(r'\b(?:sorry|admit|sorryAx|axiom|native_decide|unsafe|partial)\b', path.read_text()):
        raise SystemExit("unexpected proof placeholder or declaration: " + path.name)
PY
cd lean
lean --version | grep -F 'version 4.33.1'
lake -KwarningAsError=true build Cayley
audit="$(lake env lean -DwarningAsError=true Audit.lean)"
printf '%s\n' "$audit"
python3 - "$audit" <<'PY'
from pathlib import Path
import sys
names = [l.split()[-1] for l in Path("Audit.lean").read_text().splitlines()
         if l.startswith("#print axioms ")]
actual = [l for l in sys.argv[1].splitlines() if l.startswith("'RandomAccess.")]
expected = [l for l in Path("../verification/lean-check.txt").read_text().splitlines()
            if l.startswith("'RandomAccess.")]
if len(names) != 98 or len(set(names)) != 98 or len(actual) != 98 or actual != expected:
    raise SystemExit("unexpected axiom report")
for line, name in zip(actual, names):
    start = "'" + name + "' "
    if not line.startswith(start):
        raise SystemExit("unexpected declaration: " + line)
    result = line[len(start):]
    if result not in ("does not depend on any axioms",
                      "depends on axioms: [propext, Quot.sound]",
                      "depends on axioms: [propext, Classical.choice, Quot.sound]"):
        raise SystemExit("unexpected dependencies: " + line)
print("98 axiom reports verified")
PY
