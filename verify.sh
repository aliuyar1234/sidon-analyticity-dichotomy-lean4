#!/usr/bin/env bash
# A full local verification. The dependency caches are retained.
set -euo pipefail
cd "$(dirname "$0")"
unset LEAN_PATH LEAN_SRC_PATH
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"

python3 -B - <<'PY'
from pathlib import Path
import hashlib, json, re
toolchain = Path("lean-toolchain").read_text().strip()
if toolchain != "leanprover/lean4:v4.37.0":
    raise SystemExit("Incorrect Lean version in lean-toolchain")
packages = json.loads(Path("lake-manifest.json").read_text())["packages"]
rev = next(p["rev"] for p in packages if p["name"] == "mathlib")
if rev != "b19a33db3379b26e9dd8e640ee93c4f0548fca0a":
    raise SystemExit("Unexpected Mathlib revision")
files = sorted([Path("Audit.lean"), Path("CheckTypes.lean"),
                *Path("Sidon").rglob("*.lean"), *Path("Dichotomy").rglob("*.lean")])
blocked = re.compile(r"\b(?:sorry|admit|axiom|native_decide|implemented_by|extern|unsafe|csimp)\b")
for p in files:
    for no, line in enumerate(p.read_text().splitlines(), 1):
        m = blocked.search(line)
        if m:
            raise SystemExit(f"Forbidden token {m.group()} in {p} line {no}")
print("Checked", len(files), "Lean sources for forbidden tokens")
print("Mathlib", rev)
digest = hashlib.sha256()
for p in [*files, Path("lakefile.toml"), Path("lake-manifest.json"), Path("lean-toolchain")]:
    digest.update(p.as_posix().encode() + b"\0" + hashlib.sha256(p.read_bytes()).digest())
print("Source SHA-256", digest.hexdigest())
PY
version=$(lean --version)
echo "$version"
[[ "$version" = "Lean (version 4.37.0,"* ]]
lake clean green411
lake build
if [[ -d .lake/packages/mathlib/.git ]]; then
  test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = b19a33db3379b26e9dd8e640ee93c4f0548fca0a
fi
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true CheckTypes.lean
lake env leanchecker --fresh --verbose Audit
echo "Verification completed successfully"
