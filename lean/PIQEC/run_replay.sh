#!/usr/bin/env bash
# Portable clean-slate Lean 4.31.0 replay and kernel audit for package PIQEC.
# Usage:
#   From lean/PIQEC/ with Mathlib v4.31.0 installed (or MATHLIB_PACKAGES_DIR set):
#     bash run_replay.sh
set -euo pipefail

if [ -n "${MATHLIB_PACKAGES_DIR:-}" ] && [ ! -e ".lake/packages" ]; then
  mkdir -p .lake
  ln -s "$MATHLIB_PACKAGES_DIR" .lake/packages
fi

echo "=== Toolchain ==="
lean --version
lake --version

echo "=== Mathlib Pin Verification ==="
if [ -d ".lake/packages/mathlib/.git" ]; then
  MATHLIB_HEAD="$(git -C .lake/packages/mathlib rev-parse HEAD)"
  echo "mathlib_git_head=${MATHLIB_HEAD}"
  if [ "$MATHLIB_HEAD" != "fabf563a7c95a166b8d7b6efca11c8b4dc9d911f" ]; then
    echo "ERROR: Mathlib HEAD mismatch (expected fabf563a7c95a166b8d7b6efca11c8b4dc9d911f)" >&2
    exit 1
  fi
  if [ -z "$(git -C .lake/packages/mathlib status --porcelain)" ]; then
    echo "mathlib_git_status=CLEAN"
  else
    echo "ERROR: Mathlib working tree is dirty" >&2
    exit 1
  fi
else
  echo "mathlib_git_head=unavailable (non-git packages directory)"
fi

echo "=== Lean Input SHA-256 Manifest ==="
LC_ALL=C sha256sum lakefile.toml lean-toolchain lake-manifest.json PIQEC.lean PIQEC/*.lean

echo "=== Banned-Token Code Audit ==="
python3 - <<'PY'
import pathlib, re, sys
root = pathlib.Path(".")
files = [root / "PIQEC.lean"] + sorted((root / "PIQEC").glob("*.lean"))
banned = re.compile(r"\b(sorry|admit|native_decide|unsafe|ofReduceBool)\b|^\s*axiom\b|^\s*import\s+Mathlib\s*$")
hits = []
for f in files:
    if f.name == "AxiomAudit.lean":
        continue
    in_bc = 0
    for idx, line in enumerate(f.read_text(encoding="utf-8").splitlines(), 1):
        s = line.strip()
        opens, closes = s.count("/-"), s.count("-/")
        if in_bc > 0:
            in_bc = max(0, in_bc + opens - closes)
            continue
        if opens > closes:
            in_bc += opens - closes
            continue
        code = s.split("--", 1)[0]
        if banned.search(code):
            hits.append(f"{f.as_posix()}:{idx}: {line}")
print(f"checked_lean_files={len(files) - 1} banned_code_hits={len(hits)}")
if hits:
    for h in hits:
        print("BANNED:", h)
    sys.exit(1)
PY

echo "=== Lake Build (PIQEC) ==="
lake build PIQEC

echo "=== Complete Public Axiom Audit (PIQEC/AxiomAudit.lean) ==="
AUDIT_OUT="$(lake env lean PIQEC/AxiomAudit.lean 2>&1)"
printf '%s\n' "$AUDIT_OUT"
python3 - "$AUDIT_OUT" <<'PY'
import re, sys
text = sys.argv[1]
allowed = {"propext", "Classical.choice", "Quot.sound"}
n_decl = 0
bad = []
for line in text.splitlines():
    m1 = re.match(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", line.strip())
    m2 = re.match(r"^'([^']+)' does not depend on any axioms$", line.strip())
    if m1:
        n_decl += 1
        axs = {a.strip() for a in m1.group(2).split(",") if a.strip()}
        extra = axs - allowed
        if extra:
            bad.append((m1.group(1), sorted(extra)))
    elif m2:
        n_decl += 1
    elif "error:" in line or "warning:" in line:
        bad.append(("DIAGNOSTIC", line))
print(f"audited_public_declarations={n_decl} disallowed_axioms={len(bad)}")
if n_decl < 340 or bad:
    for b in bad:
        print("AUDIT_FAILURE:", b)
    sys.exit(1)
PY

echo "=== Independent Kernel Replay (lake env leanchecker --verbose, all 35 modules) ==="
BASE_MODS=(
  PIQEC.QRep
  PIQEC.SDP3Core
  PIQEC.Basic
  PIQEC.Existence28
  PIQEC.LocalErrors28
  PIQEC.PhysicalBridges
  PIQEC.DualLPCore
  PIQEC.DualLP
  PIQEC.DualLPFast
  PIQEC.DualLP8A
  PIQEC.DualLP8B
  PIQEC.DualLP8C
  PIQEC.DualLP8D
  PIQEC.DualLP8E
  PIQEC.DualLP8F
  PIQEC.DualLP8
  PIQEC.SDP3Def
  PIQEC.SDP3Dual
  PIQEC.SDP3Arith
  PIQEC.SDP3Check
  PIQEC.SDP3Verify
  PIQEC.SDP3_12_4_Global
  PIQEC.SDP3_12_4_S01
  PIQEC.SDP3_12_4
  PIQEC.SDP3_26_6_Global
  PIQEC.SDP3_26_6
  PIQEC
)
SHARD_MODS=(
  PIQEC.SDP3_26_6_S01
  PIQEC.SDP3_26_6_S02
  PIQEC.SDP3_26_6_S03
  PIQEC.SDP3_26_6_S04
  PIQEC.SDP3_26_6_S05
  PIQEC.SDP3_26_6_S06
  PIQEC.SDP3_26_6_S07
  PIQEC.SDP3_26_6_S08
)

LC_TMP="$(mktemp -d)"
trap 'rm -rf "$LC_TMP"' EXIT

# Replay base modules + all 8 SDP3_26_6 shards concurrently across available cores
lake env leanchecker --verbose "${BASE_MODS[@]}" > "$LC_TMP/base.out" 2>&1 &
PID_BASE=$!
PIDS=("$PID_BASE")
for sm in "${SHARD_MODS[@]}"; do
  lake env leanchecker --verbose "$sm" > "$LC_TMP/${sm}.out" 2>&1 &
  PIDS+=("$!")
done

FAIL=0
for pid in "${PIDS[@]}"; do
  if ! wait "$pid"; then
    FAIL=1
  fi
done

cat "$LC_TMP/base.out"
for sm in "${SHARD_MODS[@]}"; do
  cat "$LC_TMP/${sm}.out"
done

if [ "$FAIL" -ne 0 ]; then
  echo "ERROR: leanchecker failed on one or more modules" >&2
  exit 1
fi

echo "leanchecker_modules_verified=$(( ${#BASE_MODS[@]} + ${#SHARD_MODS[@]} ))"
echo "=== ALL LEAN 4.31.0 KERNEL CHECKS PASSED ==="
