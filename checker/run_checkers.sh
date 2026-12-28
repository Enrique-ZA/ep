#!/usr/bin/env bash
# Final external-kernel check of the EP Lean library with nanoda and con-leche.
#
#   research/checker/run_checkers.sh [WORKDIR]        (run from EP/; EXPORT_OUT=/path keeps the ~540 MB export elsewhere)
#
# 1. builds lean4export (tag v4.36.0-rc1 source on the project's v4.36.0-rc2 toolchain) with the module-scoped driver
#    MainDual.lean, and nanoda_lib at the pinned commit; con-leche is the binary shipped with the Lean toolchain;
# 2. exports every constant of a YMEP.* or proofs.* module (generated helpers included) with its whole dependency
#    closure (Lean core, Batteries, Mathlib) from the oleans of the up-to-date `lake build`;
# 3. nanoda: only propext, Classical.choice, Quot.sound permitted, any other axiom a hard error;
#    con-leche: --verified mode (the mode of its theorem ConLeche.no_proof_of_False), which declines any
#    non-standard axiom;
# 4. inventory.py and statements.py on the export; negative controls through both kernels.
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"; EP="$(cd "$HERE/../.." && pwd)"
WORK="${1:-$HOME/tools-ext}"; mkdir -p "$WORK"
NANODA_REV=0da9f98feadd3a0a2ef4b3dbcf52a298a6fef929
LH="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0-rc2"; CONLECHE="$LH/bin/con-leche"
[ -d "$WORK/nanoda_lib" ] || git clone -q https://github.com/ammkrn/nanoda_lib "$WORK/nanoda_lib"
git -C "$WORK/nanoda_lib" checkout -q "$NANODA_REV"; (cd "$WORK/nanoda_lib" && cargo build --release -q)
X="$WORK/lean4export-436"
[ -d "$X" ] || git clone -q --branch v4.36.0-rc1 https://github.com/leanprover/lean4export "$X"
echo "leanprover/lean4:v4.36.0-rc2" > "$X/lean-toolchain"; cp "$HERE/MainDual.lean" "$X/MainDual.lean"
grep -q lean4export_dual "$X/lakefile.toml" || printf '\n[[lean_exe]]\nname = "lean4export_dual"\nroot = "MainDual"\nsupportInterpreter = true\n' >> "$X/lakefile.toml"
(cd "$X" && lake build lean4export_dual >/dev/null)
NANODA="$WORK/nanoda_lib/target/release/nanoda_bin"; EXP="$X/.lake/build/bin/lean4export_dual"
OUT="${EXPORT_OUT:-$WORK/ep.ndjson}"
cd "$EP/lean"
lake build > "$HERE/lake-build.log" 2>&1     # the guarded build (run_safe.sh) must have run first; this is a no-op replay
MODS="YMEP $(ls proofs/*.lean | sed 's#/#.#; s#\.lean$##' | tr '\n' ' ')"
lake env "$EXP" $MODS --prefix=YMEP,proofs > "$OUT"
sha256sum YMEP.lean YMEP/*.lean proofs/*.lean > "$HERE/sources.sha256"
cd "$EP"
sha256sum "$OUT" | sed "s#$OUT#ep.ndjson#" > "$HERE/export.sha256"; stat -c '%s bytes' "$OUT" >> "$HERE/export.sha256"
cat > "$WORK/ep-nanoda.json" <<JSON
{"export_file_path": "$OUT", "use_stdin": false, "num_threads": 6, "stack_size_bytes": 268435456,
 "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"], "unpermitted_axiom_hard_error": true,
 "nat_extension": true, "string_extension": true, "print_axioms": true, "pp_to_stdout": true, "print_success_message": true}
JSON
{ echo "nanoda_lib $NANODA_REV (0.4.32); lean4export v4.36.0-rc1 source on $("$LH/bin/lean" --version)"
  echo "config: permitted_axioms = [propext, Classical.choice, Quot.sound], unpermitted_axiom_hard_error = true"
  set +e; /usr/bin/time -f "wall %e s, max RSS %M KiB" "$NANODA" "$WORK/ep-nanoda.json" 2>&1; rc=$?; set -e; echo "exit=$rc"; } > "$HERE/nanoda.log"
{ echo "con-leche from $LH (--verified)"
  set +e; CON_LECHE_VERBOSE=1 /usr/bin/time -f "wall %e s, max RSS %M KiB" "$CONLECHE" --verified --jobs=6 --progress=10000 "$OUT" 2>&1; rc=$?; set -e; echo "exit=$rc"; } > "$HERE/conleche.log"
python3 "$HERE/inventory.py" "$OUT" "$HERE/inventory.json" >/dev/null
python3 "$HERE/statements.py" "$OUT" "$HERE/statements.json" >/dev/null
N="$WORK/negctl-436"; rm -rf "$N"; mkdir -p "$N/NegCtl"
echo 'theorem negctl_sorry : 1 = 2 := sorry' > "$N/NegCtl/Sorry.lean"
echo 'theorem negctl_native : 2 ^ 20 = 1048576 := by native_decide' > "$N/NegCtl/Native.lean"
printf 'axiom negctl_ax : False\ntheorem negctl_false : 1 = 2 := negctl_ax.elim\n' > "$N/NegCtl/Axiom.lean"
echo 'theorem negctl_four : 2 + 2 = 4 := rfl' > "$N/NegCtl/Tamper.lean"
{ for m in Sorry Native Axiom Tamper; do
    (cd "$N" && "$LH/bin/lean" -R . -o "NegCtl/$m.olean" "NegCtl/$m.lean" >/dev/null 2>&1)
    LEAN_PATH="$N:$LH/lib/lean" "$EXP" "NegCtl.$m" --prefix=NegCtl > "$N/$m.ndjson" 2>/dev/null
  done
  lit=$(grep -o '{"ie":[0-9]*,"natVal":"4"}' "$N/Tamper.ndjson" | head -1)
  sed "s/$lit/${lit/\"4\"/\"5\"}/" "$N/Tamper.ndjson" > "$N/Tampered.ndjson"
  for m in Sorry Native Axiom Tamper Tampered; do
    sed "s#$OUT#$N/$m.ndjson#; s/\"num_threads\": 6/\"num_threads\": 1/" "$WORK/ep-nanoda.json" > "$N/$m.json"
    set +e
    nm=$("$NANODA" "$N/$m.json" 2>&1 | grep -v '^$\|run with\|^axiom' | head -1 | cut -c1-150); "$NANODA" "$N/$m.json" >/dev/null 2>&1; nc=$?
    cl=$("$CONLECHE" --jobs=1 "$N/$m.ndjson" 2>&1 | grep -v '^con-leche: \(parse\|install\|check\|done\|1 inductive\)' | tail -1 | cut -c1-200); "$CONLECHE" --jobs=1 "$N/$m.ndjson" >/dev/null 2>&1; cc=$?
    set -e
    echo "$m: nanoda exit=$nc :: $nm"; echo "$m: con-leche exit=$cc :: $cl"
  done; } > "$HERE/negative-controls.log"
tail -4 "$HERE/nanoda.log"; tail -4 "$HERE/conleche.log"; cat "$HERE/negative-controls.log"
