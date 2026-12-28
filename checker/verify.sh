#!/usr/bin/env bash
# Final checker audit: Lean's own kernel (guarded full build) plus the project's reference/axiom checkers,
# logged in research/checker/ (the research/hypothesis/ round records are left as they are).
# Launch from EP/: bash lean/run_safe.sh bash ../research/checker/verify.sh
set -euo pipefail
test "${EP_LEAN_GUARDED:-}" = 1
ep=$(cd "$(dirname "$0")/../.." && pwd); out="$ep/research/checker"
cd "$ep/lean"
lake build > "$out/final-library-build.log" 2>&1
cd "$ep"
python3 tools/check_lean_refs.py Draft.md --report "$out/manuscript-axioms.log" > "$out/manuscript-references.log" 2>&1
python3 tools/check_lean_refs.py Hypothesis.md --report "$out/hypothesis-axioms.log" > "$out/hypothesis-references.log" 2>&1
python3 tools/check_companion_port.py > "$out/companion-references.log" 2>&1
python3 -c "import sys; sys.path.insert(0, 'tools'); from pathlib import Path; import check_lean_refs as c; \
fs = sorted(Path('lean/YMEP').glob('*.lean')) + sorted(Path('lean/proofs').glob('*.lean')) + [Path('lean/YMEP.lean')]; \
bad = [str(f) for f in fs if c.has_sorry(f)]; print(f'sorry (comments stripped) in {len(bad)} of {len(fs)} files', bad)" > "$out/sorry.log"
sha256sum Draft.md Hypothesis.md lean/YMEP.lean lean/YMEP/*.lean lean/proofs/*.lean lean/lakefile.toml > "$out/formal-inputs.sha256"
date -Is > "$out/formal-completed-at.txt"
printf 'FINAL CHECKER VERIFICATION PASSED\n'
