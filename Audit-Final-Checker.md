# Final checker audit: three kernels on the EP Lean development

**Manuscript:** `Draft.md` (the elementary-particle mass paper) and its Rxiv-Maker edition `rxiv/Draft.pdf`.

**Date:** 21 November 2026.

**Scope.** This audit follows `Audit1.md`–`Audit4.md` (4–15 November). It also covers the RSSET research rounds 8–14 that came after Audit 4 (`Progress.md`, `research/hypothesis/round8`–`round14`). Those rounds added modules, ported six companion-mesh files, and took the manuscript from 54 to 67 pages. Findings closed by the four audits stay closed. This audit does four things:
- re-checks the whole Lean development with two external kernels that share no code with Lean's;
- cleans up what the build turned up;
- re-verifies the manuscript and rebuilds the PDF;
- updates the statement on generative AI.

**Records.**
- Everything this audit produced is in `research/checker/`.
- Pre-audit copies of every Lean source, the lakefile, the manifest and toolchain, `Draft.md`, the progress files and the rxiv build products are in `research/checker/before/`, with `sha256.txt`.

## 1. Starting state

| Item | State before this audit |
|---|---|
| `Draft.md` | SHA-256 `3b1ab786…b413a5a6`, equal to `rxiv/build-audit.json` (Round 14) |
| `rxiv/Draft.pdf` | 67 pages, SHA-256 `25a3625f…3931b53e7` |
| Lean | v4.36.0-rc2; Mathlib from the Godel project (`lean/lakefile.toml`); libraries `YMEP` (125 modules, all imported by `lean/YMEP.lean`) and `CompanionMesh` (6 ported files `lean/proofs/mesh_*.lean`) |
| `lake build` | up to date, `Build completed successfully (18448 jobs)` |

## 2. The three kernels

| Kernel | Implementation | Version used |
|---|---|---|
| Lean | the official C++ kernel | Lean 4.36.0-rc2; guarded build `lean/run_safe.sh`: 13 GiB cap, no swap, `LEAN_NUM_THREADS=1`, `-DElab.async=false` |
| **nanoda** (Chris Bailey) | from scratch in Rust | `nanoda_lib` commit `0da9f98` (0.4.32), built from source |
| **con-leche** (Lean FRO) | the Lean kernel written in Lean | the binary distributed with the Lean 4.36.0-rc2 toolchain |

con-leche carries a machine-checked theorem, `ConLeche.no_proof_of_False`: if its `--verified` mode accepts a stream, the resulting environment holds no constant whose type is `False`. Every con-leche run below uses that mode.

**Export.** Both external kernels read a `lean4export` NDJSON export (format 3.1.0). The exporter is built from the `v4.36.0-rc1` source on the project's v4.36.0-rc2 toolchain, so it reads the project's oleans; the export's metadata records Lean 4.36.0-rc2. The module-scoped driver `research/checker/MainDual.lean` selects every constant defined in a `YMEP.*` or `proofs.*` module, compiler-generated helpers included. The exporter then writes each selected constant with its full dependency closure: everything used from Lean core, Batteries and Mathlib is in the export, and therefore checked from the kernel up.

**Configuration.**
- *nanoda:* `permitted_axioms = [propext, Classical.choice, Quot.sound]` and `unpermitted_axiom_hard_error = true`, so any other axiom anywhere in the export aborts the run. Nat and String extensions are on, and every admitted axiom is printed.
- *con-leche:* `--verified --jobs=6`. con-leche has no allow-list. It declines (exit 2) any axiom other than the standard ones, and any declaration that depends on `sorryAx`.

**Reproduction.**
- `research/checker/run_checkers.sh [WORKDIR]` builds the exporter and nanoda, exports, runs both kernels, the inventory, the statement fingerprints and the negative controls. `EXPORT_OUT` puts the 540 MB export elsewhere.
- `bash lean/run_safe.sh bash ../research/checker/verify.sh` runs the guarded Lean build and the project's reference, axiom, companion-port and `sorry` checks, logged in `research/checker/`. The `research/hypothesis/` round records are left as they are.

## 3. Result on the library as found

| Check | Result |
|---|---|
| Export | 5,590 `YMEP`/`proofs` constants selected; 535,796,806 bytes |
| **nanoda** (`nanoda-pre.log`) | **`Checked 66028 declarations with no errors`**, exit 0; admitted axioms exactly `propext`, `Quot.sound`, `Classical.choice`; 518 s wall |
| **con-leche** (`conleche-pre.log`) | **`accepted 63732 declarations (--verified)`**, exit 0; 67,076 environment constants; 266 s wall |
| Inventory (`inventory-pre.json`, parsed independently of both kernels) | 66,028 declarations: 50,143 theorems, 12,503 definitions, 3 opaques, 1,080 inductive types with 1,210 constructors and 1,082 recursors, 4 quotient constants, 3 axioms; no unsafe or partial definition; no `sorryAx`; all **1,194** `[[YMEP.…]]` declarations cited in `Draft.md` are present |

The two kernels count different units. nanoda counts every constant of the export. con-leche counts the declaration records of the stream: an inductive type, its constructors and its recursor make one record. Both accept the whole file.

**Negative controls** (`negative-controls.log`). Each control is a one-line module, exported the same way and run through both kernels:

| Control | nanoda | con-leche |
|---|---|---|
| `theorem … : 1 = 2 := sorry` | exit 1: unpermitted axiom `sorryAx` | exit 2: declined, `1 via sorryAx` |
| `by native_decide` | exit 1: unpermitted axiom `…native_decide.ax_1_1` | exit 2: declined, non-standard axiom |
| `axiom negctl_ax : False`, used in a proof | exit 1: unpermitted axiom | exit 2: declined, non-standard axiom |
| `theorem negctl_four : 2 + 2 = 4 := rfl` | exit 0 | exit 0 |
| the same export with `4` replaced by `5`, proof still `rfl` | exit 101: `def_eq` assertion fails | exit 1: `type mismatch in theorem negctl_four` |

**Verdict on the formal content.** Lean's kernel and two independent external kernels confirm the EP development:
- every declaration type-checks;
- no `sorry` occurs;
- only the three standard axioms are used.

## 4. Findings and cleanup

No proof was rejected and no cited statement changed meaning.

**C1 — Linter warnings in the EP modules (fixed).** The build printed 791 warnings. 520 are module-system advisories (C4). The other 271 are linter warnings. Of those, the YMEP modules had 237 distinct warnings at 142 positions in 47 files:

| Warning | Positions | Fix (the linter's own suggestion) |
|---|---|---|
| `tac1 <;> tac2` where `(tac1; tac2)` suffices (reported by two linters) | 77 | `<;>` → `;` |
| unused `simp` argument | 23 | removed |
| variable used only implicitly | 23 | `_` prefix; the statement is unchanged |
| `(try …)` after an unneeded `<;>`, never executed | 9 | removed with its `<;>` |
| tactic that does not change the goal | 3 | removed |
| deprecated name | 4 | replaced |
| section instance unused by a theorem | 3 | `omit [inst] in` |

`research/checker/fix_warnings.py` applied them from the build log. Each edit first checks that the reported line and column hold the reported token. The diff is `lint-fixes.diff`.

The guarded rebuild passed. Removing the unused instances exposed two more theorems that had needed them only through the first three (`connection_diagonal`, `velocity_norm`). A second pass gave those two the same `omit`. The same pass applied five pre-existing `Try this: ring_nf` suggestions, where `ring` had fallen back to `ring_nf`, in `BallRows` and `NormalConnectionHolonomy` (`lint-fixes-pass2.diff`). After pass 2 the YMEP modules print **no code warnings and no notes** (`lake-build-pass2.log`, `final-library-build.log`).

**C2 — Statements (verified).** `statements.py` fingerprints the type of every user-facing `YMEP`/companion declaration. It counts constants, universe levels, literals and binder kinds; binder names do not count. Comparing the pre- and post-cleanup exports, 3,543 declarations are common and 3,538 are identical. Five differ, exactly the five `omit` theorems of `GeometricNormalConnection`:
- `connection_skew`, `connection_diagonal` (no longer take `[Fintype ι]`);
- `section_hasDeriv`, `velocity_component`, `velocity_norm` (no longer take `[DecidableEq ι]`).

Each lost an instance argument its proof never used, so each is now more general, and every use still elaborates. Four compiler-generated `match_1_1` helpers disappeared; no user-facing name was added or removed. The 122 fewer declarations in the post-cleanup export (65,906 against 66,028) are all compiler-generated helpers.

**C3 — Companion port (kept as is).** The 34 linter warnings in `lean/proofs/mesh_*.lean` were not touched. Those six files are a port of the companion paper's sources. `tools/check_companion_port.py` requires exact correspondence with the originals, apart from the declared path adapters, and it still passes.

**C4 — Module-system advisories (kept).** There are 520 messages from 76 files of the form `imports Mathlib… which is designed for use with the module system; consider adding module`. They are advisories from Lean 4.36: Mathlib has opted into the module system, and importing it without opting in compiles and checks as before. Opting in would make every declaration private unless marked `public` and would restructure the project. That is a migration, not a fix.

**C5 — Stray file (moved).** `lean/tmpv7tame4_.lean` (31 October) was an ad-hoc file of 682 `#print axioms` queries at the project root, outside both libraries, and referenced by nothing. It is now in `research/checker/removed/`.

**C6 — Manuscript.**
- **Use of generative AI** now says that the Lean development was checked by three independent kernels:
  - Lean's own kernel, with the guarded build and the reference checker;
  - nanoda, accepting 65,906 declarations under the strict three-axiom configuration;
  - con-leche, accepting 63,610 declarations in its verified mode, which declines any non-standard axiom.

  It also says that both external checkers reject `sorry`, `native_decide`, an added axiom and a tampered proof term, and that the manuscript went through four referee audits and this final external-checker audit.
- **Appendix A** names the external re-check and its script.
- **References 109–112** are new: Lean 4 (de Moura and Ullrich), nanoda, con-leche and lean4export. All are cited in the text.
- **Build fix.** The first rebuild stopped on underscores in link text (`…5_37`, `nanoda_lib`). The links now show plain text, the URLs keep their underscores, and the crate name is set as an identifier.

**C7 — §4.8 (owner review, reworded).** The heading "Energy is mass" said that energy *is* mass. What the construction uses is mass–energy equivalence. Each knot's heat-kernel charge cost is an energy, evaluated in the knot's rest frame, and it is assigned the invariant mass whose rest energy equals it, $E_0=mc^2$. Energy and mass are equivalent, not identical.

The section is now headed "Mass–energy equivalence" and says exactly this:
- the equivalence covers rest energy only ($E=\gamma mc^2$ in motion, $E=pc$ for massless excitations);
- in $c=1$ units, $E_0$ and $m(N)$ share a numerical value, so Table 3 lists rest masses, each equivalent to its knot's rest energy.

No formula, value or Lean reference changed. §4.8 has no formal-verification block, and nothing cites it.

**C8 — Fidelity of the formalization to the text (added after closing).** Bastounis, Circelli and Hansen (arXiv:2610.08144) show that a kernel-checked Lean proof does not validate a natural-language argument unless the translation is faithful, and no kernel can check that. The statement on generative AI now ends with a paragraph that says so:
- the kernels certify that each Lean proof proves its Lean statement, not that the statement says exactly what the prose says;
- what was done to keep the two aligned: declaration names cited beside the claims (Appendix A, 1194 declarations), and audits comparing the cited statements with the text;
- errors may remain, from the author or the AI tools, as in any paper;
- where text and a cited Lean statement disagree, the Lean statement is what has been verified, and the text will be corrected to match in a revised version;
- the author takes full responsibility, including for any errors that remain.

The paper is cited as reference 113. No Lean file and no other text changed.

Re-check:
- PDF: still 68 pages, with 0 typesetting errors and 0 overfull boxes. The arXiv archive compiles clean.
- `check_lean_refs.py`: 1194 EP declarations, 8 mesh theorems, 131 files, OK.
- Numerics: 159 pass.
- `audit4_artifacts.py`: PASS, 2,236 expressions, 1,333 identifiers.
- `audit4_pagecheck.py`: 417 prose lines (previously 415), 0 not transferred.
- Visual check: pages 53 (AI statement) and 60 (reference 113), saved as `research/checker/visual/fidelity-53.png` and `fidelity-60.png`.
- Audit 4's records in `research/audit4/` were restored. The new reports are in `research/checker/`.

**C9 — What does not depend on the postulates (owner request, §1.5 added).** The introduction now ends with §1.5. It separates the physical reading of the construction (Postulates 1–5: strands, framed knots, mass as heat-kernel cost) from what is checked:
- the formal results are theorems about the stated mathematical objects, checked by three kernels, and hold whatever those objects are taken to describe;
- the mass formula is a definite function of the four inputs, and its agreement with data (§9) is a numerical property of that function;
- if a postulate were refuted, the theorems and the agreement would stand; only the explanation would change, and the postulates could be revised or replaced by any structure supplying the same invariant data, as §1.3 already allows;
- the central result is the formula: the masses from four inputs, one of which carries a unit. The section adds "to the author's knowledge, no other calculation reproduces these masses from fewer inputs", an awareness statement and not a survey.

No formula, value or Lean reference changed, and no existing section number moved.

Re-check:
- PDF: **69 pages**, because §2 now starts on page 4. 0 typesetting errors, 0 overfull boxes. The arXiv archive builds clean in two passes without shell escape.
- `check_lean_refs.py`: 1194 EP declarations, 8 mesh theorems, 131 files, OK.
- Numerics: 159 pass.
- `audit4_artifacts.py`: PASS, 2,237 expressions, 1,333 identifiers, all 69 pages.
- `audit4_pagecheck.py`: 420 prose lines, 0 not transferred.
- Visual check: pages 3 and 4 (`research/checker/visual/postulates-03.png` and `postulates-04.png`).

## 5. Re-verification after the cleanup

| Check | Result |
|---|---|
| Guarded `lake build` (`final-library-build.log`) | `Build completed successfully (18448 jobs)`, service `Result=success` |
| `tools/check_lean_refs.py Draft.md` | `references: 1194 EP declarations, 8 mesh theorems, 131 files — OK` |
| `tools/check_lean_refs.py Hypothesis.md` | `references: 324 EP declarations — OK` |
| Lean `#print axioms` over the 1,511 reported declarations | `[propext, Classical.choice, Quot.sound]` 1,427; `[propext, Quot.sound]` 18; `[propext]` 13; `[Quot.sound]` 1; no axioms 52; nothing else |
| `tools/check_companion_port.py` | passes: exact source correspondence, standard axioms only |
| `sorry` (comments stripped, the reference checker's own test) | 0 of 132 Lean files |
| **nanoda** on the new export (`nanoda.log`) | **`Checked 65906 declarations with no errors`**, exit 0; axioms exactly the three; 572 s |
| **con-leche** (`conleche.log`) | **`accepted 63610 declarations (--verified)`**, exit 0; 66,954 environment constants; 228 s |
| Inventory (`inventory.json`) | 65,906 declarations (50,021 theorems), 3 axioms, nothing unsafe or partial, no `sorryAx`; all 1,194 cited declarations present |
| Export provenance | 5,471 constants; SHA-256 `dc85c2fb…7765b` (`export.sha256`), built from the sources in `sources.sha256` |
| Negative controls | as in §3, for both kernels |
| `tools/audit4_numerics.py` | **159 assertions pass at 50 and 80 digits** on the final master |
| PDF and archive (`tools/build_rxiv.py`, `tools/package_rxiv.py`) | **68 pages**, all portrait; 0 typesetting errors; 0 overfull boxes; clean two-pass build of the arXiv archive without shell escape (`rxiv/build-audit.json`) |
| `tools/audit4_artifacts.py` | PASS: 2,236 mathematical expressions, 1,333 formal identifiers, all 68 pages, current archive and hashes. The identifier count equals Round 14's. There is one more formula, because the C7 rewording splits "$E_0=m(N)$" into "$E_0$ and $m(N)$". |
| `tools/audit4_pagecheck.py` | 415 prose lines checked, 0 not transferred, every page maps to master content |
| Visual check | pages 14 (§4.8), 53 (AI statement), 59 (references 95–112) and 60 (Appendix A) read in `research/checker/visual/` |

The PDF-transfer tools write into `research/audit4/`. Audit 4's `pagecheck.json`, `artifact-check.json` and `pages.txt` were restored after each run, and this audit's outputs are in `research/checker/`. `tools/check_companion_port.py` always writes its report to `research/hypothesis/companion-port-check.json` and `companion-axioms.log`. Both were rewritten by this audit's run with the same content as Round 14: PASS, 6 source modules, 149 public theorems, 147 on all three standard axioms and 2 on `propext` and `Quot.sound`. `research/audit4/numerics.json` is regenerated on the final master by design, because `audit4_artifacts.py` refuses a report computed on an older manuscript; a copy is `research/checker/numerics.json`.

## 6. Final verdict

**Accept. The paper is closed.**

- **Three kernels.** The formal content is confirmed by three kernels, two of them independent of Lean's code:
  - Lean's C++ kernel;
  - nanoda, a Rust kernel;
  - con-leche, a kernel in Lean whose verified mode comes with a proof that it accepts no proof of `False`.
- **What they checked.** Both external kernels checked the whole export: the EP library, the companion port, and every Lean core and Mathlib declaration they use.
- **Axioms and `sorry`.** Neither external kernel nor Lean's `#print axioms` finds anything beyond `propext`, `Classical.choice` and `Quot.sound`. No `sorry` occurs.
- **Cleanup.** The cleanup changed proofs. The only statement changes are five theorems freed of an unused instance argument.
- **Manuscript.** Every cited declaration exists and is checked by all three kernels, the printed numbers reproduce, and the 69-page PDF carries the master content in full. The AI statement also sets out what kernel checking does not cover: whether the prose matches the formal statements. On a disagreement, the verified Lean statement takes precedence (C8).

The limits of the formal check are unchanged from Audit 4. A kernel confirms that a proof establishes its stated theorem; it cannot confirm that a stated hypothesis is the right physics. The physical identifications the paper itself labels as hypotheses remain hypotheses:
- the framing action and its connection from the strand dynamics;
- the phase, normalization and sector prescriptions;
- lattice–continuum matching;
- normalized joint evidence.

## 7. Final record

| File | SHA-256 before | SHA-256 after |
|---|---|---|
| `Draft.md` | `3b1ab786117fa1b83e257850782f717fd8fb8aa47e5250d38a261063b413a5a6` | `929b716edbd9bfe3c64a0734694da31d59cab9f7dfff5dd4d9247465ee158087` (C9) |
| `rxiv/Draft.pdf` | `25a3625f8028211ba567b1c3ac40c8ceaa876cca6c95087d006469c3931b53e7` (67 pp.) | `9f3ca5f070561aeb4c64f6edc2a15c9eaffcde571e6fbadc42110924432217bd` (69 pp., C9) |
| `rxiv/Draft-arxiv.zip` | `6e9d32b4ef97d5c2eed6f8a6a66479d8035501ab3a5937436f1ab95ca45a9a6a` | `fa75fa72e3e48356c5e3f5d729bc34094bf1b474b2894f38551a6fa3abf10adb` (C9) |
| Lean sources | `research/checker/before/sha256.txt` | `research/checker/sources.sha256` (written with the final export): 47 YMEP files changed by C1, none of `lean/proofs/*`; `lean/tmpv7tame4_.lean` moved (C5) |
