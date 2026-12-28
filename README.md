# Derivation of the Standard Model Mass Spectrum from Strands, $\alpha$, $G$ and the Heat-Kernel Charge Cost

[![Preprint DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25713191.svg)](https://doi.org/10.5281/zenodo.25713191)
[![Software DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25713013.svg)](https://doi.org/10.5281/zenodo.25713013)

Companion archive for **Enrique Nelson** (2026), containing the single-column preprint PDF, canonical manuscript source, reproducible figures, self-contained arXiv LaTeX source, high-precision numerical verification scripts, computational C programs, and the three-kernel-verified Lean 4 formalization.

## Repository Contents

- `Draft.pdf` — 53-page single-column preprint PDF (typeset with Rxiv-Maker `rxiv_maker_style.cls`; 0 overfull boxes, Times/Helvetica/Inconsolata/Liberation Sans, all `2,237` mathematical expressions and `1,333` formal identifiers verified).
- `Draft.md` — Canonical master manuscript source.
- `FIGURES/` — Reproducible vector PDF & PNG figures (`spectrum`, `residuals`, `neutrinos`) and numerical output `data.json`.
- `arxiv-source/` — Self-contained 8-file LaTeX source (`Draft.tex`, `rxiv_maker_style.cls`, `03_REFERENCES.bib`, `README.txt`, `RXIV-MAKER-LICENSE.txt`, and `FIGURES/*.pdf`) verified to compile in three `pdflatex` passes without shell escape.
- `lean/` — Complete Lean 4 (`v4.36.0-rc2`) development with pinned Mathlib (`9d581dfff2e41de989072ea63abf3daf69311520`):
  - `YMEP.lean` + `YMEP/` (`125` Lean modules certifying `1,194` cited declarations across Sections 1–10 and Appendices A–G, with zero compiler warnings and zero `sorry`)
  - `proofs/` (`6` source-ported framing modules from the companion mesh paper, `CompanionMesh`)
  - `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `run_safe.sh`
- `Source/` — Reference C programs (`particles.c`, `particles_scan.c`) and clean scan/residual datasets referenced in Appendix A.
- `tools/` — High-precision numerical verifier (`audit4_numerics.py` — 159 assertions at 50 and 80 digits), Lean reference & companion-port checkers (`check_lean_refs.py`, `check_companion_port.py`), figure generator (`figures_rxiv.py`), and Rxiv-Maker build/packaging/transfer scripts (`build_rxiv.py`, `package_rxiv.py`, `audit4_artifacts.py`, `audit4_pagecheck.py`).
- `checker/` & `Audit-Final-Checker.md` — External three-kernel verification scripts (`MainDual.lean`, `run_checkers.sh`, `inventory.py`, `statements.py`, `verify.sh`) and final kernel logs (`nanoda.log`, `conleche.log`, `inventory.json`, `negative-controls.log`, `sources.sha256`, `export.sha256`, `sorry.log`, `numerics.json`).
- `LICENSE`, `CITATION.cff`, `.gitignore` — Licensing and citation metadata formatted for GitHub–Zenodo archiving.

## Verification & Reproduction

### 1. Build and verify the Lean 4 library (requires `leanprover/lean4:v4.36.0-rc2`)

```bash
cd lean
lake exe cache get
lake build YMEP CompanionMesh
cd ..
python3 tools/check_lean_refs.py Draft.md
```

The complete `YMEP` + `CompanionMesh` export (`5,471` project constants, `65,906` total closure declarations) was independently verified across three kernels with zero `sorry` across all 132 Lean files and transitive axioms strictly confined to `{propext, Classical.choice, Quot.sound}`:

- Lean 4 C++ kernel (`v4.36.0-rc2`): `0` code warnings in `YMEP`, `1,194` cited declarations verified
- `nanoda` (Rust, `0.4.32`): `65,906` declarations accepted
- `con-leche --verified` (verified Lean kernel): `63,610` declarations accepted (`66,954` environment constants)

See `Audit-Final-Checker.md` and `checker/` for full reproduction commands, negative controls, and SHA-256 provenance records.

### 2. Run the 50- and 80-digit numerical audit (requires Python 3 + `mpmath`)

```bash
python3 tools/audit4_numerics.py
```

### 3. Companion Mesh Paper

This paper cites the standalone companion formalization:
- Enrique Nelson, *Dimensionless Invariants and Convergence on a Close-Packed Hexagonal Mesh* (2026) — Preprint: [10.5281/zenodo.25659781](https://doi.org/10.5281/zenodo.25659781) (`v1.0.0`: [10.5281/zenodo.25659782](https://doi.org/10.5281/zenodo.25659782)) · Software archive: [10.5281/zenodo.25659631](https://doi.org/10.5281/zenodo.25659631) (`v1.0.0`: [10.5281/zenodo.25659632](https://doi.org/10.5281/zenodo.25659632)) · GitHub: `https://github.com/Enrique-ZA/hex-mesh`.

## License

- **Manuscript & figures (`Draft.pdf`, `Draft.md`, `FIGURES/`, `arxiv-source/`):** Creative Commons Attribution 4.0 International (CC BY 4.0).
- **Lean 4 formalization, C source programs, and verification scripts (`lean/`, `Source/`, `tools/`, `checker/`):** MIT License (see `LICENSE`).

## Citation

Use GitHub's **Cite this repository** button (backed by `CITATION.cff`), or cite the archived Zenodo DOIs once published:

- **Preprint (CC BY 4.0, all versions):** [10.5281/zenodo.25713191](https://doi.org/10.5281/zenodo.25713191)
- **Software archive (MIT, all versions):** [10.5281/zenodo.25713013](https://doi.org/10.5281/zenodo.25713013)
