#!/usr/bin/env python3
"""Check every Lean reference in a markdown file.

Reference syntax (inside the markdown):
  [[YMEP.Ns.name]]            a declaration of the EP project (lean/YMEP)
  [[mesh:Namespace.name]]     a theorem of the companion mesh project (../mesh/proofs)
  [[file:YMEP/Foo.lean]]      a file of the EP project

Checks
  EP declarations   `#print axioms` must report only propext / Classical.choice / Quot.sound
                    (no sorryAx); `#check @name` is written to the report so the hypotheses of
                    the statement can be reviewed against the allowed inputs.
  mesh theorems     the theorem is declared in a file with `namespace Namespace`, the file has no `sorry`.
  files             the file exists, is imported by lean/YMEP.lean (directly), contains no `sorry`.

Usage: check_lean_refs.py FILE.md [--report REPORT.txt]
Exit status 0 only if every reference passes. Run via lean/run_safe.sh so all
children remain inside its aggregate memory limit and live-job guard.
"""
import re, subprocess, sys, pathlib, tempfile, os

ROOT = pathlib.Path(__file__).resolve().parent.parent          # YM/EP
LEAN = ROOT / "lean"
MESH = ROOT.parent / "mesh" / "proofs"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
TOK = re.compile(r"\[\[([^\]\s]+)\]\]")


def strip_comments(s):
    s = re.sub(r"/-.*?-/", "", s, flags=re.S)
    return re.sub(r"--[^\n]*", "", s)


def has_sorry(path):
    return re.search(r"\bsorry\b", strip_comments(path.read_text())) is not None


def check_files(files):
    bad = []
    top = (LEAN / "YMEP.lean").read_text()
    for f in files:
        p = LEAN / f
        mod = f[:-5].replace("/", ".")
        if not p.exists():
            bad.append(f"file missing: {f}")
        elif f"import {mod}" not in top:
            bad.append(f"file not imported by YMEP.lean: {f}")
        elif has_sorry(p):
            bad.append(f"sorry in file: {f}")
    return bad


def check_mesh(names):
    bad = []
    files = {p: p.read_text() for p in MESH.glob("*.lean")}
    for full in names:
        ns, _, thm = full.rpartition(".")
        hit = [p for p, t in files.items()
               if re.search(rf"^namespace\s+{re.escape(ns)}\b", t, re.M)
               and re.search(rf"^(theorem|lemma|def|noncomputable def)\s+{re.escape(thm)}\b", t, re.M)]
        if not hit:
            bad.append(f"mesh declaration not found: {full}")
        elif any(has_sorry(p) for p in hit):
            bad.append(f"sorry in mesh file {hit[0].name}: {full}")
    return bad


def check_ep(names, report):
    if not names:
        return []
    lines = ["import YMEP", ""]
    for n in names:
        lines.append(f"#check @{n}")
        lines.append(f"#print axioms {n}")
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False, dir=str(LEAN)) as f:
        f.write("\n".join(lines) + "\n")
        tmp = f.name
    try:
        cmd = ["lake", "env", "lean", "-j1", "-DElab.async=false", tmp]
        r = subprocess.run(cmd, cwd=str(LEAN), capture_output=True, text=True)
    finally:
        os.unlink(tmp)
    out = r.stdout + r.stderr
    report.write(out)
    bad = []
    for n in names:
        if re.search(rf"unknown (constant|identifier)[^\n]*{re.escape(n)}", out):
            bad.append(f"EP declaration not found: {n}")
            continue
        m = re.search(rf"'{re.escape(n)}' depends on axioms: \[([^\]]*)\]", out)
        if m is None:
            if re.search(rf"'{re.escape(n)}' does not depend on any axioms", out):
                continue
            bad.append(f"no axiom report for: {n}")
            continue
        axioms = {a.strip() for a in m.group(1).split(",") if a.strip()}
        if axioms - ALLOWED:
            bad.append(f"axioms {sorted(axioms - ALLOWED)} in: {n}")
    # Theorem names can contain "error" (for example seesaw_relative_error).
    # Lean's exit status, not a substring of successful #check output, signals failure.
    if r.returncode != 0 and not bad:
        bad.append("Lean reported errors; see report")
    return bad


def main():
    if os.environ.get("EP_LEAN_GUARDED") != "1":
        print("Run through bash lean/run_safe.sh python3 tools/check_lean_refs.py FILE.md [--report REPORT].")
        return 2
    args = sys.argv[1:]
    if not args:
        print(__doc__)
        return 2
    md = pathlib.Path(args[0])
    rep = pathlib.Path(args[args.index("--report") + 1]) if "--report" in args else pathlib.Path("/dev/null")
    toks = TOK.findall(md.read_text())
    ep = sorted({t for t in toks if t.startswith("YMEP.")})
    mesh = sorted({t[5:] for t in toks if t.startswith("mesh:")})
    files = sorted({t[5:] for t in toks if t.startswith("file:")})
    other = [t for t in toks if not (t.startswith("YMEP.") or t.startswith("mesh:") or t.startswith("file:"))]
    bad = [f"unrecognised reference: [[{t}]]" for t in other]
    bad += check_files(files)
    bad += check_mesh(mesh)
    with open(rep, "w") as r:
        bad += check_ep(ep, r)
    print(f"references: {len(ep)} EP declarations, {len(mesh)} mesh theorems, {len(files)} files")
    for b in bad:
        print("FAIL:", b)
    print("OK" if not bad else f"{len(bad)} failure(s)")
    return 0 if not bad else 1


if __name__ == "__main__":
    sys.exit(main())
