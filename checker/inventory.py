#!/usr/bin/env python3
"""Inventory of an EP lean4export NDJSON export (independent of the kernels that check it).

usage: inventory.py EXPORT.ndjson OUT.json   (run from EP/)
Counts declarations by kind, lists every axiom, flags unsafe/partial definitions, and resolves every
`[[YMEP.…]]` declaration reference of Draft.md against the exported (kernel-checked) declarations.
"""
import json, re, sys
from pathlib import Path
src, out = Path(sys.argv[1]), Path(sys.argv[2])
names = {0: ""}; kinds = {}; axioms = []; decls = {}; unsafe = []
for line in src.open():
    o = json.loads(line)
    if "in" in o:
        p = names[o["str"]["pre"]] if "str" in o else names[o["num"]["pre"]]
        s = o["str"]["str"] if "str" in o else str(o["num"]["i"])
        names[o["in"]] = (p + "." + s) if p else s; continue
    for k in ("axiom", "def", "opaque", "thm", "quot"):
        if k in o:
            n = names[o[k]["name"]]; kinds[k] = kinds.get(k, 0) + 1; decls[n] = k
            if k == "axiom": axioms.append(n)
            if o[k].get("isUnsafe") or o[k].get("safety") in ("unsafe", "partial"): unsafe.append(n)
    if "inductive" in o:
        for part, key in (("types", "inductive"), ("ctors", "ctor"), ("recs", "rec")):
            for v in o["inductive"][part]:
                n = names[v["name"]]; kinds[key] = kinds.get(key, 0) + 1; decls[n] = key
                if v.get("isUnsafe"): unsafe.append(n)
draft = Path("Draft.md").read_text()
cited = sorted(set(re.findall(r"\[\[(YMEP\.[^\]\s]+)\]\]", draft)))
unresolved = [c for c in cited if c not in decls]
res = dict(export=str(src), export_bytes=src.stat().st_size, declarations=len(decls), by_kind=kinds,
           axioms=sorted(axioms), unsafe_or_partial=unsafe,
           project_declarations=sum(1 for n in decls if n.startswith(("YMEP.", "MeshFramedCycle", "Mesh"))),
           cited_declarations=len(cited), cited_unresolved=unresolved,
           sorry_axiom_present="sorryAx" in decls)
out.write_text(json.dumps(res, indent=1) + "\n")
print(json.dumps({k: v for k, v in res.items() if k != "export"}, indent=1))
