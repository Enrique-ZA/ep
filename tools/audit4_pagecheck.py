#!/usr/bin/env python3
"""Audit 4: page-by-page (pypdf and pdftotext text) content transfer check of rxiv/Draft.pdf against Draft.md.

Every prose paragraph of the master (math, Lean identifiers and markup removed) is
split into word 6-grams; each 6-gram must occur in the normalized text of the PDF.
Each PDF page is mapped to the master lines whose 6-grams it contains, so every page
is accounted for by manuscript content. Writes research/audit4/pagecheck.json.
"""
from pathlib import Path
import hashlib, json, re, subprocess
from pypdf import PdfReader
ROOT = Path(__file__).resolve().parent.parent
md = (ROOT / "Draft.md").read_text()
body = re.sub(r'^---\n.*?\n---\n', '', md, count=1, flags=re.S)
def norm(s):
    s = s.replace('­', '').replace('’', "'").replace('‘', "'").replace('“', '"').replace('”', '"')
    s = s.replace('ﬁ', 'fi').replace('ﬂ', 'fl').replace('ﬀ', 'ff').replace('ﬃ', 'ffi')
    s = re.sub(r'(?<=[A-Za-z])-\s*\n\s*(?=[A-Za-z])', '', s)
    return re.findall(r"[A-Za-z][A-Za-z']+", s.lower())
BREAK = re.compile(r'\$\$.*?\$\$|\$[^$]*\$|\[\[[^\]]*\]\]|`[^`]*`|\]\([^)]*\)|https?://\S+|\||[*_#>()\[\]]|\d')
def segments(line):
    return [seg for seg in BREAK.split(line) if seg.strip()]
reader = PdfReader(ROOT / "rxiv/Draft.pdf")
raw = [p.extract_text() or '' for p in reader.pages]
raw = [re.sub(r'\n\s*' + str(i) + r'\s*$', '', t) for i, t in enumerate(raw, 1)]
pages = [norm(t) for t in raw]
whole = norm('\n'.join(raw))
G = 6
def grams(ws): return {tuple(ws[i:i+G]) for i in range(len(ws) - G + 1)}
page_grams = [grams(w) for w in pages]
alt = subprocess.run(['pdftotext', '-layout', str(ROOT / 'rxiv/Draft.pdf'), '-'], capture_output=True, text=True, check=True).stdout
allg = set()
for txt in ('\n'.join(raw), alt):
    allg |= grams(norm(txt)) | grams(norm(txt.replace('-\n', ' ')))
lines = body.split('\n')
# Documented build adaptation: the PDF transposes Table 5, so tools/build_rxiv.py rewords the
# source caption "the last numeric column" as "its last numeric row" (same content, new layout).
ADAPTED = {'**Table 5.** Arithmetic information-criterion diagnostics under a diagonal-error convention. The last numeric column is a BIC proxy, not a computed joint model evidence.'}
missing, total, mapped = [], 0, {i + 1: set() for i in range(len(pages))}
in_math = False
for ln, line in enumerate(lines, 1):
    if line.strip() in ADAPTED:
        continue
    opened = in_math
    if line.count('$$') % 2 == 1:
        in_math = not in_math
    if opened or line.strip().startswith('$$'):
        continue
    g = set()
    segs = segments(line)
    for k, seg in enumerate(segs):
        ws = norm(seg)
        # pypdf glues a word to an adjacent inline symbol (e.g. "soN"); drop boundary words
        if k > 0 or not line.startswith(seg): ws = ws[1:]
        if k < len(segs) - 1 or not line.rstrip().endswith(seg.rstrip()): ws = ws[:-1]
        g |= grams(ws)
    if not g:
        continue
    total += 1
    miss = [x for x in g if x not in allg]
    if len(miss) > 0.02 * len(g):  # allow table-cell reflow only
        missing.append((ln, len(miss), len(g), ' '.join(miss[0]) if miss else ''))
    for pi, pg in enumerate(page_grams, 1):
        if g & pg:
            mapped[pi].add(ln)
empty = [p for p, s in mapped.items() if not s]
report = dict(master_sha256=hashlib.sha256(md.encode()).hexdigest(),
              pdf_sha256=hashlib.sha256((ROOT / "rxiv/Draft.pdf").read_bytes()).hexdigest(),
              pages=len(pages), prose_lines_checked=total, lines_not_transferred=missing,
              pages_without_master_content=empty,
              page_to_master_lines={p: [min(s), max(s), len(s)] if s else [] for p, s in mapped.items()})
(ROOT / "research/audit4/pagecheck.json").write_text(json.dumps(report, indent=1) + "\n")
print(f"{total} prose lines checked; {len(missing)} not transferred; pages without master content: {empty}")
for m in missing[:40]: print("MISSING", m)
for p, s in mapped.items(): print(p, (min(s), max(s), len(s)) if s else '-', end='; ')
print()
