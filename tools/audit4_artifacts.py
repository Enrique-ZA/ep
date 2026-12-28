#!/usr/bin/env python3
"""Check the complete current manuscript-to-archive/PDF transfer.

Run with .venv-rxiv/bin/python tools/audit4_artifacts.py after packaging.
All mathematical expressions and formal-reference identifiers are checked in
the generated TeX; all formal identifiers are checked in extracted PDF text.
Every PDF page is extracted and fingerprinted. These are transfer checks, not
a proof of the mathematical claims or of every visual layout detail.
"""
from pathlib import Path
import hashlib
import json
import re
import zipfile
from pypdf import PdfReader

ROOT=Path(__file__).resolve().parent.parent
OUT=ROOT/'research/audit4'
digest=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
master=(ROOT/'Draft.md').read_text()
body=re.sub(r'^---\n.*?\n---\n','',master,count=1,flags=re.S)
tex=(ROOT/'rxiv/output/Draft.tex').read_text()
canon=lambda s:re.sub(r'\s+','',s.replace(r'\allowbreak','').replace(r'\_','_'))
tex_compact=canon(tex)
formulas=re.findall(r'\$\$[\s\S]*?\$\$|(?<!\\)\$[^\n$]+\$',body)
missing=[]
for expr in formulas:
    inner=expr[2:-2] if expr.startswith('$$') else expr[1:-1]
    if canon(inner) not in tex_compact:
        missing.append(expr)
assert not missing, ('Mathematics missing from TeX',missing)
refs=set(re.findall(r'\[\[([^\]]+)\]\]',body))
assert all(canon(ref) in tex_compact for ref in refs), 'Formal identifier missing from TeX'
with zipfile.ZipFile(ROOT/'rxiv/Draft-arxiv.zip') as archive:
    assert archive.read('Draft.tex').decode()==tex, 'Archive TeX is stale'
reader=PdfReader(ROOT/'rxiv/Draft.pdf')
pages=[]
all_text=[]
for i,page in enumerate(reader.pages,1):
    text=page.extract_text() or ''
    assert len(text.strip())>30, ('Empty or nearly empty page',i)
    assert '\ufffd' not in text, ('Replacement character',i)
    assert page.rotation==0 and page.mediabox.height>page.mediabox.width
    pages.append(dict(page=i,characters=len(text),sha256=hashlib.sha256(text.encode()).hexdigest()))
    # A reference may continue on the next page. Remove only that page's own
    # terminal folio / rxiv running footer before concatenating with the next page.
    cleaned = re.sub(r'\n(?:'+str(i)+r'\s+Nelson\s*\|\s*[^\n]+|Nelson\s*\|\s*[^\n]+\s+'+str(i)+r'|rxiv-maker\s*\|\s*Nelson\s*\|\s*[^\n]+|'+str(i)+r')\s*$', '', text)
    all_text.append(cleaned)
pdf_text='\n'.join(all_text)
# Text extraction can split identifiers across lines; remove those spaces.
# TeX's text font renders ASCII apostrophes as right single quotation marks.
pdf_compact=canon(pdf_text).replace('\u00ad','').replace('’', "'")
missing_refs=sorted(r for r in refs if canon(r) not in pdf_compact)
assert not missing_refs, ('Formal identifiers missing from PDF',missing_refs)
for title in ['Abstract','11. Conclusion','Appendix A','Appendix B','Appendix C',
              'Appendix D','Appendix E','Appendix F','Appendix G']:
    assert canon(title) in pdf_compact, ('Section missing',title)
meta=json.loads((ROOT/'rxiv/build-audit.json').read_text())
assert meta['master_sha256']==digest(ROOT/'Draft.md')
assert meta['tex_sha256']==digest(ROOT/'rxiv/output/Draft.tex')
assert meta['pdf_sha256']==digest(ROOT/'rxiv/Draft.pdf')
assert meta['archive_sha256']==digest(ROOT/'rxiv/Draft-arxiv.zip')
num=json.loads((OUT/'numerics.json').read_text())
assert num['manuscript_sha256']==digest(ROOT/'Draft.md'), 'Numerical audit uses stale manuscript'
report=dict(status='PASS',master_sha256=digest(ROOT/'Draft.md'),
            mathematical_expressions_preserved=len(formulas),formal_identifiers_preserved=len(refs),
            pages=pages,build=meta)
(OUT/'artifact-check.json').write_text(json.dumps(report,indent=2)+'\n')
(OUT/'pages.txt').write_text('\n\n'.join(f'PAGE {i}\n{text}' for i,text in enumerate(all_text,1)))
print(f'PASS: {len(formulas)} mathematical expressions; {len(refs)} formal identifiers; all {len(pages)} PDF pages; current archive and hashes')
