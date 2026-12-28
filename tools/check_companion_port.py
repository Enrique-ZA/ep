#!/usr/bin/env python3
"""Check exact companion source correspondence and every ported public theorem.

Run inside EP's existing guarded verifier. The only allowed source edits
are the explicit fundamental-group End adapter and its congruence lambda;
removing these must restore the archived original bytes exactly.
"""
from pathlib import Path
import hashlib,json,os,re,tarfile,sys
from check_lean_refs import check_ep,strip_comments
ROOT=Path(__file__).resolve().parent.parent
OUT=ROOT/'research/hypothesis/round14'

def reverse_adapters(text):
    for old,new in [
      ('(fun q => windingNumber p (FundamentalGroup.fromPath q))','(windingNumber p)'),
      ('(fun q => windingNumber (FundamentalGroup.fromPath q))','windingNumber'),
      ('(fun q => transportedWinding e (FundamentalGroup.fromPath q))','(transportedWinding e)')]:
        text=text.replace(old,new)
    token='(FundamentalGroup.fromPath '
    while token in text:
        start=text.index(token);depth=0
        for end in range(start,len(text)):
            depth+=(text[end]=='(')-(text[end]==')')
            if depth==0:break
        text=text[:start]+text[start+len(token):end]+text[end+1:]
    return text

def main():
    assert os.environ.get('EP_LEAN_GUARDED')=='1','Use lean/run_safe.sh'
    rows=json.loads((OUT/'companion-source-closure.json').read_text())
    names=[]
    with tarfile.open(OUT/'companion-originals.tar.gz') as archive:
        for row in rows:
            rel=row['module'].replace('.','/')+'.lean'
            original=archive.extractfile(rel).read()
            assert hashlib.sha256(original).hexdigest()==row['source_sha256'],rel
            ported=(ROOT/'lean'/rel).read_text()
            assert hashlib.sha256(ported.encode()).hexdigest()==row['ported_sha256'],rel
            assert reverse_adapters(ported).encode()==original,('Unreviewed source change',rel)
            assert not re.search(r'\b(?:sorry|admit|axiom)\b',strip_comments(ported)),rel
            namespaces=re.findall(r'^namespace\s+(\w+)',ported,re.M)
            assert len(namespaces)==1,(rel,namespaces)
            decls=re.findall(r'^(?:@\[[^\n]*\]\s*)?(?:theorem|lemma)\s+([\w\u0080-\uffff\']+)',ported,re.M)
            names.extend(namespaces[0]+'.'+decl for decl in decls)
    with (ROOT/'research/hypothesis/companion-axioms.log').open('w') as report:
        bad=check_ep(sorted(set(names)),report)
    assert not bad,bad
    summary={'status':'PASS','source_modules':len(rows),'public_theorems_type_axiom_checked':len(set(names)),
             'allowed_source_edits':'FundamentalGroup.fromPath adapter and congruence lambda only',
             'standard_axioms_only':True}
    (ROOT/'research/hypothesis/companion-port-check.json').write_text(json.dumps(summary,indent=2)+'\n')
    print(json.dumps(summary,indent=2))
    return 0
if __name__=='__main__':sys.exit(main())
