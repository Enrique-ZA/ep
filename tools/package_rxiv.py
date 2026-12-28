"""Use Rxiv-Maker's arXiv exporter, then verify the resulting clean ZIP."""
from pathlib import Path
import re,shutil,subprocess,tempfile,zipfile,json,hashlib
from rxiv_maker.engines.operations.prepare_arxiv import prepare_arxiv_package,create_zip_package
ROOT=Path(__file__).resolve().parent.parent
WORK=ROOT/'rxiv';OUT=WORK/'output';VENDOR=ROOT/'vendor/rxiv-maker-main'
readme=(VENDOR/'README.md').read_text()
bib=re.search(r'```bibtex\n([\s\S]*?)```',readme)[1]
(OUT/'03_REFERENCES.bib').write_text(bib)
(WORK/'03_REFERENCES.bib').write_text(bib)
(OUT/'Supplementary.tex').write_text('% All appendices are included in Draft.tex.\n')
shutil.copy2(VENDOR/'src/tex/style/rxiv_maker_style.cls',OUT/'rxiv_maker_style.cls')
package=prepare_arxiv_package(str(OUT),str(WORK/'arxiv-source'),str(WORK))
# Retain rxiv_maker_style.cls (required by Draft.tex), license, and credit; exclude unused SI/bbl.
for name in ['Supplementary.tex','Draft.bbl']:
 p=package/name
 if p.exists():p.unlink()
for p in (package/'FIGURES').iterdir():
 if p.suffix!='.pdf':p.unlink()
shutil.copy2(VENDOR/'LICENSE',package/'RXIV-MAKER-LICENSE.txt')
(package/'README.txt').write_text('Main document: Draft.tex\nCompile three times with pdflatex Draft.tex. No shell escape or network is needed.\nReferences are typeset in Draft.tex; 03_REFERENCES.bib preserves the Rxiv-Maker README citation.\nPrepared using Rxiv-Maker 1.24.3 (rxiv_maker_style.cls, single-column) with math/table compatibility adapters.\nContact: enriquenelson@proton.me\n')
archive=WORK/'Draft-arxiv.zip'
create_zip_package(package,str(archive),str(WORK))
with tempfile.TemporaryDirectory(prefix='ep-arxiv-verify-') as temp:
 with zipfile.ZipFile(archive) as z:z.extractall(temp)
 for _ in range(3):
  r=subprocess.run(['pdflatex','-no-shell-escape','-halt-on-error','-interaction=nonstopmode','Draft.tex'],cwd=temp,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,errors="replace")
  if r.returncode:raise RuntimeError(r.stdout[-3000:])
 log=(Path(temp)/'Draft.log').read_text(errors='replace')
 assert not re.search(r'^(?:! |Overfull |LaTeX Warning: .*undefined|Missing character)',log,re.M), 'Review typesetting log'
 shutil.copy2(Path(temp)/'Draft.pdf',WORK/'Draft.pdf')
 shutil.copy2(Path(temp)/'Draft.log',WORK/'verification.log')
from pypdf import PdfReader
pdf=PdfReader(WORK/'Draft.pdf')
assert all(p.rotation == 0 and float(p.mediabox.width)<float(p.mediabox.height) for p in pdf.pages), 'All pages must be portrait'
text='\n'.join(p.extract_text() or '' for p in pdf.pages)
for needle in ['enriquenelson@proton.me','Rxiv-Maker','10.1242/jcs.265183','Appendix G','8. Antiparticles','Typesetting acknowledgement','Fig. 1','Fig. 2','Fig. 3']:
 assert needle in text,needle
assert 'MATHBLOCKTOKEN' not in text and 'AMPERSANDTOKEN' not in text
(WORK/'build-audit.json').write_text(json.dumps({'pages':len(pdf.pages),'all_pages_portrait':True,'lean_reference_style':'serif; breaks at identifier separators','figures':3,'master_sha256':hashlib.sha256((ROOT/'Draft.md').read_bytes()).hexdigest(),'tex_sha256':hashlib.sha256((OUT/'Draft.tex').read_bytes()).hexdigest(),'pdf_sha256':hashlib.sha256((WORK/'Draft.pdf').read_bytes()).hexdigest(),'archive_sha256':hashlib.sha256(archive.read_bytes()).hexdigest(),'tool_version':'rxiv-maker 1.24.3','clean_archive_build':'passed; two pdflatex passes without shell escape','typesetting_errors':0,'overfull_boxes':0,'contact':'enriquenelson@proton.me'},indent=2)+'\n')
print('Verified clean source archive:',archive)
