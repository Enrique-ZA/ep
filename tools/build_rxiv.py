"""Build Draft.md with the Rxiv-Maker distribution supplied in the ZIP.
Run with .venv-rxiv/bin/python tools/build_rxiv.py.
"""
from pathlib import Path
import re, shutil, subprocess, sys
ROOT=Path(__file__).resolve().parent.parent
WORK=ROOT/'rxiv'; OUT=WORK/'output'
sys.path.insert(0,str(ROOT/'tools'))
from rxiv_maker.converters.md2tex import convert_markdown_to_latex
s=(ROOT/'Draft.md').read_text()
s=re.sub(r'^---\n.*?\n---\n','',s,count=1,flags=re.S)
s=re.sub(r'\[([^]\n]+)\]\(\.\./[^)]+\)',r'\1',s)
# Preserve all Lean identifiers; the LaTeX adapter styles them as serif references.
s=re.sub(r'\[\[([^\]]+)\]\]',lambda m:'`'+m[1]+'`',s)
s=s.replace('> **Formal verification', '**Formal verification')
# Audit 4 (A4-22): no blockquote marker may reach the PDF as a literal '>' character.
s=re.sub(r'(?m)^> ?','',s)
# The paper already supplies explicit section numbers.
s=s.replace('\n---\n','\n')
s=s.replace('**Table 5.** Information-criterion diagnostics under the convention below.\n','')
s=s.replace('**Table 5.** Arithmetic information-criterion diagnostics under a diagonal-error convention. The last numeric column is a BIC proxy, not a computed joint model evidence.\n','Table 5 lists arithmetic information-criterion diagnostics under a diagonal-error convention. Its last numeric row is a BIC proxy, not a computed joint model evidence.\n')
credit='''## Typesetting acknowledgement

This manuscript was typeset using Rxiv-Maker, developed by Bruno M. Saraiva, Rita Carlota, António D. Brito, Iván Hidalgo-Cenalmor, Guillaume Jacquemet and Ricardo Henriques. Citation: “Rxiv-Maker: an automated template engine for streamlined scientific publications,” Journal of Cell Science (2026), doi:10.1242/jcs.265183. The supplied MIT-licensed distribution and its README citation are retained with the build sources.
'''
s=s.replace('## Use of generative AI',credit+'\n## Use of generative AI')
figs=[('## 7. Assigning integers', 'spectrum','Low-winding spectrum. Filled circles denote FREE sectors; squares denote the Alexander-LOCKED class. The pinned formula applies only at N = 5; higher LOCKED labels use the extended slip branch. Only the electron, up and down assignments are labelled.'),('### 7.4 Identification margins','residuals','Mass residuals from Table 3 (rounded published pulls). Filled markers are fixed integer assignments; open markers are selected assignments. The shaded band is one marginal combined standard uncertainty with the leading-integer scale response; this diagonal visualization does not replace the covariance analysis.'),('## 8. Antiparticles','neutrinos','Exact finite-gap neutrino predictions compared with the two NuFIT 6.0 variants. Horizontal bars show the quoted one-sigma intervals, and diamonds show the model. The two splittings remain within both intervals; mass units and scale factors are indicated on each axis.')]
for loc,name,caption in figs:
 s=s.replace(loc,f'![](FIGURES/{name}.pdf)\n{{#fig:{name}}} {caption}\n\n'+loc,1)
header=re.match(r'^---\n.*?\n---\n',(ROOT/'Draft.md').read_text(),flags=re.S)[0]
(WORK/'Draft.md').write_text(header+'\n'+s)
(WORK/'01_MAIN.md').write_text(s)
# Keep author-year references and all appendices in their existing order.
math_blocks={}
def protect_math(m):
 key=f'MATHBLOCKTOKEN{len(math_blocks):05d}END'
 expr=m.group(0)
 if expr.startswith('$$'):
  math_blocks[key]='\\[\\maxsizebox{\\textwidth}{!}{$\\displaystyle '+expr[2:-2]+'$}\\]'
 else:math_blocks[key]=expr.replace(',', r',\allowbreak ') 
 return key
protected=re.sub(r'\$\$[\s\S]*?\$\$|(?<!\\)\$[^\n$]+\$',protect_math,s)
body=convert_markdown_to_latex(protected.replace('&','AMPERSANDTOKEN'))
body=body.replace('AMPERSANDTOKEN',r'\&')
for key,value in math_blocks.items():
 assert key in body, f'Missing mathematical expression: {key}'
 body=body.replace(key,value)
assert 'MATHBLOCKTOKEN' not in body
body=body.replace('\\begin{table*}', '\\begin{table}').replace('\\end{table*}', '\\end{table}')
body=body.replace('\\begin{figure*}', '\\begin{figure}').replace('\\end{figure*}', '\\end{figure}')
# Native converter outputs unnumbered level-two section headings.
# Adapt native table output to multipage, single-column physics-preprint tables.
def table_layout(m):
 t=m.group(0)
 inner=re.search(r'\\begin\{tabularx?\}(?:\{\\textwidth\})?\{[^\n]*\}\n([\s\S]*?)\\end\{tabularx?\}',t)
 if not inner:return t
 rows=[re.split(r'(?<!\\)\s*&\s*',line.strip().removesuffix(r'\\').strip()) for line in inner[1].splitlines() if ' & ' in line]
 n=len(rows[0])
 assert all(len(row)==n for row in rows), repr(rows)
 def panel(indices,weights,title=None):
  count=len(indices)
  spec=''.join(r'>{\raggedright\arraybackslash}p{'+f'{w:.4f}\\dimexpr\\linewidth-{2*count}\\tabcolsep\\relax'+'}' for w in weights)
  lines=[]
  if title:lines.append(r'\multicolumn{'+str(count)+r'}{l}{\textbf{'+title+r'}}\\[6pt]')
  lines.extend([r'\toprule',' & '.join(rows[0][i] for i in indices)+r'\\',r'\midrule'])
  lines.extend(' & '.join(row[i] for i in indices)+r'\\[3pt]' for row in rows[1:])
  lines.append(r'\bottomrule')
  return '\n{\\small\\setlength{\\tabcolsep}{4pt}\n\\begin{longtable}{'+spec+'}\n'+'\n'.join(lines)+'\n\\end{longtable}\n}\n'
 if n==8:
  return (r'\Needspace{36\baselineskip}'+'\n'+
   panel([0,1,2,3,4],[.15,.07,.30,.25,.23],'Table 3a. Winding assignments and phase slips.')+
   panel([0,5,6,7],[.15,.25,.43,.17],'Table 3b. Mass predictions and comparison (MeV).'))
 if n==9 and rows[0][0]=='benchmark':
  # Preserve all three current benchmarks while keeping the table readable.
  rows=[['Quantity','A: continuous','B: parameter penalty','C: integer penalty']]+[[rows[0][j],rows[1][j],rows[2][j],rows[3][j]] for j in range(1,9)]
  return panel([0,1,2,3],[.28,.24,.24,.24],'Table 5. Arithmetic information-criterion proxies.')
 if n==7:
  # Transpose the two model rows: diagnostics stay readable at normal table size.
  rows=[['Quantity','Fixed scale ($k=0$)','One parameter ($k=1$)']]+[[rows[0][j],rows[1][j],rows[2][j]] for j in range(1,7)]
  return panel([0,1,2],[.30,.35,.35],'Table 5. Information-criterion diagnostics.')
 if n==4 and 'Supplied by' in rows[0]:weights=[.05,.17,.41,.37]
 elif n==3 and 'State' in rows[0]:
  # Some source rows omit the middle 'Item' cell. Keep their prose in State.
  rows=[rows[0]]+[([row[0],'—',row[1]] if not row[2] else row) for row in rows[1:]]
  return r'\Needspace{28\baselineskip}'+'\n'+panel([0,1,2],[.16,.24,.60])
 else:weights=[1/n]*n
 return panel(list(range(n)),weights)
body=re.sub(r'\\begin\{table\}(?:\[[^]]*\])?[\s\S]*?\\end\{table\}',table_layout,body)
body=re.sub(r'\\(subsection|subsubsection)(\*?)\{',lambda m:'\\'+('section' if m[1]=='subsection' else 'subsection')+'*{',body)
# Keep the neutrino figure in its source section. A delayed float otherwise
# interrupts the antiparticle paragraph when the added derivations repaginate it.
assert body.count(r'\section*{8. Antiparticles}') == 1
body=body.replace(r'\section*{8. Antiparticles}',r'\FloatBarrier'+'\n'+r'\section*{8. Antiparticles}')
body=body.replace(r'\subsection*{1.2 The four inputs}',r'\Needspace{10\baselineskip}'+'\n'+r'\subsection*{1.2 The four inputs}',1)
# Serif identifiers break only at meaningful separators, not arbitrary letters.
def serif_identifier(m):
 ident=re.sub(r'(?<!\\)_',r'\\_',m[1])
 ident=ident.replace('.',r'.\allowbreak ').replace('/',r'/\allowbreak ').replace(r'\_',r'\_\allowbreak ')
 return r'\textnormal{'+ident+'}'
body=re.sub(r'\\texttt\{([^{}]+)\}',serif_identifier,body)
body=body.replace(r'\texttt{\detokenize{',r'\textnormal{\detokenize{')
body=re.sub(r'(?m)^\\textbf\{Formal verification([^}]*):\}([\s\S]*?)(?=\n\s*\n|\Z)',
 lambda m:r'\begin{verification}\textit{Formal verification'+m[1]+':}'+m[2]+r'\end{verification}',body)
# Compact keywords and correspondence directly below the abstract.
body=re.sub(r'\\textbf\{Keywords:\} ([^\n]+)\n\s*\n\\textbf\{Correspondence:\} ([^\n]+)',
 lambda m:r'\par\medskip{\footnotesize\sffamily\raggedright\noindent\textbf{'+m[1]+r'}\par\noindent\textit{Correspondence: '+m[2].replace('enriquenelson@proton.me',r'\href{mailto:enriquenelson@proton.me}{enriquenelson@proton.me}')+r'}\par}\medskip',body)
head=r'''\documentclass[times, twoside, onecolumn, rmabstract]{rxiv_maker_style}
\usepackage{mathtools,booktabs,array,multirow,rotating}
\usepackage{xurl,seqsplit,adjustbox,enumitem,fancyvrb,etoolbox}
\usepackage[scaled=0.86]{zi4}
\DisableLigatures[-]{encoding=*,family=tt*}
\AtBeginEnvironment{enumerate}{\raggedright}
\AtBeginEnvironment{itemize}{\raggedright}
\definecolor{linkblue}{RGB}{32,64,96}
\hypersetup{colorlinks=true,linkcolor=linkblue,urlcolor=linkblue,citecolor=linkblue,pdftitle={Derivation of the Standard Model Mass Spectrum from Strands, alpha, G and the Heat-Kernel Charge Cost},pdfauthor={Enrique Nelson}}
\newenvironment{verification}{\par\smallskip\begingroup\small\color{black!75}\raggedright\setlength{\parindent}{0pt}}{\par\endgroup\smallskip}
\setlength{\emergencystretch}{3em}
\setcounter{secnumdepth}{0}
\DeclareUnicodeCharacter{03B1}{\ensuremath{\alpha}}
\DeclareUnicodeCharacter{03C0}{\ensuremath{\pi}}
\DeclareUnicodeCharacter{03A0}{\ensuremath{\Pi}}
\DeclareUnicodeCharacter{03C3}{\ensuremath{\sigma}}
\DeclareUnicodeCharacter{03BD}{\ensuremath{\nu}}
\DeclareUnicodeCharacter{0394}{\ensuremath{\Delta}}
\DeclareUnicodeCharacter{2212}{\ensuremath{-}}
\DeclareUnicodeCharacter{00B2}{\ensuremath{^2}}
\DeclareUnicodeCharacter{00B3}{\ensuremath{^3}}
\DeclareUnicodeCharacter{00B1}{\ensuremath{\pm}}
\DeclareUnicodeCharacter{00D7}{\ensuremath{\times}}
\renewcommand{\today}{November 2026}
\leadauthor{Nelson}
\makeatletter\titlespacing*{\subsection}{0pc}{1.2ex \@plus2pt \@minus1pt}{0.5em}\makeatother
\begin{document}
\renewcommand{\today}{November 2026}
\onecolumn
\title{Derivation of the Standard Model Mass Spectrum from Strands, $\alpha$, $G$ and the Heat-Kernel Charge Cost}
\shorttitle{Standard Model mass spectrum from strands}
\author[1,\Letter]{Enrique Nelson}
\affil[1]{Independent researcher}
\maketitle
'''
OUT.mkdir(exist_ok=True)
shutil.copy2(ROOT/'vendor/rxiv-maker-main/src/tex/style/rxiv_maker_style.cls',OUT/'rxiv_maker_style.cls')
(OUT/'Draft.tex').write_text(head+body+'\n\\end{document}\n')
shutil.copytree(WORK/'FIGURES',OUT/'FIGURES',dirs_exist_ok=True)
for i in range(3):
 r=subprocess.run(['pdflatex','-interaction=nonstopmode','-halt-on-error','Draft.tex'],cwd=OUT,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,errors="replace")
 (OUT/f'build-pass-{i+1}.txt').write_text(r.stdout)
 if r.returncode:
  print(r.stdout[-3500:]);raise SystemExit(r.returncode)
print(OUT/'Draft.pdf')
