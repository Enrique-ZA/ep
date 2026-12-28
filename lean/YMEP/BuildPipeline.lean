import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith

/-!
# YMEP.BuildPipeline — `tables_float.lua`, `fix_regex.py`, `fix_closer.py`, `build.py`

* `tables_float.lua`: `function Table(el) el.classes:insert("float"); return el end`.
* `fix_regex.py`: replaces the line matching `cs_m = re.search(r"[@{}(.*?)@{}]", block, re.S)` in `build.py`
  by `cs_m = re.search(r"\[\]\{@\{\}(.*)@\{\}\]", block, re.S)`.
* `fix_closer.py`: finds the unique line containing `cs_m = re.search` and replaces it with the line built from
  `chr(92)`-escaped pieces, `        cs_m = re.search(r"\[\]\{@\{\}(.*)@\{\}\}", block, re.S)`.
* `build.py`: `split_abstract` (cut the `**Abstract.**` line out of the markdown, strip surrounding `*`), metadata
  YAML with two-space indentation, three styles (`revtex`, `article`, `aastex`), header with ten `\\usepackage` lines.

Statements proved: `luaTable_mem`, `luaTable_length`, `luaTable_twice_count`; `fixCloser_length`,
`fixCloser_get_same`, `fixCloser_get_other`; `new_ne_old`, `closer_ne_regex`, `closer_trim_len`;
`splitAbstract_body_length`, `splitAbstract_abstract_length`; `stripStars_length`; `indent_length`;
`styles_card`, `usepackage_card`, `emdash_code`.
-/

namespace YMEP.Build

/-! ## Lua filter -/

structure TableEl where
  classes : List String

/-- `el.classes:insert("float")` (appends). -/
def luaTable (el : TableEl) : TableEl := { classes := el.classes ++ ["float"] }

theorem luaTable_mem (el : TableEl) : "float" ∈ (luaTable el).classes := by
  simp [luaTable]

theorem luaTable_length (el : TableEl) : (luaTable el).classes.length = el.classes.length + 1 := by
  simp [luaTable]

/-- applying the filter twice appends `"float"` twice. -/
theorem luaTable_twice_count (el : TableEl) :
    ((luaTable (luaTable el)).classes.count "float") = el.classes.count "float" + 2 := by
  simp [luaTable, List.count_append]

/-! ## `fix_closer.py`: replace the unique matching line -/

/-- indices of lines satisfying `p`. -/
def matchIdx (p : String → Bool) (lines : List String) : List ℕ :=
  (List.range lines.length).filter fun i => p (lines.getD i "")

/-- `if exactly one match: lines[i] = new`. -/
def fixCloser (p : String → Bool) (new : String) (lines : List String) : Option (List String) :=
  match matchIdx p lines with
  | [i] => some (lines.set i new)
  | _ => none

theorem fixCloser_length {p : String → Bool} {new : String} {lines out : List String}
    (h : fixCloser p new lines = some out) : out.length = lines.length := by
  unfold fixCloser at h
  split at h
  · injection h with h; subst h; simp
  · exact absurd h (by simp)

theorem fixCloser_get_same {p : String → Bool} {new : String} {lines out : List String} {i : ℕ}
    (hm : matchIdx p lines = [i]) (hi : i < lines.length)
    (h : fixCloser p new lines = some out) : out[i]? = some new := by
  unfold fixCloser at h
  rw [hm] at h
  injection h with h; subst h
  simp [hi]

theorem fixCloser_get_other {p : String → Bool} {new : String} {lines out : List String} {i j : ℕ}
    (hm : matchIdx p lines = [i]) (hij : j ≠ i)
    (h : fixCloser p new lines = some out) : out[j]? = lines[j]? := by
  unfold fixCloser at h
  rw [hm] at h
  injection h with h; subst h
  simp [Ne.symm hij]

/-! ## The three line strings -/

/-- text matched by the pattern in `fix_regex.py`. -/
def oldLine : String := "cs_m = re.search(r\"[@{}(.*?)@{}]\", block, re.S)"
/-- replacement line written by `fix_regex.py`. -/
def regexLine : String := "cs_m = re.search(r\"\\[\\]\\{@\\{\\}(.*)@\\{\\}\\]\", block, re.S)"
/-- replacement line written by `fix_closer.py` (with its 8-space indent). -/
def closerLine : String := "        cs_m = re.search(r\"\\[\\]\\{@\\{\\}(.*)@\\{\\}\\}\", block, re.S)"

theorem new_ne_old : regexLine ≠ oldLine := by decide

theorem closer_ne_regex : closerLine.toList.drop 8 ≠ regexLine.toList := by decide

theorem closer_trim_len : (closerLine.toList.drop 8).length = regexLine.toList.length := by decide

/-! ## `split_abstract` -/

/-- `body = text[:start] + text[end:]`, `abstract = text[start:end]` (as lists). -/
def splitAbstract {α : Type*} (t : List α) (s e : ℕ) : List α × List α :=
  (t.take s ++ t.drop e, (t.drop s).take (e - s))

theorem splitAbstract_body_length {α : Type*} (t : List α) {s e : ℕ} (h1 : s ≤ e) (h2 : e ≤ t.length) :
    (splitAbstract t s e).1.length = t.length - (e - s) := by
  simp [splitAbstract]
  omega

theorem splitAbstract_abstract_length {α : Type*} (t : List α) {s e : ℕ} (_h1 : s ≤ e) (h2 : e ≤ t.length) :
    (splitAbstract t s e).2.length = e - s := by
  simp [splitAbstract]
  omega

/-- `if a.startswith("*") and a.endswith("*"): a = a[1:-1]`. -/
def stripStars (a : List Char) : List Char :=
  if a.head? = some '*' ∧ a.getLast? = some '*' then (a.drop 1).dropLast else a

theorem stripStars_length (a : List Char) (h : a.head? = some '*' ∧ a.getLast? = some '*') :
    (stripStars a).length = a.length - 2 := by
  have : stripStars a = (a.drop 1).dropLast := by simp [stripStars, h]
  rw [this]
  simp
  omega

/-! ## Metadata YAML and constants -/

def indentLines (ls : List String) : List String := ls.map ("  " ++ ·)

theorem indent_length (ls : List String) : (indentLines ls).length = ls.length := by
  simp [indentLines]

def styles : List String := ["revtex", "article", "aastex"]
theorem styles_card : styles.length = 3 := rfl

def usepackages : List String :=
  ["graphicx", "breqn", "amsmath", "amssymb", "bm", "booktabs", "longtable", "array", "calc", "hyperref"]
theorem usepackage_card : usepackages.length = 10 := rfl

theorem emdash_code : (Char.ofNat 0x2014).toNat = 8212 := by decide

end YMEP.Build
