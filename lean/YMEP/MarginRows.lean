import YMEP.Margins

/-!
# YMEP.MarginRows — identification margins for the 13 particles (instances of `Margins.ok_sound`)

For each particle: the second-smallest rival distance `d₂` of the `particles.c` margin scan lies in an explicit interval, and `d₂/σ_eff` lies in an explicit
interval.  The lines realising the smallest and second-smallest distances and the window radii (`Rf = 16`, `Rb = 12`) are untrusted hints; the check is
`decide +kernel` on rational ball arithmetic, and the remainder of the infinite family is bounded by the linear envelope (`Margins.fam_far`, `br_far`).

Finding: `d₂` is the *second*-nearest rival; the nearest rival is closer (e.g. tau: breather line `n = 1741` at `0.3755 MeV`, so the nearest-rival margin
is `4.07σ`, not `11.1σ`).  §6.2/§6.3 of the draft call `d₂/σ_eff` the "nearest competing knot line"; its tau value `10.9σ` is not reproduced (`11.12σ`).
-/

namespace YMEP.Margin

open YMEP.BA YMEP.BR YMEP.StrandEq YMEP.Ident

def spec_electron : Spec :=
  ⟨.fermion, 51099895 / 10 ^ 8, 1, 1, false, 338792, .fam 3, .fam 5, 1, 16, 1, 12⟩

theorem margin_electron :
    SecondSmallest spec_electron ((16468 / 10 ^ 4 : ℚ) : ℝ) ((16470 / 10 ^ 4 : ℚ) : ℝ) (YMEP.Strand.sigmaEffE ((15 / 10 ^ 11 : ℚ) : ℝ) ((relQ : ℝ) * m0S) 1 (YMEP.AlphaParams.sigmaTh YMEP.AlphaParams.alpha m0S)) ((284507591535940 / 10 ^ 9 : ℚ) : ℝ) ((285647902524061 / 10 ^ 9 : ℚ) : ℝ) :=
  ok_sound spec_electron (by decide +kernel) _ _ _ _ _ (sigElecB (15 / 10 ^ 11 : ℚ)) (mem_sigElec (15 / 10 ^ 11 : ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def spec_muon : Spec :=
  ⟨.fermion, 1056583745 / 10 ^ 7, 1, 207, false, 338792, .br 103, .fam 209, 207, 16, 103, 12⟩

theorem margin_muon :
    SecondSmallest spec_muon ((10143 / 10 ^ 4 : ℚ) : ℝ) ((10145 / 10 ^ 4 : ℚ) : ℝ) (YMEP.Strand.sigmaEff ((24 / 10 ^ 7 : ℚ) : ℝ) ((relQ : ℝ) * m0S) ((207 : ℚ) : ℝ)) ((852661429660 / 10 ^ 9 : ℚ) : ℝ) ((856078910340 / 10 ^ 9 : ℚ) : ℝ) :=
  ok_sound spec_muon (by decide +kernel) _ _ _ _ _ (sigStdB (24 / 10 ^ 7 : ℚ) 207) (mem_sigStd (24 / 10 ^ 7 : ℚ) 207) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def spec_tau : Spec :=
  ⟨.fermion, 177693 / 100, 1, 3481, false, 338792, .br 1741, .fam 3479, 3481, 16, 1741, 12⟩

theorem margin_tau :
    SecondSmallest spec_tau ((10254 / 10 ^ 4 : ℚ) : ℝ) ((10256 / 10 ^ 4 : ℚ) : ℝ) (YMEP.Strand.sigmaEff ((9 / 100 : ℚ) : ℝ) ((relQ : ℝ) * m0S) ((3481 : ℚ) : ℝ)) ((11101289526 / 10 ^ 9 : ℚ) : ℝ) ((11145783674 / 10 ^ 9 : ℚ) : ℝ) :=
  ok_sound spec_tau (by decide +kernel) _ _ _ _ _ (sigStdB (9 / 100 : ℚ) 3481) (mem_sigStd (9 / 100 : ℚ) 3481) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def spec_up : Spec :=
  ⟨.fermion, 216 / 100, 1, 5, false, 338792, .fam 3, .br 3, 5, 16, 3, 12⟩

theorem margin_up :
    SecondSmallest spec_up ((9025 / 10 ^ 4 : ℚ) : ℝ) ((9027 / 10 ^ 4 : ℚ) : ℝ) (YMEP.Strand.sigmaEff ((7 / 100 : ℚ) : ℝ) ((relQ : ℝ) * m0S) ((5 : ℚ) : ℝ)) ((12867920883 / 10 ^ 9 : ℚ) : ℝ) ((12919495717 / 10 ^ 9 : ℚ) : ℝ) :=
  ok_sound spec_up (by decide +kernel) _ _ _ _ _ (sigStdB (7 / 100 : ℚ) 5) (mem_sigStd (7 / 100 : ℚ) 5) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def spec_down : Spec :=
  ⟨.fermion, 470 / 100, 1, 9, false, 338792, .br 5, .fam 7, 9, 16, 5, 12⟩

theorem margin_down :
    SecondSmallest spec_down ((10421 / 10 ^ 4 : ℚ) : ℝ) ((10423 / 10 ^ 4 : ℚ) : ℝ) (YMEP.Strand.sigmaEff ((7 / 100 : ℚ) : ℝ) ((relQ : ℝ) * m0S) ((9 : ℚ) : ℝ)) ((14858548449 / 10 ^ 9 : ℚ) : ℝ) ((14918101751 / 10 ^ 9 : ℚ) : ℝ) :=
  ok_sound spec_down (by decide +kernel) _ _ _ _ _ (sigStdB (7 / 100 : ℚ) 9) (mem_sigStd (7 / 100 : ℚ) 9) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def spec_strange : Spec :=
  ⟨.fermion, 935 / 10, 1, 183, false, 338792, .br 91, .fam 185, 183, 16, 91, 12⟩

theorem margin_strange :
    SecondSmallest spec_strange ((9982 / 10 ^ 4 : ℚ) : ℝ) ((9984 / 10 ^ 4 : ℚ) : ℝ) (YMEP.Strand.sigmaEff ((8 / 10 : ℚ) : ℝ) ((relQ : ℝ) * m0S) ((183 : ℚ) : ℝ)) ((1245354599 / 10 ^ 9 : ℚ) : ℝ) ((1250346001 / 10 ^ 9 : ℚ) : ℝ) :=
  ok_sound spec_strange (by decide +kernel) _ _ _ _ _ (sigStdB (8 / 10 : ℚ) 183) (mem_sigStd (8 / 10 : ℚ) 183) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def spec_charm : Spec :=
  ⟨.fermion, 1273, 1, 1247, true, 338792, .fam 2493, .fam 2495, 2493, 16, 1245, 12⟩

theorem margin_charm :
    SecondSmallest spec_charm ((6843 / 10 ^ 4 : ℚ) : ℝ) ((6845 / 10 ^ 4 : ℚ) : ℝ) (YMEP.Strand.sigmaEff ((46 / 10 : ℚ) : ℝ) ((relQ : ℝ) * m0S) ((2494 : ℚ) : ℝ)) ((148466412 / 10 ^ 9 : ℚ) : ℝ) ((149061468 / 10 ^ 9 : ℚ) : ℝ) :=
  ok_sound spec_charm (by decide +kernel) _ _ _ _ _ (sigStdB (46 / 10 : ℚ) 2494) (mem_sigStd (46 / 10 : ℚ) 2494) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def spec_glueball : Spec :=
  ⟨.boson, 2370, 2, 4644, false, 338792, .br 2322, .fam 4642, 4644, 16, 2322, 12⟩

theorem margin_glueball :
    SecondSmallest spec_glueball ((5574 / 10 ^ 4 : ℚ) : ℝ) ((5576 / 10 ^ 4 : ℚ) : ℝ) (YMEP.Strand.sigmaEff ((30 : ℚ) : ℝ) ((relQ : ℝ) * m0S) ((4644 : ℚ) : ℝ)) ((18543239 / 10 ^ 9 : ℚ) : ℝ) ((18617561 / 10 ^ 9 : ℚ) : ℝ) :=
  ok_sound spec_glueball (by decide +kernel) _ _ _ _ _ (sigStdB (30 : ℚ) 4644) (mem_sigStd (30 : ℚ) 4644) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def spec_bottom : Spec :=
  ⟨.fermion, 4183, 1, 8195, false, 338792, .br 4097, .fam 8193, 8195, 16, 4097, 12⟩

theorem margin_bottom :
    SecondSmallest spec_bottom ((8800 / 10 ^ 4 : ℚ) : ℝ) ((8802 / 10 ^ 4 : ℚ) : ℝ) (YMEP.Strand.sigmaEff ((7 : ℚ) : ℝ) ((relQ : ℝ) * m0S) ((8195 : ℚ) : ℝ)) ((125471514 / 10 ^ 9 : ℚ) : ℝ) ((125974406 / 10 ^ 9 : ℚ) : ℝ) :=
  ok_sound spec_bottom (by decide +kernel) _ _ _ _ _ (sigStdB (7 : ℚ) 8195) (mem_sigStd (7 : ℚ) 8195) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def spec_top : Spec :=
  ⟨.fermion, 172570, 1, 338091, false, 338792, .br 169045, .fam 338089, 338091, 16, 169045, 12⟩

theorem margin_top :
    SecondSmallest spec_top ((5339 / 10 ^ 4 : ℚ) : ℝ) ((5341 / 10 ^ 4 : ℚ) : ℝ) (YMEP.Strand.sigmaEff ((290 : ℚ) : ℝ) ((relQ : ℝ) * m0S) ((338091 : ℚ) : ℝ)) ((1837458 / 10 ^ 9 : ℚ) : ℝ) ((1844823 / 10 ^ 9 : ℚ) : ℝ) :=
  ok_sound spec_top (by decide +kernel) _ _ _ _ _ (sigStdB (290 : ℚ) 338091) (mem_sigStd (290 : ℚ) 338091) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def spec_W : Spec :=
  ⟨.boson, 803692 / 10, 1, 157455, false, 338792, .br 78727, .fam 157457, 157455, 16, 78727, 12⟩

theorem margin_W :
    SecondSmallest spec_W ((6746 / 10 ^ 4 : ℚ) : ℝ) ((6748 / 10 ^ 4 : ℚ) : ℝ) (YMEP.Strand.sigmaEff ((133 / 10 : ℚ) : ℝ) ((relQ : ℝ) * m0S) ((157455 : ℚ) : ℝ)) ((50509644 / 10 ^ 9 : ℚ) : ℝ) ((50712088 / 10 ^ 9 : ℚ) : ℝ) :=
  ok_sound spec_W (by decide +kernel) _ _ _ _ _ (sigStdB (133 / 10 : ℚ) 157455) (mem_sigStd (133 / 10 : ℚ) 157455) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def spec_Z : Spec :=
  ⟨.boson, 91188, 1, 178651, false, 338792, .br 89325, .fam 178649, 178651, 16, 89325, 12⟩

theorem margin_Z :
    SecondSmallest spec_Z ((10183 / 10 ^ 4 : ℚ) : ℝ) ((10185 / 10 ^ 4 : ℚ) : ℝ) (YMEP.Strand.sigmaEff ((2 : ℚ) : ℝ) ((relQ : ℝ) * m0S) ((178651 : ℚ) : ℝ)) ((452245144 / 10 ^ 9 : ℚ) : ℝ) ((454057751 / 10 ^ 9 : ℚ) : ℝ) :=
  ok_sound spec_Z (by decide +kernel) _ _ _ _ _ (sigStdB (2 : ℚ) 178651) (mem_sigStd (2 : ℚ) 178651) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def spec_Higgs : Spec :=
  ⟨.boson, 125110, 1, 245109, false, 338792, .fam 245107, .br 122555, 245109, 16, 122555, 12⟩

theorem margin_Higgs :
    SecondSmallest spec_Higgs ((6661 / 10 ^ 4 : ℚ) : ℝ) ((6663 / 10 ^ 4 : ℚ) : ℝ) (YMEP.Strand.sigmaEff ((110 : ℚ) : ℝ) ((relQ : ℝ) * m0S) ((245109 : ℚ) : ℝ)) ((6043100 / 10 ^ 9 : ℚ) : ℝ) ((6067321 / 10 ^ 9 : ℚ) : ℝ) :=
  ok_sound spec_Higgs (by decide +kernel) _ _ _ _ _ (sigStdB (110 : ℚ) 245109) (mem_sigStd (110 : ℚ) 245109) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end YMEP.Margin
