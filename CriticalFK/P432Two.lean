import CriticalFK.P432Ident
import CriticalFK.P432Fin
import CriticalFK.P432Rhs

/-! P432, part 30: both sides of `marks_eq` by (C1). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib MoT
open IGBlueprint.Lib.N5_3Fin (Good)
open CriticalFK.S41 (len bank chainLen pointAt moveStart moveEnd turnField trunkLaw viewLaw chainBy weldInt D1 D2 D3 sideLens GoodShape)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P432

variable {G : Set HField} {F : ℝ × Cn × Cn → ℝ≥0∞} {S : HField × Curve → Cn × Cn}

theorem Full.sides (hS : ∀ h c, Good c → S (h, c) = S41.Cut.sides 2 (h, c)) {h : HField} {c : Curve} (H : Full G h c) :
    ∃ d, S41.IsCut 2 (S41.Cut.raw (h, c)) d ∧ S (h, c) = (plainBeads 2 (d .left).out, plainBeads 2 (d .right).out) := by
  obtain ⟨d, hd⟩ := H.list
  refine ⟨d, hd, ?_⟩
  rw [hS _ _ H.good]
  exact Prod.ext (P291.side_eq (p := (h, c)) H.good hd .left) (P291.side_eq (p := (h, c)) H.good hd .right)

/-- A function which vanishes outside an interval. -/
theorem all_int {R : ℝ} {f : ℝ → ℝ≥0∞} (h : ∀ b, ¬(0 < b ∧ b < R) → f b = 0) : ∫⁻ b in Ioo 0 R, f b = ∫⁻ b, f b := by
  rw [← lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr fun b => ?_
  by_cases k : 0 < b ∧ b < R
  · exact indicator_of_mem (show b ∈ Ioo 0 R from k) _
  · rw [indicator_of_notMem (show b ∉ Ioo 0 R from k), h b k]

/-- A function of the sides, by (C1). -/
theorem by_law {c₁ : ℝ≥0∞} (hc : ∀ F : Cn × Cn → ℝ≥0∞, Measurable F → ∫⁻ p, F (S41.Cut.sides 2 p) ∂D2.prod (trunkLaw 2) =
      c₁ * weldInt (chainBy 2 1 .right) (chainBy 2 1 .left) fun r r' => F (plainBeads 2 r, plainBeads 2 r'))
    (hS : ∀ h c, Good c → S (h, c) = S41.Cut.sides 2 (h, c)) (mS : Measurable S) {f : Cn × Cn → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ h, ∫⁻ c, f (S (h, c)) ∂trunkLaw 2 ∂D2 = c₁ * weldInt (chainBy 2 1 .right) (chainBy 2 1 .left) fun r r' => f (plainBeads 2 r, plainBeads 2 r') := by
  have m : Measurable fun p : HField × Curve => f (S p) := hf.comp mS
  rw [← hc f hf, ← lintegral_prod _ m.aemeasurable]
  exact lintegral_congr_ae ((Measure.quasiMeasurePreserving_snd.ae trunk_good).mono fun p hp => congrArg f (hS p.1 p.2 hp))

section Sides
variable (h1 : S41.Q6_law) (hG : Ok3 G) (h2 : ∀ᵐ h ∂D2, h ∈ G) (hS : ∀ h c, Good c → S (h, c) = S41.Cut.sides 2 (h, c)) (mS : Measurable S)
  (M : ℝ) (hF : Measurable F) {c₁ : ℝ≥0∞} (hc : ∀ F : Cn × Cn → ℝ≥0∞, Measurable F → ∫⁻ p, F (S41.Cut.sides 2 p) ∂D2.prod (trunkLaw 2) =
      c₁ * weldInt (chainBy 2 1 .right) (chainBy 2 1 .left) fun r r' => F (plainBeads 2 r, plainBeads 2 r'))
include h1 hG h2 hS mS hF hc

theorem side_x : ∫⁻ p, ∫⁻ c, Lx hG M F S p.2 (S (p.1, c)) ∂trunkLaw 2 ∂Nk = c₁ * ∫⁻ h, PhG G F S h * Ax hG M (rl .right h) ∂D3 := by
  have mP := measurable_PhG hG hF mS
  rw [← x_side hG M mP fun a ha h => PhG_dil hG ha h, ← by_law hc hS mS (measurable_UX hG M mP)]
  have mL := measurable_Lx hG M hF mS
  have m1 : Measurable fun q : (HField × ℝ) × Curve => Lx hG M F S q.1.2 (S (q.1.1, q.2)) :=
    Measurable.comp (g := fun q : ℝ × Cn × Cn => Lx hG M F S q.1 q.2) (f := fun q : (HField × ℝ) × Curve => (q.1.2, S (q.1.1, q.2))) mL
      (measurable_fst.snd.prodMk (mS.comp (measurable_fst.fst.prodMk measurable_snd)))
  refine (P430.N_int (g := fun p => ∫⁻ c, Lx hG M F S p.2 (S (p.1, c)) ∂trunkLaw 2) m1.lintegral_prod_right').trans ?_
  refine lintegral_congr_ae ((full_ae h1 hG h2).mono fun h hh => ?_)
  have m2 : Measurable fun q : ℝ × Curve => Lx hG M F S q.1 (S (h, q.2)) :=
    Measurable.comp (g := fun q : ℝ × Cn × Cn => Lx hG M F S q.1 q.2) (f := fun q : ℝ × Curve => (q.1, S (h, q.2))) mL
      (measurable_fst.prodMk (mS.comp (measurable_const.prodMk measurable_snd)))
  refine (lintegral_lintegral_swap (f := fun b c => Lx hG M F S b (S (h, c))) m2.aemeasurable).trans ?_
  refine lintegral_congr_ae (hh.mono fun c H => ?_)
  dsimp only
  rw [← Eb_int hG M hF mS]
  refine all_int fun b hb => ?_
  obtain ⟨d, hd, e⟩ := H.sides hS
  refine (lintegral_congr fun Z => ?_).trans lintegral_zero
  rw [e]
  refine Eb_zero hG M (H.gd hG hd .left) fun k => hb ?_
  rw [H.tot hG hd .left] at k
  exact k

theorem side_c : ∫⁻ p, ∫⁻ c, Uc hG M F (S (moveEnd 2 .left p.2 p.1, c), rl .right p.1) ∂trunkLaw 2 ∂Nk =
    c₁ * (ka .right * ∫⁻ h, ∫⁻ r, ∫⁻ r', Fv hG (fun q => F q * Ac hG M q.1) h (plainBeads 2 r) (plainBeads 2 r') ∂D1 ∂D1 ∂D3) := by
  have mU := measurable_Uc hG M hF
  have mI : Measurable fun q : Cn × Cn => ∫⁻ u : ℝ, Uc hG M F (q, u) := mU.lintegral_prod_right'
  rw [← c_side hG M hF, ← by_law hc hS mS mI]
  have m1 : Measurable fun q : (HField × ℝ) × Curve => Uc hG M F (S (q.1.1, q.2), q.1.2) :=
    mU.comp ((mS.comp (measurable_fst.fst.prodMk measurable_snd)).prodMk measurable_fst.snd)
  let Fd : HField × ℝ → ℝ≥0∞ := fun q => ∫⁻ c, Uc hG M F (S (q.1, c), q.2) ∂trunkLaw 2
  have mFd : Measurable Fd := m1.lintegral_prod_right'
  let Fb : Bead 2 × ℝ → ℝ≥0∞ := fun q => Fd (P437.nform .left q.1, q.2)
  have mFb : Measurable Fb := mFd.comp ((P437.measurable_nform.comp measurable_fst).prodMk measurable_snd)
  have eb : ∀ h ∈ G, ∀ u, Fb (Bead.of 2 h, u) = Fd (h, u) := fun h hh u => by
    refine of_bead (f := fun h => Fd (h, u)) (fun a ha h => ?_) ((bank_ruled (hG.inv.nice h hh) .left (hG.fin h hh .left)).of_nform)
    exact trunk_int hS mS (f := fun q => Uc hG M F (q, u)) (mU.comp (measurable_id.prodMk measurable_const)) ha h
  have e1 : ∫⁻ p, ∫⁻ c, Uc hG M F (S (moveEnd 2 .left p.2 p.1, c), rl .right p.1) ∂trunkLaw 2 ∂Nk =
      ∫⁻ p, Fb (Bead.of 2 (moveEnd 2 .left p.2 p.1), (sideLens 2 p.1).2) ∂Nk :=
    lintegral_congr_ae ((end_ae hG.inv.meas h2 hG.inv.dil).mono fun p hp => (eb _ hp _).symm)
  refine e1.trans ((P430.Q7_marks_of.2.2 Fb mFb).1.trans ?_)
  refine lintegral_congr_ae ?_
  filter_upwards [full_ae h1 hG h2, h2] with h hh hg
  simp only [eb h hg]
  have m2 : Measurable fun q : ℝ × Curve => Uc hG M F (S (h, q.2), q.1) := mU.comp ((mS.comp (measurable_const.prodMk measurable_snd)).prodMk measurable_fst)
  refine (lintegral_lintegral_swap (f := fun b c => Uc hG M F (S (h, c), b)) m2.aemeasurable).trans ?_
  refine lintegral_congr_ae (hh.mono fun c H => ?_)
  dsimp only
  refine all_int fun b hb => ?_
  obtain ⟨d, hd, e⟩ := H.sides hS
  rw [e]
  refine Uc_zero hG M (H.gd hG hd .left) (H.gd hG hd .right) fun k => hb ?_
  rw [H.tot hG hd .right] at k
  exact k

end Sides

/-- **The identity**, with its two factors. -/
theorem ident (h1 : S41.Q6_law) (hG : Ok3 G) (h2 : ∀ᵐ h ∂D2, h ∈ G) (hS : ∀ h c, Good c → S (h, c) = S41.Cut.sides 2 (h, c)) (mS : Measurable S)
    (M : ℝ) (hF : Measurable F) : ∫⁻ h, PhG G F S h * Ax hG M (rl .right h) ∂D3 =
      ka .right * ∫⁻ h, ∫⁻ r, ∫⁻ r', Fv hG (fun q => F q * Ac hG M q.1) h (plainBeads 2 r) (plainBeads 2 r') ∂D1 ∂D1 ∂D3 := by
  have h0 := h1
  obtain ⟨-, c₁, c0, c1, hc⟩ := h1
  have h := marks_eq h0 hG h2 hS mS M hF
  rw [side_x h0 hG h2 hS mS M hF hc, side_c h0 hG h2 hS mS M hF hc] at h
  exact (ENNReal.mul_right_inj c0.ne' c1.ne).1 h

end CriticalFK.P432
