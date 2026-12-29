import CriticalFK.P286Comp

/-! P286, 25: the two measures on pairs of chains agree on what is below the level `s`, for pairs longer than `s`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open CriticalFK.S41 (NearBelow chainWeight disksLaw chainLaw rate chainBy weldInt Q3_chain)
open MoT.POIA (nexp nexp_le_one measurable_nexp)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P286

variable {γ : ℝ} {G : Set Curve}

/-- The test above `s`. -/
def ev (γ s : ℝ) (g : DD γ → ℝ≥0∞) (x : DD γ) : ℝ≥0∞ :=
  if ENNReal.ofReal s < ell (cu γ) γ x then g (kk (cu γ) γ s x) * nexp (ell (cu γ) γ x) else 0

theorem meas_ev' (s : ℝ) {g : DD γ → ℝ≥0∞} (hg : Measurable g) : Measurable (ev γ s g) :=
  Measurable.ite (measurableSet_lt measurable_const (meas_ell _ γ)) ((hg.comp (meas_kk _ γ s)).mul (measurable_nexp.comp (meas_ell _ γ))) measurable_const

/-- The disks up to a uniform label. -/
def Nd (γ : ℝ) (G : Set Curve) : Measure (DD γ) := ((volume.restrict (Ioi (0 : ℝ))).prod (disksLaw γ)).map fun p => Up γ G p.1 p.2

/-- The measure `c e^{-ℓ} M`. -/
def ww (γ : ℝ) (c : ℝ≥0∞) (M : Measure (DD γ)) : Measure (DD γ) := c • M.withDensity fun x => nexp (ell (cu γ) γ x)

theorem meas_e (γ : ℝ) : Measurable fun x : DD γ => nexp (ell (cu γ) γ x) := measurable_nexp.comp (meas_ell _ γ)

theorem ww_ev (c : ℝ≥0∞) (M : Measure (DD γ)) [SFinite M] (s : ℝ) {B : Set (DD γ)} (hB : MeasurableSet B) :
    ww γ c M {x | ENNReal.ofReal s < ell (cu γ) γ x ∧ kk (cu γ) γ s x ∈ B} = c * ∫⁻ x, ev γ s (B.indicator fun _ => 1) x ∂M := by
  have hm : MeasurableSet {x | ENNReal.ofReal s < ell (cu γ) γ x ∧ kk (cu γ) γ s x ∈ B} :=
    (measurableSet_lt measurable_const (meas_ell _ γ)).inter (meas_kk _ γ s hB)
  unfold ww
  rw [Measure.smul_apply, withDensity_apply _ hm, smul_eq_mul, ← lintegral_indicator hm]
  refine congrArg _ (lintegral_congr fun x => ?_)
  unfold ev
  by_cases h1 : ENNReal.ofReal s < ell (cu γ) γ x <;> by_cases h2 : kk (cu γ) γ s x ∈ B <;> simp [indicator, h1, h2]

theorem ww_lint (c : ℝ≥0∞) (M : Measure (DD γ)) {F : DD γ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F x ∂ww γ c M = c * ∫⁻ x, nexp (ell (cu γ) γ x) * F x ∂M := by
  unfold ww
  rw [lintegral_smul_measure, lintegral_withDensity_eq_lintegral_mul _ (meas_e γ) hF]; rfl

/-! ## The integrals -/

theorem lint_Nd (H : Full γ G) {F : DD γ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F x ∂Nd γ G = ∫⁻ u in Ioi 0, ∫⁻ r, F (Up γ G u r) ∂disksLaw γ := by
  have hp := H.toSetup.walk.prob
  have m := H.toSetup.walk.mU
  have m' : Measurable fun p : ℝ × RawChain (Dec hWin 1) => F (Up γ G p.1 p.2) := hF.comp m
  unfold Nd
  rw [lintegral_map hF m]
  exact lintegral_prod _ m'.aemeasurable

/-- The tests on the welded side. -/
theorem rho_eq (Q : Q3_chain) (h : NearBelow γ) {s : ℝ} (hs : 0 ≤ s) {h₁ h₂ : Chain (Bead γ) → ℝ≥0∞} (m1 : Measurable h₁) (m2 : Measurable h₂) :
    ∫⁻ x, ev γ s (fun y => h₁ y.1 * h₂ y.2) x ∂Wd γ = rho γ s h₁ h₂ := by
  have mg : Measurable fun y : DD γ => h₁ y.1 * h₂ y.2 := (m1.comp measurable_fst).mul (m2.comp measurable_snd)
  rw [lint_Wd (meas_ev' s mg)]
  unfold weldInt rho
  rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr fun T => ?_
  by_cases hT : 0 < T
  · rw [indicator_of_mem (mem_Ioi.2 hT)]
    by_cases h1 : s < T
    · rw [indicator_of_mem (mem_Ioi.2 h1)]
      have mk : ∀ (s' : Side) {h₀ : Chain (Bead γ) → ℝ≥0∞}, Measurable h₀ →
          Measurable fun r => h₀ (Chain.keep (fl (cu γ) γ s') (ENNReal.ofReal s) (plainBeads γ r)) := fun s' h₀ m =>
        (m.comp (meas_keep (meas_fl _ γ s') _)).comp (measurable_plainBeads γ)
      have e : ∀ᵐ r ∂chainBy γ (chainWeight γ) .right T, ∫⁻ r', ev γ s (fun y => h₁ y.1 * h₂ y.2) (plainBeads γ r, plainBeads γ r') ∂chainBy γ (chainWeight γ) .left T =
          h₁ (Chain.keep (fl (cu γ) γ .right) (ENNReal.ofReal s) (plainBeads γ r)) * (ex T * MM γ .left h₂ s T) := by
        filter_upwards [weld_len Q h T hT] with r hr
        have e1 : ex T * MM γ .left h₂ s T = ∫⁻ r', ex T * h₂ (Chain.keep (fl (cu γ) γ .left) (ENNReal.ofReal s) (plainBeads γ r'))
            ∂chainBy γ (chainWeight γ) .left T := by
          unfold MM; rw [ite_eq_left hT, lintegral_const_mul _ (mk .left m2)]
        rw [e1, ← lintegral_const_mul _ ((mk .left m2).const_mul _)]
        refine lintegral_congr_ae (hr.mono fun r' hr' => ?_)
        beta_reduce
        unfold ev
        rw [hr'.1, ite_eq_left ((ENNReal.ofReal_lt_ofReal_iff hT).2 h1)]
        exact (mul_assoc _ _ _).trans (congrArg _ (mul_comm _ _))
      refine (lintegral_congr_ae e).trans ?_
      rw [lintegral_mul_const _ (mk .right m1)]
      have e2 : ∫⁻ r, h₁ (Chain.keep (fl (cu γ) γ .right) (ENNReal.ofReal s) (plainBeads γ r)) ∂chainBy γ (chainWeight γ) .right T = MM γ .right h₁ s T := by
        unfold MM; rw [ite_eq_left hT]
      rw [e2]; ring
    · rw [indicator_of_notMem (s := Ioi s) h1]
      refine (lintegral_congr_ae ((weld_len Q h T hT).mono fun r hr => ?_)).trans lintegral_zero
      refine (lintegral_congr_ae (hr.mono fun r' hr' => ?_)).trans lintegral_zero
      beta_reduce
      unfold ev
      rw [hr'.1, ite_eq_right fun h' => h1 ((ENNReal.ofReal_lt_ofReal_iff hT).1 h')]
  · rw [indicator_of_notMem (s := Ioi 0) hT, indicator_of_notMem (s := Ioi s) fun h' => hT (hs.trans_lt h')]

theorem bey_eq (H : Full γ G) (s : ℝ) {h₁ h₂ : Chain (Bead γ) → ℝ≥0∞} (m1 : Measurable h₁) (m2 : Measurable h₂) :
    ∫⁻ x, ev γ s (fun y => h₁ y.1 * h₂ y.2) x ∂Nd γ G = bey γ G s h₁ h₂ := by
  have mg : Measurable fun y : DD γ => h₁ y.1 * h₂ y.2 := (m1.comp measurable_fst).mul (m2.comp measurable_snd)
  rw [lint_Nd H (meas_ev' s mg)]; rfl

end CriticalFK.P286
