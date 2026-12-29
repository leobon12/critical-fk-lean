import MoT.S24BRBA
import MoT.S24N15AF
import CriticalFK.S04DefsLimits

/-! P433, part N: moments of a functional of a Brownian motion with drift and of a stationary field, from the same functional of the bead:
the path is seen from its maximum. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.For MoT.Sk24t
open MoT.S24N15A (GoodMax unlin argF)
open MoT.S04L4 (dil)
open scoped ENNReal NNReal
namespace CriticalFK.P433

theorem dil_pres (T : ℝ) : MeasurePreserving (dil hWin T) (gaussField hWin latH) (gaussField hWin latH) :=
  S04L4.mp_dil (v := 2) .strip T

/-- Exponential moments of the maximum. -/
theorem exp_mom {a t : ℝ} (ha : 0 < a) (ht : t ≤ a / 2) : ∫⁻ M, ENNReal.ofReal (Real.exp (t * M)) ∂expLaw a ≤ 2 := by
  have hm : Measurable fun m : ℝ => ENNReal.ofReal (a * Real.exp (-(a * m))) := by fun_prop
  unfold expLaw
  rw [lintegral_withDensity_eq_lintegral_mul _ hm (by fun_prop)]
  have h1 : ∀ m ∈ Ioi (0 : ℝ), (ENNReal.ofReal (a * Real.exp (-(a * m))) * ENNReal.ofReal (Real.exp (t * m)) : ℝ≥0∞) ≤
      ENNReal.ofReal (a * Real.exp (-(a / 2) * m)) := fun m hm => by
    have hm : 0 < m := hm
    rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) ha.le)
    nlinarith
  refine (setLIntegral_mono (by fun_prop) h1).trans ?_
  have hi : IntegrableOn (fun m => a * Real.exp (-(a / 2) * m)) (Ioi 0) := (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul a
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun m => by positivity), integral_const_mul,
    integral_exp_mul_Ioi (by linarith) 0]
  have e : a * (-Real.exp (-(a / 2) * 0) / -(a / 2)) = 2 := by
    simp only [mul_zero, Real.exp_zero]
    field_simp
  rw [e]; simp

/-- **The path seen from its maximum.** -/
theorem half_gen {a : ℝ} (ha : 0 < a) : IsProbabilityMeasure (expLaw a) ∧ ∃ p : ℝ × TwoSided → MoT.HalfPath, Measurable p ∧
    ((expLaw a).prod twoSided).map (fun r => unlin a (p r)) = MoT.wiener ∧ (∀ᵐ r ∂(expLaw a).prod twoSided, GoodMax a (p r) r.1 r.2) :=
  S24N15A.exists_path ha (S24BRB.n14b ha).1

/-- The computation, for a measure preserving family. -/
theorem half_abs {A B Y W : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace Y] [MeasurableSpace W] {μ : Measure A} {β : Measure B}
    {ν : Measure Y} {ρ : Measure W} [IsProbabilityMeasure μ] [IsProbabilityMeasure β] [IsProbabilityMeasure ν] [SFinite ρ]
    {θ : ℝ → Y → Y} (hθ : ∀ t, MeasurePreserving (θ t) ν ν) (mθ : Measurable (Function.uncurry θ)) {T : A × B → ℝ} (mT : Measurable T)
    {Φ : A × B → W} (mΦ : MeasurePreserving Φ (μ.prod β) ρ) {q : ℝ} (hq : 0 < q) {e : A → ℝ≥0∞} (me : Measurable e)
    {F : W × Y → ℝ≥0∞} (mF : Measurable F) {S : B × Y → ℝ≥0∞} (mS : Measurable S)
    (h : ∀ᵐ r ∂(μ.prod β).prod ν, F (Φ r.1, r.2) ≤ e r.1.1 * S (r.1.2, θ (T r.1) r.2)) :
    ∫⁻ r, F r ^ q ∂ρ.prod ν ≤ (∫⁻ M, e M ^ q ∂μ) * ∫⁻ ω, S ω ^ q ∂β.prod ν := by
  have mpr : MeasurePreserving (fun r : (A × B) × Y => (Φ r.1, r.2)) ((μ.prod β).prod ν) (ρ.prod ν) := mΦ.prod (MeasurePreserving.id _)
  have m2 : Measurable fun r : (A × B) × Y => S (r.1.2, θ (T r.1) r.2) :=
    mS.comp ((measurable_snd.comp measurable_fst).prodMk (mθ.comp ((mT.comp measurable_fst).prodMk measurable_snd)))
  rw [← mpr.map_eq, lintegral_map (mF.pow_const _) mpr.measurable]
  calc ∫⁻ r, F (Φ r.1, r.2) ^ q ∂(μ.prod β).prod ν
      ≤ ∫⁻ r, e r.1.1 ^ q * S (r.1.2, θ (T r.1) r.2) ^ q ∂(μ.prod β).prod ν := by
        refine lintegral_mono_ae (h.mono fun r hr => (ENNReal.rpow_le_rpow hr hq.le).trans (le_of_eq ?_))
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le]
    _ = ∫⁻ r, e r.1 ^ q * ∫⁻ Y, S (r.2, Y) ^ q ∂ν ∂μ.prod β := by
        have m5 : Measurable fun r : (A × B) × Y => e r.1.1 ^ q * S (r.1.2, θ (T r.1) r.2) ^ q :=
          ((me.comp measurable_fst.fst).pow_const q).mul (m2.pow_const q)
        rw [lintegral_prod _ m5.aemeasurable]
        refine lintegral_congr fun r => ?_
        have m3 : Measurable fun Y => S (r.2, Y) ^ q := (mS.comp measurable_prodMk_left).pow_const _
        have m6 : Measurable fun y => S (r.2, θ (T r) y) ^ q := m3.comp (hθ (T r)).measurable
        show ∫⁻ y, e r.1 ^ q * S (r.2, θ (T r) y) ^ q ∂ν = _
        rw [lintegral_const_mul _ m6]
        exact congrArg _ ((hθ (T r)).lintegral_comp m3)
    _ = (∫⁻ M, e M ^ q ∂μ) * ∫⁻ b, ∫⁻ Y, S (b, Y) ^ q ∂ν ∂β := by
        have m4 : Measurable fun b => ∫⁻ Y, S (b, Y) ^ q ∂ν := (mS.pow_const _).lintegral_prod_right'
        exact lintegral_prod_mul (f := fun M => e M ^ q) (me.pow_const q).aemeasurable m4.aemeasurable
    _ = _ := by rw [lintegral_prod _ (mS.pow_const _).aemeasurable]

theorem half_mom {a lam q σ : ℝ} (ha : 0 < a) (hq : 0 < q) (hlam : q * lam ≤ a / 2) {p : ℝ × TwoSided → MoT.HalfPath} (mp : Measurable p)
    (hpl : ((expLaw a).prod twoSided).map (fun r => unlin a (p r)) = MoT.wiener) (hp1 : IsProbabilityMeasure (expLaw a))
    {F : MoT.HalfPath × HField → ℝ≥0∞} (mF : Measurable F) {S : TwoSided × HField → ℝ≥0∞} (mS : Measurable S)
    (h : ∀ᵐ r ∂((expLaw a).prod twoSided).prod (gaussField hWin latH), F (unlin a (p r.1), r.2) ≤
      ENNReal.ofReal (Real.exp (lam * r.1.1)) * S (r.1.2, dil hWin (σ * argF (p r.1)) r.2)) :
    ∫⁻ r, F r ^ q ∂MoT.wiener.prod (gaussField hWin latH) ≤ 2 * ∫⁻ ω, S ω ^ q ∂twoSided.prod (gaussField hWin latH) := by
  have mu : Measurable (unlin a) := S24N15A.measurable_unlin a
  have m1 : Measurable fun r : ℝ × TwoSided => unlin a (p r) := mu.comp mp
  have mT : Measurable fun r : ℝ × TwoSided => σ * argF (p r) := (S24N15A.measurable_argF.comp mp).const_mul σ
  refine (half_abs dil_pres S24N15A.dil_unc mT ⟨m1, hpl⟩ hq (e := fun M => ENNReal.ofReal (Real.exp (lam * M))) (by fun_prop) mF mS h).trans ?_
  gcongr
  refine (le_of_eq (lintegral_congr fun M => ?_)).trans (exp_mom ha hlam)
  rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
  congr 2; ring

end CriticalFK.P433
