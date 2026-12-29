import MoT.POIA

/-! Second moment and Chebyshev bound for the integral of a nonnegative
function against a Poisson random measure (from Mecke's formula). -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MoT.Lev
open scoped ENNReal NNReal
namespace CriticalFK.P102

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
  {N : Ω → Measure S} {M : Measure S} {P : Measure Ω}

theorem secondMoment [SigmaFinite M] (h : IsPoisson N M P) (hN : AEMeasurable N P)
    {f : S → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, (∫⁻ x, f x ∂N ω) ^ 2 ∂P = (∫⁻ x, f x ∂M) ^ 2 + ∫⁻ x, f x ^ 2 ∂M := by
  have hP := MoT.POIA.isProbabilityMeasure h
  have hF : Measurable (Function.uncurry fun (x : S) (n : Measure S) =>
      f x * ∫⁻ y, f y ∂n) :=
    (hf.comp measurable_fst).mul ((Measure.measurable_lintegral hf).comp measurable_snd)
  have h1 := MoT.POIA.mecke_add h hN hF
  have h2 : ∀ x, ∫⁻ ω, f x * ∫⁻ y, f y ∂(N ω + Measure.dirac x) ∂P =
      f x * (∫⁻ y, f y ∂M) + f x ^ 2 := by
    intro x
    simp_rw [lintegral_add_measure, lintegral_dirac' x hf, mul_add]
    rw [lintegral_add_right _ measurable_const, lintegral_const_mul'' _
      (MoT.POIA.aemeasurable_lintegral h hf), MoT.POIA.lintegral_lintegral h hf]
    simp [sq]
  simp_rw [h2] at h1
  rw [lintegral_add_right _ (hf.pow_const 2), lintegral_mul_const _ hf, ← sq] at h1
  rw [← h1]
  refine lintegral_congr fun ω => ?_
  rw [lintegral_mul_const _ hf, sq]

/-- Chebyshev for `N(f)` around its mean `m = M(f)`. -/
theorem tail [SigmaFinite M] (h : IsPoisson N M P) (hN : AEMeasurable N P)
    {f : S → ℝ≥0∞} (hf : Measurable f) {m v δ : ℝ} (hm : 0 ≤ m) (hv : 0 ≤ v) (hδ : 0 < δ)
    (h1 : ∫⁻ x, f x ∂M = ENNReal.ofReal m) (h2 : ∫⁻ x, f x ^ 2 ∂M ≤ ENNReal.ofReal v) :
    P {ω | δ ≤ |(∫⁻ x, f x ∂N ω).toReal - m|} ≤ ENNReal.ofReal (v / δ ^ 2) := by
  have hP := MoT.POIA.isProbabilityMeasure h
  set Y : Ω → ℝ≥0∞ := fun ω => ∫⁻ x, f x ∂N ω with hY
  have hYm : AEMeasurable Y P := MoT.POIA.aemeasurable_lintegral h hf
  have e1 : ∫⁻ ω, Y ω ∂P = ENNReal.ofReal m := by
    rw [← h1]; exact MoT.POIA.lintegral_lintegral h hf
  have e2 : ∫⁻ ω, Y ω ^ 2 ∂P ≤ ENNReal.ofReal (m ^ 2 + v) := by
    rw [secondMoment h hN hf, h1, ENNReal.ofReal_add (sq_nonneg _) hv, ENNReal.ofReal_pow hm]
    gcongr
  have hfin : ∀ᵐ ω ∂P, Y ω < ⊤ :=
    ae_lt_top' hYm (by rw [e1]; exact ENNReal.ofReal_ne_top)
  have i1 : ∫ ω, (Y ω).toReal ∂P = m := by
    rw [integral_toReal hYm hfin, e1, ENNReal.toReal_ofReal hm]
  have hmem : MemLp (fun ω => (Y ω).toReal) 2 P := by
    refine (memLp_two_iff_integrable_sq hYm.ennreal_toReal.aestronglyMeasurable).2 ?_
    have : (fun ω => (Y ω).toReal ^ 2) = fun ω => (Y ω ^ 2).toReal := by
      funext ω; simp
    rw [this]
    exact integrable_toReal_of_lintegral_ne_top (hYm.pow_const 2)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top e2)
  have i2 : ∫ ω, (Y ω).toReal ^ 2 ∂P ≤ m ^ 2 + v := by
    have : (fun ω => (Y ω).toReal ^ 2) = fun ω => (Y ω ^ 2).toReal := by
      funext ω; simp
    rw [this, integral_toReal (hYm.pow_const 2) (hfin.mono fun ω hω => ENNReal.pow_lt_top hω)]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) e2
  have hvar : variance (fun ω => (Y ω).toReal) P ≤ v := by
    rw [variance_eq_sub hmem]
    simp only [Pi.pow_apply]
    rw [i1]; linarith
  have h3 := meas_ge_le_variance_div_sq hmem hδ
  rw [i1] at h3
  exact h3.trans (ENNReal.ofReal_le_ofReal (by gcongr))

end CriticalFK.P102
