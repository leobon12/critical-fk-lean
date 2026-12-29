import CriticalFK.P58Remainder
import CriticalFK.P56Regularity
import MoT.S04B3AA

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.P58
open S31

lemma circlePath_joint_aemeasurable {z : ℂ} {r : ℝ} {K : Set ℂ} {a u : ℝ}
    (ha : Admissible z r K a) (hu : a ≤ u) :
    AEMeasurable (fun p : Fld (S01.diskWindow z r) × ℂ =>
      if p.2 ∈ K then circlePath p.2 u p.1 else 0) ((S01.diskLaw z r).prod volume) := by
  let Y : ℝ≥0 → Fld (S01.diskWindow z r) × ℂ → ℝ := fun t p =>
    if p.2 ∈ K then circle p.1 p.2 (u + t) - circle p.1 p.2 u else 0
  have hm (t : ℝ≥0) : Measurable (Y t) :=
    Measurable.ite (ha.2.1.measurableSet.preimage measurable_snd)
      ((measurable_circle_fixed_time _ _).sub (measurable_circle_fixed_time _ _)) measurable_const
  have hc : ∀ᵐ p ∂(S01.diskLaw z r).prod volume, Continuous (fun t => Y t p) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      ((P56.A3_Regularity_of z r ha.1).2 K a ha)] with p hp
    by_cases hx : p.2 ∈ K
    · have hh : Continuous (fun t : ℝ≥0 => circle p.1 p.2 (u + t)) :=
        hp.comp_continuous (continuous_const.prodMk (continuous_const.add NNReal.continuous_coe))
          (fun t => ⟨hx, hu.trans (le_add_of_nonneg_right t.2)⟩)
      simp only [Y, hx, ite_true]
      exact continuous_sub.comp (hh.prodMk continuous_const)
    · simpa only [Y, hx, ite_false] using (continuous_const : Continuous (fun _ : ℝ≥0 => (0 : ℝ)))
  have hh := MoT.S04B3A.aemeasurable_toC hm hc
  convert hh using 1
  ext p
  by_cases hx : p.2 ∈ K
  · simp only [hx, ite_true, Y, circlePath]
  · simp only [hx, ite_false, Y]
    rename_i t
    exact (MoT.S04L1.toC_apply continuous_const t).symm

lemma spatial_integrable_of_bound {z : ℂ} {r : ℝ} {K : Set ℂ} (hK : IsCompact K)
    {f : C(ℂ, ℝ)} (hf : NonnegTest K f) {N : Fld (S01.diskWindow z r) → ℂ → ℝ}
    (hm : AEStronglyMeasurable (fun p : Fld (S01.diskWindow z r) × ℂ => f p.2 * N p.1 p.2)
      ((S01.diskLaw z r).prod volume)) {C : ℝ} (hC : 0 ≤ C)
    (hN : ∀ h x, x ∈ K → 0 ≤ N h x ∧ N h x ≤ C) :
    Integrable (fun p : Fld (S01.diskWindow z r) × ℂ => f p.2 * N p.1 p.2)
      ((S01.diskLaw z r).prod volume) := by
  let := diskLaw_probability z r
  have hi : Integrable (fun p : Fld (S01.diskWindow z r) × ℂ => C * f p.2)
      ((S01.diskLaw z r).prod volume) := ((test_integrable hK hf).const_mul C).comp_snd (S01.diskLaw z r)
  apply hi.mono' hm
  exact ae_of_all _ fun p => by
    by_cases hx : p.2 ∈ K
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hf.2 _) (hN _ _ hx).1)]
      simpa only [mul_comm C] using mul_le_mul_of_nonneg_left (hN _ _ hx).2 (hf.2 p.2)
    · simp only [test_eq_zero hf hx, mul_zero, zero_mul, norm_zero, le_refl]

lemma test_integral_bound {K : Set ℂ} (hK : IsCompact K) {f : C(ℂ, ℝ)}
    (hf : NonnegTest K f) {M : ℝ} (hM : 0 ≤ M) (hfM : ∀ x, |f x| ≤ M) :
    (∫ x, f x) ≤ M * (volume K).toReal := by
  have he : (fun x => f x) = K.indicator f := by
    funext x
    by_cases hx : x ∈ K
    · simp [hx]
    · simp [hx, test_eq_zero hf hx]
  rw [he, integral_indicator hK.measurableSet]
  calc
    _ ≤ ∫ _ in K, M := setIntegral_mono_on (test_integrable hK hf).integrableOn
      (integrableOn_const hK.measure_lt_top.ne) hK.measurableSet
        (fun x _ => (le_abs_self _).trans (hfM x))
    _ = _ := by simp [integral_const, measureReal_def, mul_comm]

end CriticalFK.P58
