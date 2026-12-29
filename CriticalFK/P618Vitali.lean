import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-! P618: integrals pass to a limit which is reached after finitely many steps, under a bound of the squares. -/
set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace CriticalFK.P618

theorem le_min_add_sq {x K : ℝ≥0∞} (hK : K ≠ 0) (hK' : K ≠ ⊤) : x ≤ min x K + K⁻¹ * x ^ 2 := by
  rcases le_total x K with h | h
  · rw [min_eq_left h]; exact le_self_add
  · refine le_trans ?_ le_add_self
    calc x = K⁻¹ * (K * x) := by rw [← mul_assoc, ENNReal.inv_mul_cancel hK hK', one_mul]
      _ ≤ K⁻¹ * x ^ 2 := by rw [sq]; gcongr

theorem lintegral_limit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : ℕ → Ω → ℝ≥0∞} {F : Ω → ℝ≥0∞} (hm : ∀ n, AEMeasurable (f n) P) (h1 : ∀ᶠ n in atTop, ∫⁻ x, f n x ∂P = 1)
    {B : ℝ≥0∞} (hB : B ≠ ⊤) (h2 : ∀ᶠ n in atTop, ∫⁻ x, f n x ^ 2 ∂P ≤ B)
    (hl : ∀ᵐ x ∂P, ∀ᶠ n in atTop, f n x = F x) : ∫⁻ x, F x ∂P = 1 := by
  have hl' : ∀ᵐ x ∂P, Tendsto (fun n => f n x) atTop (𝓝 (F x)) := hl.mono fun x hx =>
    tendsto_const_nhds.congr' (hx.mono fun _ h => h.symm)
  refine le_antisymm ?_ ?_
  · calc ∫⁻ x, F x ∂P = ∫⁻ x, liminf (fun n => f n x) atTop ∂P :=
          lintegral_congr_ae (hl'.mono fun x hx => hx.liminf_eq.symm)
      _ ≤ liminf (fun n => ∫⁻ x, f n x ∂P) atTop := lintegral_liminf_le' hm
      _ = 1 := (tendsto_const_nhds.congr' (h1.mono fun _ h => h.symm)).liminf_eq
  · have h3 : ∀ k : ℕ, 1 ≤ ∫⁻ x, F x ∂P + ((k : ℝ≥0∞) + 1)⁻¹ * B := fun k => by
      set K : ℝ≥0∞ := (k : ℝ≥0∞) + 1 with hK
      have hK0 : K ≠ 0 := by simp [hK]
      have hK1 : K ≠ ⊤ := by simp [hK]
      have h4 : Tendsto (fun n => ∫⁻ x, min (f n x) K ∂P) atTop (𝓝 (∫⁻ x, min (F x) K ∂P)) :=
        tendsto_lintegral_of_dominated_convergence' (fun _ => K) (fun n => (hm n).min aemeasurable_const)
          (fun n => ae_of_all _ fun x => min_le_right _ _) (by simp [hK1])
          (hl'.mono fun x hx => hx.min tendsto_const_nhds)
      refine le_trans ?_ (add_le_add_left (lintegral_mono fun x => min_le_left (F x) K) _)
      refine ge_of_tendsto (h4.add_const _) ?_
      filter_upwards [h1, h2] with n hn hn2
      calc (1 : ℝ≥0∞) = ∫⁻ x, f n x ∂P := hn.symm
        _ ≤ ∫⁻ x, (min (f n x) K + K⁻¹ * f n x ^ 2) ∂P := lintegral_mono fun x => le_min_add_sq hK0 hK1
        _ = ∫⁻ x, min (f n x) K ∂P + K⁻¹ * ∫⁻ x, f n x ^ 2 ∂P := by
          rw [lintegral_add_left' ((hm n).min aemeasurable_const),
            lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hK0)]
        _ ≤ _ := by gcongr
    have h5 : Tendsto (fun k : ℕ => ∫⁻ x, F x ∂P + ((k : ℝ≥0∞) + 1)⁻¹ * B) atTop (𝓝 (∫⁻ x, F x ∂P + 0 * B)) := by
      refine Tendsto.const_add _ (ENNReal.Tendsto.mul_const ?_ (Or.inr hB))
      have := (tendsto_add_atTop_iff_nat 1).2 ENNReal.tendsto_inv_nat_nhds_zero
      simpa using this
    simpa using ge_of_tendsto' h5 h3

#print axioms lintegral_limit
end CriticalFK.P618
