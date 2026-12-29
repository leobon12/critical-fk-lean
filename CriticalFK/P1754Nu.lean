import CriticalFK.P1754Singular
import CriticalFK.P1428Main

/-! P1754: integrals of the second coordinate under the limit measure `P1428.nu`. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BigOperators BoundedContinuousFunction
namespace CriticalFK.P1754
open P1428

variable {r : ℕ}

theorem gs_bell {ι : Type} [Fintype ι] (x : ι → ℝ) : ENNReal.ofReal (gs x) = ∏ k, bell (x k) := by
  unfold gs bell
  rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le, ← Real.exp_sum]
  congr 2
  rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ => (neg_div _ _).symm

theorem nu_second {ι : Type} [Fintype ι] {D : ℕ} (L : (Fin r → ℝ) →ₗ[ℝ] (Fin D → ℝ))
    (a : Fin D → ℝ) (g : (Fin D → ℝ) → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ u, g u.2 ∂nu ι L a = (∫⁻ x : ι → ℝ, ∏ k, bell (x k)) *
      ∫⁻ t, (∏ k, bell ((a + L t) k)) * g (a + L t) := by
  have hLm : Measurable L := L.continuous_of_finiteDimensional.measurable
  have hb : ∀ {κ : Type} [Fintype κ], Measurable fun x : κ → ℝ => ∏ k, bell (x k) := fun {κ} _ =>
    Finset.measurable_prod _ fun k _ => bell_measurable.comp (measurable_pi_apply k)
  have hg2 : Measurable fun u : (ι → ℝ) × (Fin D → ℝ) => g u.2 := hg.comp measurable_snd
  have h1 := lintegral_map (μ := (volume : Measure ((ι → ℝ) × (Fin r → ℝ))).withDensity
    (fun z => ENNReal.ofReal (gs z.1 * gs (a + L z.2)))) hg2 (nu_map_cont L a).measurable
  have hg3 : Measurable fun z : (ι → ℝ) × (Fin r → ℝ) => g (a + L z.2) :=
    hg.comp ((hLm.comp measurable_snd).const_add a)
  have h2 := lintegral_withDensity_eq_lintegral_mul
    (volume : Measure ((ι → ℝ) × (Fin r → ℝ))) (dens_cont L a).measurable.ennreal_ofReal hg3
  refine h1.trans (h2.trans ?_)
  have hq : Measurable fun t : Fin r → ℝ => (∏ k, bell ((a + L t) k)) * g (a + L t) :=
    (hb.comp (hLm.const_add a)).mul (hg.comp (hLm.const_add a))
  have h4 := lintegral_prod_mul (μ := (volume : Measure (ι → ℝ)))
    (ν := (volume : Measure (Fin r → ℝ))) hb.aemeasurable hq.aemeasurable
  refine Eq.trans ?_ h4
  rw [← Measure.volume_eq_prod]
  refine lintegral_congr fun z => ?_
  simp only [Pi.mul_apply]
  rw [ENNReal.ofReal_mul (gs_pos _).le, gs_bell, gs_bell, mul_assoc]

theorem bell_box {ι : Type} [Fintype ι] : ∫⁻ x : ι → ℝ, ∏ k, bell (x k) ≠ ∞ := by
  simpa using (box_finite (κ := ι) fun _ => False).ne

end CriticalFK.P1754
