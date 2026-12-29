import CriticalFK.P454Plane
import CriticalFK.P454Step

/-! P454, step 11: densities on the open quadrant: uniqueness by the Laplace transform, scaling. -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal
namespace CriticalFK.P454

abbrev nu : Measure ℝ := volume.restrict (Ioi 0)
abbrev qu : Measure (ℝ × ℝ) := nu.prod nu

lemma qu_eq : qu = volume.restrict (Ioi 0 ×ˢ Ioi 0) := by
  rw [qu, Measure.prod_restrict]; rfl

lemma qu_pos : ∀ᵐ p ∂qu, 0 < p.1 ∧ 0 < p.2 := by
  rw [qu_eq]; exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)

/-- The exponential weight. -/
def ew (a b : ℝ) (p : ℝ × ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(a * p.1 + b * p.2)))

lemma ew_meas (a b : ℝ) : Measurable (ew a b) := by unfold ew; fun_prop

lemma ew_add (a b a' b' : ℝ) (p : ℝ × ℝ) : ew a b p * ew a' b' p = ew (a + a') (b + b') p := by
  unfold ew; rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring

lemma ew_ne (a b : ℝ) (p : ℝ × ℝ) : ew a b p ≠ 0 ∧ ew a b p ≠ ⊤ :=
  ⟨by unfold ew; simp [Real.exp_pos], ENNReal.ofReal_ne_top⟩

theorem dens_uniq {f g : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (c c' : ℝ)
    (fin : ∫⁻ p, ew c c' p * f p ∂qu ≠ ⊤)
    (h : ∀ i j : ℕ, ∫⁻ p, ew (c + i) (c' + j) p * f p ∂qu = ∫⁻ p, ew (c + i) (c' + j) p * g p ∂qu) : f =ᵐ[qu] g := by
  have h0 := h 0 0
  simp only [Nat.cast_zero, add_zero] at h0
  have mf : Measurable fun p => ew c c' p * f p := (ew_meas _ _).mul hf
  have mg : Measurable fun p => ew c c' p * g p := (ew_meas _ _).mul hg
  let N (f : ℝ × ℝ → ℝ≥0∞) := qu.withDensity fun p => ew c c' p * f p
  have f1 : IsFiniteMeasure (N f) := isFiniteMeasure_withDensity fin
  have f2 : IsFiniteMeasure (N g) := isFiniteMeasure_withDensity (h0 ▸ fin)
  have hq (f : ℝ × ℝ → ℝ≥0∞) : OnQ (N f) :=
    (withDensity_absolutelyContinuous _ _).ae_le (qu_pos.mono fun p hp => ⟨hp.1.le, hp.2.le⟩)
  have hl (f : ℝ × ℝ → ℝ≥0∞) (mf : Measurable fun p => ew c c' p * f p) (i j : ℕ) :
      lap2 (N f) i j = (∫⁻ p, ew (c + i) (c' + j) p * f p ∂qu).toReal := by
    rw [lap2, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => (Real.exp_pos _).le) (by fun_prop),
      lintegral_withDensity_eq_lintegral_mul _ mf (by fun_prop)]
    congr 1
    refine lintegral_congr fun p => ?_
    rw [← ew_add]; simp only [Pi.mul_apply]
    change _ * ew i j p = _
    ring
  have := q_uniq (hq f) (hq g) fun i j => by rw [hl f mf, hl g mg, h]
  have h2 := (withDensity_eq_iff mf.aemeasurable mg.aemeasurable fin).1 this
  exact h2.mono fun p hp => (ENNReal.mul_right_inj (ew_ne _ _ _).1 (ew_ne _ _ _).2).1 hp

theorem dens_scale {t : ℝ} (ht : 0 < t) {h : ℝ × ℝ → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ p, h p ∂qu = ENNReal.ofReal (t ^ 2) * ∫⁻ p, h (t * p.1, t * p.2) ∂qu := by
  have h2 : Measurable fun p : ℝ × ℝ => h (t * p.1, t * p.2) := hh.comp (by fun_prop)
  rw [lintegral_prod _ hh.aemeasurable, lintegral_prod _ h2.aemeasurable, lscale ht, ← lintegral_const_mul _
    h2.lintegral_prod_right']
  refine lintegral_congr fun x => ?_
  have h3 : Measurable fun y : ℝ => h (t * x, t * y) := hh.comp (by fun_prop)
  rw [lscale ht, lintegral_const_mul _ h3, ← mul_assoc,
    ← ENNReal.ofReal_mul ht.le, pow_two]

end CriticalFK.P454
