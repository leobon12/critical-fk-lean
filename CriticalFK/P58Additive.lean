import CriticalFK.P58KilledSpatial

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.P58
open S31

lemma brownAlive_translate (δ a T R : ℝ) :
    brownAlive δ a T R = brownAlive δ 0 (T - a) R := by
  ext w
  constructor
  · intro h s hs
    have hh := h (a + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    simpa [brownRho] using hh
  · intro h s hs
    have hh := h (s - a) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    simpa [brownRho] using hh

/-- Uniform estimate for the additive density killed at the ceiling. -/
theorem killedAdditive_of_splitting_survival (hA : S31.A2_BrownianSplitting)
    (hS : S31.B4_Survival) : S31.D3_KilledAdditive := by
  intro z r K a ha b hb
  obtain ⟨C, hC, hsurv⟩ := hS.2
  let E := Real.exp (2 * b + 2 * a)
  let V := (volume K).toReal
  refine ⟨E * C * (V + 1), mul_pos (mul_pos (Real.exp_pos _) hC)
    (by dsimp [V]; positivity), ?_⟩
  intro T hT δ hδ f hf M hM hfM
  have haT : a ≤ T := by linarith [ha.2.2.2.1]
  have ht : 0 < T - a := by linarith [ha.2.2.2.1]
  let g := δ + 1 / Real.sqrt (T - a)
  have hg : 0 ≤ g := add_nonneg hδ.1 (by positivity)
  have hmean (R : ℝ) (hR : 0 < R) :
      (∫ _ in killedEvent false δ a a T R, (1 : ℝ) ∂brownLaw) ≤ (C * g) * (1 + R) := by
    change (∫ _ in brownAlive δ a T R, (1 : ℝ) ∂brownLaw) ≤ _
    rw [brownAlive_translate, integral_const]
    simp only [smul_eq_mul, mul_one, measureReal_def, Measure.restrict_apply_univ]
    have h := hsurv δ hδ (T - a) ht R hR
    calc
      _ ≤ C * R * g := h
      _ ≤ C * (1 + R) * g := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith : R ≤ 1 + R) hC.le) hg
      _ = _ := by ring
  have hq : ∀ R > (0 : ℝ), 0 ≤ (1 : ℝ) ∧ 1 ≤ 1 * (1 + R) := by
    intro R hR
    constructor <;> linarith
  have hh := killed_mass_estimate hA ha hb.le haT le_rfl hδ
    (by norm_num : (0 : ℝ) ≤ 1) (mul_nonneg hC.le hg) false measurable_const hq hmean hf
  have he : fieldKilled false b a a (2 - δ) T (fun _ => (1 : ℝ)) =
      (fun (h : Fld (S01.diskWindow z r)) x =>
        if aliveEvent b a T h x then exponential (2 - δ) T h x else 0) := by
    funext h x
    simp only [fieldKilled, Bool.false_eq_true, false_implies, and_true, mul_one]
  rw [he] at hh
  calc
    _ ≤ E * (C * g) * (∫ x, f x) := hh
    _ ≤ E * (C * g) * (M * V) := mul_le_mul_of_nonneg_left
      (test_integral_bound ha.2.1 hf hM hfM) (by dsimp [E]; positivity)
    _ ≤ E * (C * g) * (M * (V + 1)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (by linarith : V ≤ V + 1) hM) (by dsimp [E]; positivity)
    _ = _ := by dsimp [g]; ring

end CriticalFK.P58
