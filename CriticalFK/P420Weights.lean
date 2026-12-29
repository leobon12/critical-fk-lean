import CriticalFK.P419Words
import Mathlib.Analysis.MeanInequalitiesPow

/-! Fractional weights used at a frontier of the window forest. -/
noncomputable section
open scoped BigOperators ENNReal Classical
namespace CriticalFK.P420

theorem weight_one_le {θ D P : ℝ} (hD : 0 ≤ D) (hP : 0 < P) :
    1 ≤ S22.momentWeight θ D P := by
  unfold S22.momentWeight
  simpa using ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ 1 + (D / P)^θ from
    le_add_of_nonneg_right (Real.rpow_nonneg (div_nonneg hD hP.le) θ))

theorem weight_zero {θ P : ℝ} (hθ : 0 < θ) :
    S22.momentWeight θ 0 P = 1 := by
  simp [S22.momentWeight, Real.zero_rpow (ne_of_gt hθ)]

/-- A split passes one weight to each child, with no exponent accumulation. -/
theorem weight_add {θ D E P : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hD : 0 ≤ D) (hE : 0 ≤ E) (hP : 0 < P) :
    S22.momentWeight θ (D + E) P ≤
      S22.momentWeight θ D P * S22.momentWeight θ E P := by
  unfold S22.momentWeight
  rw [← ENNReal.ofReal_mul (by positivity), add_div]
  apply ENNReal.ofReal_le_ofReal
  have h := Real.rpow_add_le_add_rpow (div_nonneg hD hP.le)
    (div_nonneg hE hP.le) hθ hθ1
  have hprod : 0 ≤ (D/P)^θ * (E/P)^θ := by positivity
  nlinarith

theorem weight_sum {ι : Type*} (s : Finset ι) (D : ι → ℝ) {θ P : ℝ}
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hD : ∀ i ∈ s, 0 ≤ D i) (hP : 0 < P) :
    S22.momentWeight θ (∑ i ∈ s, D i) P ≤
      ∏ i ∈ s, S22.momentWeight θ (D i) P := by
  induction s using Finset.induction_on with
  | empty => simp [weight_zero hθ]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact (weight_add hθ.le hθ1 (hD a (by simp))
      (Finset.sum_nonneg fun i hi => hD i (by simp [hi])) hP).trans
      (mul_le_mul' le_rfl (ih fun i hi => hD i (by simp [hi])))

/-- Changing normalization is charged once, at the first enclosing core. -/
theorem weight_change_scale {θ D P Q : ℝ} (hD : 0 ≤ D) (hP : 0 < P)
    (hQ : 0 < Q) :
    S22.momentWeight θ D Q ≤ ENNReal.ofReal (max 1 ((P/Q)^θ)) *
      S22.momentWeight θ D P := by
  unfold S22.momentWeight
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have he : D/Q = (P/Q)*(D/P) := by field_simp
  rw [he, Real.mul_rpow (by positivity) (by positivity)]
  have h1 : 1 ≤ max 1 ((P/Q)^θ) := le_max_left _ _
  have h2 : (P/Q)^θ ≤ max 1 ((P/Q)^θ) := le_max_right _ _
  have h3 := mul_le_mul_of_nonneg_right h2
    (Real.rpow_nonneg (div_nonneg hD hP.le) θ)
  nlinarith

/-- Nonnegative countable integration, before any conditioning or division. -/
def weightedMass {Ω : Type*} (q : Ω → ℝ≥0∞) (E : Ω → Prop)
    (D : Ω → ℝ) (θ P : ℝ) : ℝ≥0∞ :=
  ∑' x, q x * if E x then S22.momentWeight θ (D x) P else 0

theorem weightedMass_mono {Ω : Type*} {q : Ω → ℝ≥0∞} {E F : Ω → Prop}
    {D V : Ω → ℝ} {θ P : ℝ} (hθ : 0 ≤ θ) (hP : 0 < P)
    (hE : ∀ x, E x → F x) (hD : ∀ x, 0 ≤ D x) (hV : ∀ x, D x ≤ V x) :
    weightedMass q E D θ P ≤ weightedMass q F V θ P := by
  apply ENNReal.tsum_le_tsum
  intro x
  gcongr
  by_cases h : E x
  · simp only [h, hE x h, ite_true]
    exact P419.weight_mono hθ (hD x) (hV x) hP
  · simp [h]

theorem weightedMass_product {Ω Ξ : Type*} (q : Ω → ℝ≥0∞) (p : Ξ → ℝ≥0∞)
    (E : Ω → Prop) (F : Ξ → Prop) (D : Ω → ℝ) (V : Ξ → ℝ) {θ P : ℝ}
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hP : 0 < P)
    (hD : ∀ x, 0 ≤ D x) (hV : ∀ y, 0 ≤ V y) :
    weightedMass (fun z : Ω × Ξ => q z.1 * p z.2)
      (fun z => E z.1 ∧ F z.2) (fun z => D z.1 + V z.2) θ P ≤
        weightedMass q E D θ P * weightedMass p F V θ P := by
  unfold weightedMass
  rw [ENNReal.tsum_prod', ← ENNReal.tsum_mul_right]
  simp_rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun x => ENNReal.tsum_le_tsum fun y => ?_
  by_cases hx : E x <;> by_cases hy : F y <;> simp only [hx, hy, and_self,
    false_and, and_false, ite_true, ite_false, mul_zero, zero_mul, le_refl]
  simpa only [mul_assoc, mul_left_comm, mul_comm] using
    mul_le_mul' (le_refl (q x * p y)) (weight_add hθ hθ1 (hD x) (hV y) hP)

/-- The one-node induction step: the shell is integrated under its original
product weight, while every restriction on the core remains inside the sum. -/
theorem weightedMass_shell {Ω Ξ : Type*} (q : Ω → ℝ≥0∞) (p : Ξ → ℝ≥0∞)
    (E : Ω → Prop) (D : Ω → ℝ) (V : Ξ → ℝ) (S : ℝ → Ξ → Prop)
    (θ P Q : ℝ) (B : ℝ≥0∞)
    (hD : ∀ x, 0 ≤ D x)
    (h : ∀ d : ℝ, 0 ≤ d →
      weightedMass p (S d) (fun y => d + V y) θ P ≤
        B * S22.momentWeight θ d Q) :
    weightedMass (fun z : Ω × Ξ => q z.1 * p z.2)
      (fun z => E z.1 ∧ S (D z.1) z.2) (fun z => D z.1 + V z.2) θ P ≤
        B * weightedMass q E D θ Q := by
  unfold weightedMass
  rw [ENNReal.tsum_prod', ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun x => ?_
  by_cases hx : E x
  · simp only [hx, true_and, ite_true]
    simp_rw [mul_assoc]
    rw [ENNReal.tsum_mul_left]
    have hh := mul_le_mul' (le_refl (q x)) (h (D x) (hD x))
    simpa only [weightedMass, mul_assoc, mul_left_comm] using hh
  · simp [hx]

end CriticalFK.P420
