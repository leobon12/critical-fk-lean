import CriticalFK.F04CutoffExhaustion

/-! # Common generator envelopes on compact interior boxes. -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.F04.Localization
open CriticalFK.F04.Semigroup

lemma quotient_envelope_of_bounds {v C K u : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hb : |v| ≤ 4 * C) (hq : |v| ≤ K * u ^ 2) :
    |v / (4 * u ^ 2)| ≤ envelope C K u := by
  by_cases hu : u = 0
  · subst u
    simp only [pow_two, mul_zero, div_zero, abs_zero, envelope, zero_mul, add_zero,
      inv_one, mul_one]
    positivity
  have hu2 : 0 < u ^ 2 := sq_pos_of_ne_zero hu
  rw [abs_div, abs_of_pos (by positivity : 0 < 4 * u ^ 2)]
  unfold envelope
  rw [← div_eq_mul_inv]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have h := mul_le_mul_of_nonneg_right hb (sq_nonneg u)
  nlinarith

lemma quadratic_of_local_bound {F : ℝ → ℝ} {a C K : ℝ}
    (ha : 0 < a) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hb : ∀ u, |F u| ≤ 4 * C)
    (hs : ∀ u, |u| ≤ a → |F u| ≤ K * u ^ 2) (u : ℝ) :
    |F u| ≤ (K + 4 * C / a ^ 2) * u ^ 2 := by
  have hp : 0 ≤ 4 * C / a ^ 2 := by positivity
  by_cases hu : |u| ≤ a
  · exact (hs u hu).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hp)
      (sq_nonneg u))
  · have hsq : a ^ 2 ≤ u ^ 2 := by nlinarith [sq_abs u, abs_nonneg u, not_le.mp hu]
    have h := mul_le_mul_of_nonneg_left hsq hp
    have hid : 4 * C / a ^ 2 * a ^ 2 = 4 * C := by field_simp
    rw [hid] at h
    have hk := mul_nonneg hK (sq_nonneg u)
    exact (hb u).trans (by nlinarith)

lemma powerApprox_line_bound (k n : ℕ) {δ : ℝ} (hδ : 0 < δ)
    {z : ℝ × ℝ} (hz : δ ≤ z.1 ∨ δ ≤ z.2) :
    |powerApprox k n z| ≤ (δ ^ k)⁻¹ := by
  rw [abs_of_nonneg (powerApprox_bounds k n z).1]
  exact (powerApprox_bounds k n z).2.trans (killedPower_bound k hδ hz)

lemma leftDifference_eq_of_box {f g : (ℝ × ℝ) → ℝ} {δ R : ℝ}
    (hδ : 0 < δ) (he : EqOn f g (Icc (δ / 2) (R + δ / 2) ×ˢ
      Icc (δ / 2) (R + δ / 2)))
    {z : ℝ × ℝ} (hz : z ∈ Icc δ R ×ˢ Icc δ R) {u : ℝ} (hu : |u| ≤ δ / 2) :
    leftDifference f z u = leftDifference g z u := by
  have hu' := abs_le.mp hu
  have hy : z.2 ∈ Icc (δ / 2) (R + δ / 2) := by constructor <;> linarith [hz.2.1, hz.2.2]
  have h0 : z ∈ Icc (δ / 2) (R + δ / 2) ×ˢ Icc (δ / 2) (R + δ / 2) :=
    ⟨by constructor <;> linarith [hz.1.1, hz.1.2], hy⟩
  have hp : (z.1 + u, z.2) ∈ Icc (δ / 2) (R + δ / 2) ×ˢ
      Icc (δ / 2) (R + δ / 2) := ⟨by constructor <;> dsimp <;> linarith [hz.1.1, hz.1.2], hy⟩
  have hm : (z.1 - u, z.2) ∈ Icc (δ / 2) (R + δ / 2) ×ˢ
      Icc (δ / 2) (R + δ / 2) := ⟨by constructor <;> dsimp <;> linarith [hz.1.1, hz.1.2], hy⟩
  simp only [leftDifference, secondDifference, he hp, he hm, he h0]

lemma rightDifference_eq_of_box {f g : (ℝ × ℝ) → ℝ} {δ R : ℝ}
    (hδ : 0 < δ) (he : EqOn f g (Icc (δ / 2) (R + δ / 2) ×ˢ
      Icc (δ / 2) (R + δ / 2)))
    {z : ℝ × ℝ} (hz : z ∈ Icc δ R ×ˢ Icc δ R) {u : ℝ} (hu : |u| ≤ δ / 2) :
    rightDifference f z u = rightDifference g z u := by
  exact leftDifference_eq_of_box hδ (f := f ∘ Prod.swap) (g := g ∘ Prod.swap)
    (z := z.swap) (fun q hq => he ⟨hq.2, hq.1⟩) ⟨hz.2, hz.1⟩ hu

theorem powerApprox_uniform_envelope (k : ℕ) {δ : ℝ} (hδ : 0 < δ) (R : ℝ) :
    ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧
      ∀ᶠ n : ℕ in atTop, ∀ z ∈ Icc δ R ×ˢ Icc δ R, ∀ u : ℝ,
        |leftDifference (powerApprox k n) z u / (4 * u ^ 2)| ≤ envelope C K u ∧
        |rightDifference (powerApprox k n) z u / (4 * u ^ 2)| ≤ envelope C K u := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (eventually_powerApprox_eq_on_box k (half_pos hδ) (R + δ / 2))
  obtain ⟨C₀, K₀, hK₀, _, hL, hR⟩ := compact_test_bounds
    (powerApprox_contDiff k N) (powerApprox_compact k N)
  let C : ℝ := (δ ^ k)⁻¹
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let K : ℝ := K₀ + 4 * C / (δ / 2) ^ 2
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨C, K, hC, hK, eventually_atTop.mpr ⟨N, ?_⟩⟩
  intro n hn z hz u
  have he : EqOn (powerApprox k n) (powerApprox k N)
      (Icc (δ / 2) (R + δ / 2) ×ˢ Icc (δ / 2) (R + δ / 2)) :=
    fun q hq => (hN n hn hq).trans (hN N le_rfl hq).symm
  have hBL : ∀ v, |leftDifference (powerApprox k n) z v| ≤ 4 * C :=
    secondDifference_bound (fun x => powerApprox_line_bound k n hδ
      (z := (x, z.2)) (Or.inr hz.2.1)) z.1
  have hBR : ∀ v, |rightDifference (powerApprox k n) z v| ≤ 4 * C :=
    secondDifference_bound (fun y => powerApprox_line_bound k n hδ
      (z := (z.1, y)) (Or.inl hz.1.1)) z.2
  have hQL : ∀ v, |leftDifference (powerApprox k n) z v| ≤ K * v ^ 2 :=
    quadratic_of_local_bound (half_pos hδ) hC hK₀ hBL fun v hv => by
      rw [leftDifference_eq_of_box hδ he hz hv]
      exact hL z v
  have hQR : ∀ v, |rightDifference (powerApprox k n) z v| ≤ K * v ^ 2 :=
    quadratic_of_local_bound (half_pos hδ) hC hK₀ hBR fun v hv => by
      rw [rightDifference_eq_of_box hδ he hz hv]
      exact hR z v
  exact ⟨quotient_envelope_of_bounds hC hK (hBL u) (hQL u),
    quotient_envelope_of_bounds hC hK (hBR u) (hQR u)⟩

#print axioms powerApprox_uniform_envelope

end CriticalFK.F04.Localization
