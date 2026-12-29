import CriticalFK.P57BoundaryConditional

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.P57.Boundary
open S31 (brownLaw brownGood brownRho brownQ brownQInf brownAlive diskRegular)
open S32

lemma circle_exp_moment (hA : S31.A1_ExactCovariance)
    {z r : ℝ} {K : Set ℝ} {t₀ : ℝ} (ha : Admissible z r K t₀)
    {n : ℝ} (hn : t₀ ≤ n) {x : ℝ} (hx : x ∈ K) (t : ℝ) :
    Integrable (fun h => Real.exp (t * circle h x n)) (S01.diskLaw z r) ∧
      (∫ h, Real.exp (t * circle h x n) ∂S01.diskLaw z r) =
        Real.exp (t ^ 2 * (n + diskRegular z r x x) / 2) :=
  P57.circle_exp_moment hA (admissible_real_image ha) hn (real_mem hx) t

lemma regular_upper {z r t₀ x : ℝ} {K : Set ℝ}
    (ha : Admissible z r K t₀) (hx : x ∈ K) : diskRegular z r x x ≤ 2 * r :=
  P57.diskRegular_upper ha.1 ((admissible_real_image ha).2.2.1 (real_mem hx))

lemma tilted_weight_envelope {b n δ β : ℝ} (hb : 0 ≤ b) (hn : 1 ≤ n)
    (hδ : δ ∈ Icc (0 : ℝ) gapMax) (hsmall : δ * Real.sqrt n ≤ 1) :
    Real.exp ((criticalExponent - δ) * β - (criticalExponent - δ) ^ 2 * n / 2) *
      weight δ (max 0 (b + criticalExponent * n - β)) ≤
      (2 * Real.sqrt n * Real.exp ((b + criticalExponent * n) / Real.sqrt n - (criticalExponent - δ) ^ 2 * n / 2)) *
        Real.exp ((criticalExponent - δ - 1 / Real.sqrt n) * β) := by
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by linarith)
  have hw := (weight_bounds hδ.1 (le_max_left 0 (b + criticalExponent * n - β))).2
  have he := max_exp_bound hs (b + criticalExponent * n - β)
  calc
    _ ≤ Real.exp ((criticalExponent - δ) * β - (criticalExponent - δ) ^ 2 * n / 2) *
        (2 * Real.sqrt n * Real.exp ((b + criticalExponent * n - β) / Real.sqrt n)) :=
      mul_le_mul_of_nonneg_left (hw.trans (by linarith)) (Real.exp_pos _).le
    _ = _ := by
      rw [mul_left_comm (Real.exp _) (2 * Real.sqrt n), mul_assoc (2 * Real.sqrt n),
        ← Real.exp_add, ← Real.exp_add]
      congr 2
      ring

lemma small_exponent_bound {b n δ G g : ℝ} (hb : 0 ≤ b) (hn : 1 ≤ n)
    (hδ : δ ∈ Icc (0 : ℝ) gapMax) (hs : δ * Real.sqrt n ≤ 1)
    (hG : 0 ≤ G) (hg : g ≤ G) :
    (b + criticalExponent * n) / Real.sqrt n - (criticalExponent - δ) ^ 2 * n / 2 +
      (criticalExponent - δ - 1 / Real.sqrt n) ^ 2 * (n + g) / 2 ≤ b + 2 + 2 * G := by
  have hn0 : 0 ≤ n := by linarith
  have hr : 0 < Real.sqrt n := Real.sqrt_pos.2 (by linarith)
  have hr1 : 1 ≤ Real.sqrt n := by simpa using Real.sqrt_le_sqrt hn
  have hr2 := Real.sq_sqrt hn0
  have hi : 1 / Real.sqrt n ≤ 1 := (div_le_one hr).2 hr1
  have ht : (criticalExponent - δ - 1 / Real.sqrt n) ∈ Icc (-1 : ℝ) 2 :=
    ⟨by have := exponent_lower_bound hδ; linarith, by
      have := one_div_pos.mpr hr
      have ha : criticalExponent ≤ 2 := by nlinarith [criticalExponent_sq, criticalExponent_pos]
      linarith [hδ.1]⟩
  have ht2 : (criticalExponent - δ - 1 / Real.sqrt n) ^ 2 ≤ 4 := by nlinarith [ht.1, ht.2]
  have hbg : (criticalExponent - δ - 1 / Real.sqrt n) ^ 2 * g ≤ 4 * G :=
    (mul_le_mul_of_nonneg_left hg (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_right ht2 hG)
  have hbr : b / Real.sqrt n ≤ b := (div_le_iff₀ hr).2 (by nlinarith)
  have he : (b + criticalExponent * n) / Real.sqrt n - (criticalExponent - δ) ^ 2 * n / 2 +
      (criticalExponent - δ - 1 / Real.sqrt n) ^ 2 * n / 2 = b / Real.sqrt n + δ * Real.sqrt n + 1 / 2 := by
    field_simp
    nlinarith [hr2]
  nlinarith

end CriticalFK.P57.Boundary
