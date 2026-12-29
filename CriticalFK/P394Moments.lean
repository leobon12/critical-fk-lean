import CriticalFK.P161RingTail

/-! Geometric chunk moments, always before the disk tilt. -/
noncomputable section
open MeasureTheory Set Filter
open scoped NNReal ENNReal BigOperators Classical Topology
namespace CriticalFK.P394
open P161 S08

/-- Dropping a fixed prefix preserves the independent geometric reference law. -/
lemma drop_sum (k a : ℕ) (ha : a ≤ k) (F : List ℕ → ℝ≥0∞) :
    lenSum k (fun r => (1 / 2 : ℝ≥0∞) ^ (k + r.sum) * F (r.drop a)) =
      lenSum (k - a) (fun r => (1 / 2 : ℝ≥0∞) ^ (k - a + r.sum) * F r) := by
  induction a generalizing k with
  | zero => simp
  | succ a ih =>
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [lenSum_succ]
    have e : ∀ x : ℕ, lenSum k (fun r => (1 / 2 : ℝ≥0∞) ^ (k + 1 + (x :: r).sum) *
        F ((x :: r).drop (a + 1))) =
        (1 / 2 : ℝ≥0∞) ^ (x + 1) *
          lenSum (k - a) (fun r => (1 / 2 : ℝ≥0∞) ^ (k - a + r.sum) * F r) := by
      intro x
      rw [← ih k (by omega), ← lenSum_mul_left]
      apply lenSum_congr
      intro r _
      rw [List.drop_succ_cons, List.sum_cons,
        show k + 1 + (x + r.sum) = (x + 1) + (k + r.sum) by omega, pow_add]
      ring
    rw [tsum_congr e, ENNReal.tsum_mul_right]
    have h : ∑' x : ℕ, (1 / 2 : ℝ≥0∞) ^ (x + 1) = 1 := by
      simpa [geoM] using geoM_one
    rw [h, one_mul, Nat.add_sub_add_right]

/-- The exponent depends on the chunk length, not the length of the whole ring. -/
lemma prefix_mgf {t : ℝ} (h1 : -(1 / 8) ≤ t) (h2 : t ≤ 1 / 8)
    (k i : ℕ) (hi : i ≤ k) :
    lenSum k (fun r => (1 / 2 : ℝ≥0∞) ^ (k + r.sum) *
      ENNReal.ofReal (Real.exp (t * (((r.take i).sum : ℝ) - i)))) ≤
      ENNReal.ofReal (Real.exp (3 * t ^ 2 * i)) := by
  have hq := exp_quad h1 h2
  have hpos : 0 < 2 - Real.exp t := (Real.exp_pos _).trans_le hq
  have e : ∀ r : List ℕ, (1 / 2 : ℝ≥0∞) ^ (k + r.sum) *
      ENNReal.ofReal (Real.exp (t * (((r.take i).sum : ℝ) - i))) =
      ENNReal.ofReal (Real.exp (-(t * i))) * ((1 / 2 : ℝ≥0∞) ^ (k + r.sum) *
        ENNReal.ofReal (Real.exp t) ^ (r.take i).sum) := by
    intro r
    have : Real.exp (t * (((r.take i).sum : ℝ) - i)) =
        Real.exp (-(t * i)) * Real.exp t ^ (r.take i).sum := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    rw [this, ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_pow (Real.exp_pos _).le]
    ring
  simp_rw [e]
  rw [lenSum_mul_left, lenSum_mgf _ _ _ hi, geoM_ofReal (Real.exp_pos _).le (by linarith),
    ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  have h3 : 1 / (2 - Real.exp t) ≤ Real.exp (t + 3 * t ^ 2) := by
    rw [div_le_iff₀ hpos]
    calc (1 : ℝ) = Real.exp (t + 3 * t ^ 2) * Real.exp (-(t + 3 * t ^ 2)) := by
          rw [← Real.exp_add]; simp
      _ ≤ _ := by gcongr
  calc _ ≤ Real.exp (-(t * i)) * Real.exp (t + 3 * t ^ 2) ^ i := by gcongr
    _ = Real.exp (3 * t ^ 2 * i) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring

lemma chunk_sum (r : List ℕ) {a b : ℕ} (hab : a ≤ b) :
    ((r.drop a).take (b - a)).sum + (r.take a).sum = (r.take b).sum := by
  have h : r.take b = r.take a ++ (r.drop a).take (b - a) := by
    rw [← List.take_add, Nat.add_sub_of_le hab]
  rw [h, List.sum_append, add_comm]

lemma chunk_mgf {t : ℝ} (h1 : -(1 / 8) ≤ t) (h2 : t ≤ 1 / 8)
    (k a b : ℕ) (hab : a ≤ b) (hb : b ≤ k) :
    lenSum k (fun r => (1 / 2 : ℝ≥0∞) ^ (k + r.sum) *
      ENNReal.ofReal (Real.exp
        (t * (((r.take b).sum : ℝ) - (r.take a).sum - (b - a : ℕ))))) ≤
      ENNReal.ofReal (Real.exp (3 * t ^ 2 * (b - a : ℕ))) := by
  have e : ∀ r : List ℕ,
      ((r.take b).sum : ℝ) - (r.take a).sum = ((r.drop a).take (b - a)).sum := by
    intro r
    have h : (((r.drop a).take (b - a)).sum : ℝ) + (r.take a).sum = (r.take b).sum := by
      exact_mod_cast chunk_sum r hab
    linarith
  simp_rw [e]
  rw [drop_sum k a (hab.trans hb) (fun s => ENNReal.ofReal
    (Real.exp (t * (((s.take (b - a)).sum : ℝ) - (b - a : ℕ)))))]
  exact prefix_mgf h1 h2 (k - a) (b - a) (by omega)

lemma lenSum_add (k : ℕ) (F G : List ℕ → ℝ≥0∞) :
    lenSum k (fun r => F r + G r) = lenSum k F + lenSum k G := by
  simp only [lenSum]
  rw [← ENNReal.tsum_add]
  exact tsum_congr fun r => by split_ifs <;> simp

lemma lenSum_finset {ι : Type*} (k : ℕ) (s : Finset ι) (F : ι → List ℕ → ℝ≥0∞) :
    lenSum k (fun r => ∑ i ∈ s, F i r) = ∑ i ∈ s, lenSum k (F i) := by
  simp only [lenSum]
  rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  exact tsum_congr fun r => by split_ifs <;> simp

end CriticalFK.P394
