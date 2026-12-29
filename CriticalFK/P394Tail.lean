import CriticalFK.P394Moments

/-! A simultaneous short-chunk estimate for the unnormalized tilted ring. -/
noncomputable section
open MeasureTheory Set Filter
open scoped NNReal ENNReal BigOperators Classical Topology
namespace CriticalFK.P394
open P161 S08

/-- The exact event in U10.3.ring. -/
def badChunks (D ε P : ℝ) : Set (List ℕ) :=
  {r | ∃ a b : ℕ, a ≤ b ∧ b ≤ r.length ∧ (b - a : ℕ) ≤ D * P ∧
    |((r.take b).sum : ℝ) - (r.take a).sum - (b - a : ℕ)| > ε * P}

lemma chunk_tail {k a b : ℕ} (hab : a ≤ b) (hb : b ≤ k)
    {D ε P t : ℝ} (hP : 0 ≤ P) (ht : 0 ≤ t) (ht8 : t ≤ 1 / 8)
    (htD : 3 * t * D ≤ ε / 2) (hlen : (b - a : ℕ) ≤ D * P) :
    lenSum k ({r : List ℕ |
        ε * P < |((r.take b).sum : ℝ) - (r.take a).sum - (b - a : ℕ)|}.indicator
      (fun r => (1 / 2 : ℝ≥0∞) ^ (k + r.sum))) ≤
      ENNReal.ofReal (2 * Real.exp (-(t * ε / 2) * P)) := by
  let E := ENNReal.ofReal (Real.exp (-(t * (ε * P))))
  have hm : lenSum k ({r : List ℕ |
        ε * P < |((r.take b).sum : ℝ) - (r.take a).sum - (b - a : ℕ)|}.indicator
      (fun r => (1 / 2 : ℝ≥0∞) ^ (k + r.sum))) ≤
      lenSum k (fun r => E *
        ((1 / 2 : ℝ≥0∞) ^ (k + r.sum) * ENNReal.ofReal (Real.exp
          (t * (((r.take b).sum : ℝ) - (r.take a).sum - (b - a : ℕ)))) +
         (1 / 2 : ℝ≥0∞) ^ (k + r.sum) * ENNReal.ofReal (Real.exp
          (-t * (((r.take b).sum : ℝ) - (r.take a).sum - (b - a : ℕ)))))) := by
    apply lenSum_mono
    intro r _
    by_cases h : ε * P < |((r.take b).sum : ℝ) - (r.take a).sum - (b - a : ℕ)|
    · rw [indicator_of_mem (show r ∈ {r : List ℕ |
        ε * P < |((r.take b).sum : ℝ) - (r.take a).sum - (b - a : ℕ)|} from h)]
      have H := ENNReal.ofReal_le_ofReal (exp_two_sided ht h)
      rw [ENNReal.ofReal_one, ENNReal.ofReal_mul (Real.exp_pos _).le,
        ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le] at H
      calc _ = (1 / 2 : ℝ≥0∞) ^ (k + r.sum) * 1 := (mul_one _).symm
        _ ≤ _ := mul_le_mul_right H _
        _ = _ := by dsimp [E]; ring
    · rw [indicator_of_notMem (show r ∉ {r : List ℕ |
        ε * P < |((r.take b).sum : ℝ) - (r.take a).sum - (b - a : ℕ)|} from h)]; exact zero_le
  refine hm.trans ?_
  rw [lenSum_mul_left, lenSum_add]
  have hp := chunk_mgf (t := t) (by linarith) ht8 k a b hab hb
  have hn := chunk_mgf (t := -t) (by linarith) (by linarith) k a b hab hb
  rw [neg_sq] at hn
  refine (mul_le_mul_right (add_le_add hp hn) E).trans ?_
  rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  have he : -(t * (ε * P)) + 3 * t ^ 2 * (b - a : ℕ) ≤ -(t * ε / 2) * P := by
    have h₁ := mul_le_mul_of_nonneg_left hlen (show 0 ≤ 3 * t ^ 2 by positivity)
    have h₂ := mul_le_mul_of_nonneg_left htD (mul_nonneg ht hP)
    nlinarith
  calc _ = 2 * Real.exp (-(t * (ε * P)) + 3 * t ^ 2 * (b - a : ℕ)) := by
        rw [Real.exp_add]; ring
    _ ≤ _ := by gcongr

/-- Union over both endpoints, with no independence assertion for the tilted law. -/
lemma tilted_numerator (hr : S03.E3_3) {D ε P t : ℝ} (hP : 0 ≤ P)
    (ht : 0 ≤ t) (ht8 : t ≤ 1 / 8) (htD : 3 * t * D ≤ ε / 2) (k : ℕ) :
    (∑' r, (badChunks D ε P).indicator (ringMass S03.f k) r) ≤
      ENNReal.ofReal (4 * (k + 1 : ℝ) ^ 2 * Real.exp (-(t * ε / 2) * P)) := by
  let S := (Finset.range (k + 1)).product (Finset.range (k + 1))
  let B : ℕ × ℕ → Set (List ℕ) := fun q =>
    {r | q.1 ≤ q.2 ∧ q.2 ≤ k ∧ (q.2 - q.1 : ℕ) ≤ D * P ∧
      ε * P < |((r.take q.2).sum : ℝ) - (r.take q.1).sum - (q.2 - q.1 : ℕ)|}
  have hb : ∀ q, lenSum k ((B q).indicator
      (fun r => (1 / 2 : ℝ≥0∞) ^ (k + r.sum))) ≤
      ENNReal.ofReal (2 * Real.exp (-(t * ε / 2) * P)) := by
    intro q
    by_cases h : q.1 ≤ q.2 ∧ q.2 ≤ k ∧ (q.2 - q.1 : ℕ) ≤ D * P
    · refine le_trans (lenSum_mono fun r _ => ?_) (chunk_tail h.1 h.2.1 hP ht ht8 htD h.2.2)
      have hs : B q ⊆ {r : List ℕ | ε * P <
          |((r.take q.2).sum : ℝ) - (r.take q.1).sum - (q.2 - q.1 : ℕ)|} := fun _ hr => hr.2.2.2
      exact indicator_le_indicator_of_subset hs (fun _ => zero_le) r
    · have he : B q = ∅ := by ext r; simp only [B, mem_ofPred_eq, mem_empty_iff_false, iff_false]; tauto
      simp [he, lenSum]
  rw [ringMass_sum]
  have hu : lenSum k ((badChunks D ε P).indicator
      (fun r => ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + r.sum) * S03.f r.sum))) ≤
      lenSum k (fun r => 2 * ∑ q ∈ S, (B q).indicator
        (fun r => (1 / 2 : ℝ≥0∞) ^ (k + r.sum)) r) := by
    apply lenSum_mono
    intro r hrlen
    by_cases h : r ∈ badChunks D ε P
    · rw [indicator_of_mem h]
      obtain ⟨a, b, hab, hbr, hlen, hdev⟩ := h
      have hb' : b ≤ k := by omega
      have hmem : (a, b) ∈ S :=
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
      have hB : r ∈ B (a, b) := ⟨hab, hb', hlen, hdev⟩
      calc _ ≤ 2 * (1 / 2 : ℝ≥0∞) ^ (k + r.sum) := weight_le hr _ _
        _ = 2 * (B (a, b)).indicator (fun r => (1 / 2 : ℝ≥0∞) ^ (k + r.sum)) r := by
          rw [indicator_of_mem hB]
        _ ≤ _ := mul_le_mul_right (Finset.single_le_sum
            (f := fun q => (B q).indicator (fun r => (1 / 2 : ℝ≥0∞) ^ (k + r.sum)) r)
            (fun _ _ => zero_le) hmem) _
    · rw [indicator_of_notMem h]; exact zero_le
  refine hu.trans ?_
  rw [lenSum_mul_left, lenSum_finset]
  have hcard : S.card = (k + 1) * (k + 1) := by
    simp only [S, Finset.product_eq_sprod, Finset.card_product, Finset.card_range]
  refine (mul_le_mul_right (Finset.sum_le_card_nsmul _ _ _ (fun q _ => hb q)) 2).trans_eq ?_
  rw [hcard, nsmul_eq_mul, ← ENNReal.ofReal_natCast, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  push_cast
  ring

end CriticalFK.P394
