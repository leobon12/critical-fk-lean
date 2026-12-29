import CriticalFK.P666Counting
import CriticalFK.S21StatementsGraph

noncomputable section
open scoped BigOperators Classical
namespace CriticalFK.P666
open S21

lemma probe_card_nat (s : Scales) (a b : ℝ) (K φ : ℕ) (hK : 0 < K) :
    (probeSet s a b K φ).card ≤ s.J / K + 1 := by
  calc _ ≤ (Finset.range (s.J / K + 1)).card := by
        apply Finset.card_le_card_of_injOn (fun i => i / K)
        · intro i hi
          have hi' := (Finset.mem_filter.1 hi).1
          simp only [Finset.mem_range] at hi'
          simp only [Finset.coe_range, Set.mem_Iio]
          exact Nat.lt_succ_of_le (Nat.div_le_div_right (show i ≤ s.J by omega))
        · intro i hi k hk he
          have h1 := (Finset.mem_filter.1 hi).2.2.2
          have h2 := (Finset.mem_filter.1 hk).2.2.2
          have h3 := Nat.div_add_mod i K
          have h4 := Nat.div_add_mod k K
          change i / K = k / K at he
          rw [he] at h3
          omega
    _ = _ := Finset.card_range _

lemma assignedNat_card (K h i : ℕ) : (assignedNat K h i).card ≤ K := by
  have hsub : assignedNat K h i ⊆ Finset.Ioc (i - K) i ∪ {0} := by
    intro j hj
    obtain ⟨hj, h1, h2⟩ := Finset.mem_filter.1 hj
    simp only [Finset.mem_range] at hj
    simp only [Finset.mem_union, Finset.mem_Ioc, Finset.mem_singleton]
    omega
  -- The affine map to the offset in the last K positions also handles i<K.
  calc _ ≤ (Finset.range K).card := by
        apply Finset.card_le_card_of_injOn (fun j => i - j)
        · intro j hj
          obtain ⟨hj, h1, h2⟩ := Finset.mem_filter.1 hj
          simp only [Finset.mem_range] at hj
          simp only [Finset.coe_range, Set.mem_Iio]
          omega
        · intro j hj k hk he
          obtain ⟨hj, h1, h2⟩ := Finset.mem_filter.1 hj
          obtain ⟨hk, h3, h4⟩ := Finset.mem_filter.1 hk
          simp only [Finset.mem_range] at hj hk
          change i - j = i - k at he
          omega
    _ = K := Finset.card_range _

def probeGap (h i : ℕ) : Finset ℕ :=
  (Finset.range (i + 1)).filter fun j : ℕ => (i : ℤ) - 3 - h < j

lemma probeGap_card (h i : ℕ) : (probeGap h i).card ≤ 3 + h := by
  calc _ ≤ (Finset.range (3 + h)).card := by
        apply Finset.card_le_card_of_injOn (fun j => i - j)
        · intro j hj
          obtain ⟨hj, h1⟩ := Finset.mem_filter.1 hj
          simp only [Finset.mem_range] at hj
          simp only [Finset.coe_range, Set.mem_Iio]
          omega
        · intro j hj k hk he
          have hj := (Finset.mem_filter.1 hj).1
          have hk := (Finset.mem_filter.1 hk).1
          simp only [Finset.mem_range] at hj hk
          change i - j = i - k at he
          omega
    _ = 3 + h := Finset.card_range _

/-- Every uncovered interior level is near the upper boundary, a fixed gap,
or an explicitly failed probe. No probability or witness theorem is used. -/
lemma uncovered_subset (s : Scales) {a b : ℝ} (hab : a ≤ b) (hb : b ≤ s.b)
    (hN : 0 ≤ s.N) (hR : 2 ≤ s.R) (K h φ : ℕ) (hK : 0 < K) (hφ : φ < K)
    (failed : Finset ℕ) :
    ((Finset.range (s.J + 1)).filter fun j : ℕ =>
      a * s.N ≤ s.g * j ∧ s.g * j ≤ b * s.N ∧
        coveredAt s a b K h φ failed j = false) ⊆
    ((Finset.range (s.J + 1)).filter fun j : ℕ =>
      b * s.N - s.g * K ≤ s.g * j ∧ s.g * j ≤ b * s.N) ∪
    (probeSet s a b K φ).biUnion (probeGap h) ∪
    failed.biUnion (assignedNat K h) := by
  intro j hj
  obtain ⟨hjJ, hjlo, hjhi, hjbad⟩ := Finset.mem_filter.1 hj
  have hg := g_pos hR
  have hK' : (0 : ℤ) < K := by omega
  let q : ℤ := (j : ℤ) + ((φ : ℤ) - j) % K
  have hrem0 := Int.emod_nonneg ((φ : ℤ) - j) hK'.ne'
  have hremK := Int.emod_lt_of_pos ((φ : ℤ) - j) hK'
  have hq0 : 0 ≤ q := by dsimp [q]; omega
  have hjq : (j : ℤ) ≤ q := by dsimp [q]; omega
  have hqj : q < j + K := by dsimp [q]; omega
  have hmod : q % (K : ℤ) = φ := by
    dsimp [q]
    rw [Int.add_emod_emod, add_sub_cancel]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  by_cases htail : b * s.N - s.g * K ≤ s.g * j
  · exact Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_filter.2 ⟨hjJ, htail, hjhi⟩))
  · have hjq' : j ≤ q.toNat := by omega
    have hqj' : q.toNat < j + K := by omega
    have hqg : s.g * q.toNat ≤ b * s.N := by
      have hqjR : (q.toNat : ℝ) < j + K := by exact_mod_cast hqj'
      nlinarith
    have hqJ : q.toNat ≤ s.J := by
      apply Nat.le_floor
      rw [le_div_iff₀ hg]
      exact (by nlinarith [mul_le_mul_of_nonneg_right hb hN])
    have hqmem : q.toNat ∈ probeSet s a b K φ := by
      refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), ?_, hqg, ?_⟩
      · exact hjlo.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hjq') hg.le)
      · have hm : (q.toNat : ℤ) % K = φ := by
          simpa only [Int.toNat_of_nonneg hq0] using hmod
        exact_mod_cast hm
    by_cases hgap : (q : ℤ) - 3 - h < j
    · apply Finset.mem_union_left
      apply Finset.mem_union_right
      exact Finset.mem_biUnion.2 ⟨q.toNat, hqmem, Finset.mem_filter.2
        ⟨Finset.mem_range.2 (by omega), by omega⟩⟩
    · have hassign : j ∈ assignedNat K h q.toNat := by
        refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), ?_, ?_⟩ <;> omega
      have hfail : q.toNat ∈ failed := by
        by_contra hn
        have : coveredAt s a b K h φ failed j = true := by
          simp only [coveredAt, decide_eq_true_eq]
          exact ⟨q.toNat, hqmem, hn, hassign⟩
        rw [hjbad] at this
        contradiction
      exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨q.toNat, hfail, hassign⟩)

/-- The logarithmic size of all missed interior levels. -/
lemma uncovered_size (s : Scales) {a b : ℝ} (hab : a ≤ b) (hb : b ≤ s.b)
    (hN : 0 ≤ s.N) (hb0 : 0 ≤ s.b) (hR : 2 ≤ s.R)
    (K h φ : ℕ) (hK : 0 < K) (hφ : φ < K) (failed : Finset ℕ) :
    s.g * (((Finset.range (s.J + 1)).filter fun j : ℕ =>
      a * s.N ≤ s.g * j ∧ s.g * j ≤ b * s.N ∧
        coveredAt s a b K h φ failed j = false).card : ℝ) ≤
    s.g * K + s.g + (3 + h) * (s.b * s.N / K + s.g) +
      failed.card * (s.g * K) := by
  have hg := g_pos hR
  have ht := lattice_card ((Finset.range (s.J + 1)).filter fun j : ℕ =>
    b * s.N - s.g * K ≤ s.g * j ∧ s.g * j ≤ b * s.N) hg
    (show b * s.N - s.g * K ≤ b * s.N from sub_le_self _ (by positivity))
    (fun _ hj => (Finset.mem_filter.1 hj).2)
  have hq := probe_card_nat s a b K φ hK
  have hq' : s.g * (probeSet s a b K φ).card ≤ s.b * s.N / K + s.g := by
    have hJ : s.g * (s.J : ℝ) ≤ s.b * s.N := by
      simpa [mul_comm] using level_bound hR (mul_nonneg hb0 hN) (H := 0) (j := s.J) (by omega)
    have hdiv : ((s.J / K : ℕ) : ℝ) ≤ (s.J : ℝ) / K := Nat.cast_div_le
    have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
    have hqR : ((probeSet s a b K φ).card : ℝ) ≤ (s.J / K : ℕ) + 1 := by exact_mod_cast hq
    have hmul := mul_le_mul_of_nonneg_left hdiv hg.le
    have hJ' : s.g * ((s.J : ℝ) / K) ≤ s.b * s.N / K := by
      rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hJ hK0.le
    nlinarith
  have hgaps := Finset.card_biUnion_le_card_mul (probeSet s a b K φ) (probeGap h)
    (3 + h) (fun i _ => probeGap_card h i)
  have hfails := Finset.card_biUnion_le_card_mul failed (assignedNat K h) K
    (fun i _ => assignedNat_card K h i)
  have hcard := (Finset.card_le_card (uncovered_subset s hab hb hN hR K h φ hK hφ failed)).trans
    (Finset.card_union_le _ _)
  have hcard2 := Finset.card_union_le
    ((Finset.range (s.J + 1)).filter fun j : ℕ =>
      b * s.N - s.g * K ≤ s.g * j ∧ s.g * j ≤ b * s.N)
    ((probeSet s a b K φ).biUnion (probeGap h))
  have hc : (((Finset.range (s.J + 1)).filter fun j : ℕ =>
      a * s.N ≤ s.g * j ∧ s.g * j ≤ b * s.N ∧
        coveredAt s a b K h φ failed j = false).card : ℝ) ≤
    (((Finset.range (s.J + 1)).filter fun j : ℕ =>
      b * s.N - s.g * K ≤ s.g * j ∧ s.g * j ≤ b * s.N).card : ℝ) +
      (probeSet s a b K φ).card * (3 + h) + failed.card * K := by
    exact_mod_cast (show _ ≤ _ by omega)
  have hm := mul_le_mul_of_nonneg_left hc hg.le
  have hm2 := mul_le_mul_of_nonneg_left hq' (show (0 : ℝ) ≤ 3 + h by positivity)
  nlinarith

end CriticalFK.P666
