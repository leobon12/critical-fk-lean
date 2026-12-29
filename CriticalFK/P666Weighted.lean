import CriticalFK.P666Coverage

noncomputable section
open scoped BigOperators Classical
namespace CriticalFK.P666
open S21

lemma sum_indicator (U : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] (c : ℝ) :
    (∑ j ∈ U, if p j then c else 0) = c * (U.filter p).card := by
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul]
  ring

/-- Pure counting form: coarse levels cost one, all later levels cost at most d. -/
lemma weighted_uncovered (s : Scales) {a bm c d : ℝ} (ha : 1 < a)
    (hab : a < bm) (hb : bm < s.b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hN : 1 ≤ s.N) (hR : 2 ≤ s.R) (K h φ : ℕ) (hK : 0 < K) (hφ : φ < K)
    (failed : Finset ℕ) (u : ℕ → ℝ)
    (hu : ∀ j ≤ s.J, u j ≤ d)
    (hcoarse : ∀ j ≤ s.J, s.g * j ≤ s.N - c → u j ≤ 1) :
    s.g * (∑ j ∈ Finset.range (s.J + 1),
      if coveredAt s a bm K h φ failed j = true then 0 else u j) ≤
    s.N + s.g + d * (((a - 1) + (s.b - bm)) * s.N + c + 2 * s.g) +
      d * (s.g * K + s.g + (3 + h) * (s.b * s.N / K + s.g) +
        failed.card * (s.g * K)) := by
  have hg := g_pos hR
  have hb0 : 0 ≤ s.b := by linarith
  have hN0 : 0 ≤ s.N := by linarith
  let U := Finset.range (s.J + 1)
  let p0 : ℕ → Prop := fun j => s.g * j ≤ s.N - c
  let p1 : ℕ → Prop := fun j => s.N - c ≤ s.g * j ∧ s.g * j ≤ a * s.N
  let p2 : ℕ → Prop := fun j => bm * s.N ≤ s.g * j ∧ s.g * j ≤ s.b * s.N
  let p3 : ℕ → Prop := fun j => a * s.N ≤ s.g * j ∧ s.g * j ≤ bm * s.N ∧
    coveredAt s a bm K h φ failed j = false
  have h0 : s.g * (U.filter p0).card ≤ s.N + s.g := by
    have hh := lattice_card (U.filter p0) hg hN0 (A := 0) (B := s.N) (fun j hj =>
      ⟨by positivity, (Finset.mem_filter.1 hj).2.trans (by linarith)⟩)
    simpa using hh
  have h1 : s.g * (U.filter p1).card ≤ (a - 1) * s.N + c + s.g := by
    have hh := lattice_card (U.filter p1) hg
      (show s.N - c ≤ a * s.N by nlinarith)
      (fun _ hj => (Finset.mem_filter.1 hj).2)
    nlinarith
  have h2 : s.g * (U.filter p2).card ≤ (s.b - bm) * s.N + s.g := by
    have hh := lattice_card (U.filter p2) hg
      (show bm * s.N ≤ s.b * s.N from mul_le_mul_of_nonneg_right hb.le hN0)
      (fun _ hj => (Finset.mem_filter.1 hj).2)
    nlinarith
  have h3 := uncovered_size s hab.le hb.le hN0 hb0 hR K h φ hK hφ failed
  have hpoint : ∀ j ∈ U,
      (if coveredAt s a bm K h φ failed j = true then 0 else u j) ≤
      (if p0 j then 1 else 0) + (if p1 j then d else 0) +
      (if p2 j then d else 0) + (if p3 j then d else 0) := by
    intro j hj
    have hjJ : j ≤ s.J := by simpa [U, Finset.mem_range, Nat.lt_succ_iff] using hj
    have htop : s.g * (j : ℝ) ≤ s.b * s.N := by
      have hh := level_bound hR (mul_nonneg hb0 hN0) (H := 0) (j := j) (by simpa using hjJ)
      simpa only [Nat.cast_zero, zero_mul, add_zero, mul_comm] using hh
    have hz0 : 0 ≤ (if p0 j then 1 else 0 : ℝ) := by split <;> positivity
    have hz1 : 0 ≤ (if p1 j then d else 0) := by split <;> positivity
    have hz2 : 0 ≤ (if p2 j then d else 0) := by split <;> positivity
    have hz3 : 0 ≤ (if p3 j then d else 0) := by split <;> positivity
    by_cases hq : coveredAt s a bm K h φ failed j = true
    · rw [if_pos hq]; linarith
    · rw [if_neg hq]
      have hqf : coveredAt s a bm K h φ failed j = false := Bool.eq_false_iff.2 hq
      by_cases hp0 : p0 j
      · rw [if_pos hp0]; linarith [hcoarse j hjJ hp0]
      · by_cases hp1 : p1 j
        · rw [if_pos hp1]; linarith [hu j hjJ]
        · by_cases hp2 : p2 j
          · rw [if_pos hp2]; linarith [hu j hjJ]
          · have hp3 : p3 j := by
              dsimp only [p0, p1, p2, p3] at hp0 hp1 hp2 ⊢
              have hlo : s.N - c ≤ s.g * j := (lt_of_not_ge hp0).le
              have ha' : a * s.N ≤ s.g * j :=
                (lt_of_not_ge (fun hh => hp1 ⟨hlo, hh⟩)).le
              have hb' : s.g * j ≤ bm * s.N :=
                (lt_of_not_ge (fun hh => hp2 ⟨hh, htop⟩)).le
              exact ⟨ha', hb', hqf⟩
            rw [if_pos hp3]; linarith [hu j hjJ]
  have hs := Finset.sum_le_sum hpoint
  simp only [Finset.sum_add_distrib] at hs
  rw [sum_indicator U p0 1, sum_indicator U p1 d,
    sum_indicator U p2 d, sum_indicator U p3 d, one_mul] at hs
  have hsum := mul_le_mul_of_nonneg_left hs hg.le
  have h1' := mul_le_mul_of_nonneg_left h1 hd
  have h2' := mul_le_mul_of_nonneg_left h2 hd
  have h3' := mul_le_mul_of_nonneg_left h3 hd
  change s.g * (∑ j ∈ U, _) ≤ _
  change s.g * (U.filter p3).card ≤ _ at h3
  change d * (s.g * (U.filter p3).card) ≤ _ at h3'
  nlinarith

/-- Covered levels start no earlier than N minus one stride. -/
lemma weighted_covered (s : Scales) {a bm d : ℝ} (ha : 1 < a)
    (hb : 1 < s.b) (hd : 0 ≤ d) (hN : 1 ≤ s.N) (hR : 2 ≤ s.R)
    (K h φ : ℕ) (failed : Finset ℕ) (u : ℕ → ℝ) (hu : ∀ j ≤ s.J, u j ≤ d) :
    s.g * (∑ j ∈ Finset.range (s.J + 1),
      if coveredAt s a bm K h φ failed j = true then u j else 0) ≤
      d * ((s.b - 1) * s.N + s.g * K + s.g) := by
  have hg := g_pos hR
  have hb0 : 0 ≤ s.b := by linarith
  have hN0 : 0 ≤ s.N := by linarith
  let U := Finset.range (s.J + 1)
  let p : ℕ → Prop := fun j => coveredAt s a bm K h φ failed j = true
  have hcard := lattice_card (U.filter p) hg
    (A := s.N - s.g * K) (B := s.b * s.N) (by
      have : 0 ≤ s.g * K := by positivity
      nlinarith) ?_
  · have hs : (∑ j ∈ U, if p j then u j else 0) ≤ d * (U.filter p).card := by
      rw [← sum_indicator]
      apply Finset.sum_le_sum
      intro j hj
      have hjJ : j ≤ s.J := by simpa [U, Finset.mem_range, Nat.lt_succ_iff] using hj
      split_ifs <;> first | exact hu j hjJ | exact le_rfl
    have hsum := mul_le_mul_of_nonneg_left hs hg.le
    have hcard' := mul_le_mul_of_nonneg_left hcard hd
    change s.g * (∑ j ∈ U, if p j then u j else 0) ≤ _
    nlinarith
  · intro j hj
    obtain ⟨hjU, hjcov⟩ := Finset.mem_filter.1 hj
    have hjJ : j ≤ s.J := by simpa [U, Finset.mem_range, Nat.lt_succ_iff] using hjU
    have htop := level_bound hR (mul_nonneg hb0 hN0) (H := 0) (j := j) (by simpa using hjJ)
    simp only [Nat.cast_zero, zero_mul, add_zero] at htop
    simp only [p, coveredAt, decide_eq_true_eq] at hjcov
    obtain ⟨i, hi, _, hij⟩ := hjcov
    have hilo := (Finset.mem_filter.1 hi).2.1
    have hij' := (Finset.mem_filter.1 hij).2.1
    have hijR : (i : ℝ) - K < j := by exact_mod_cast hij'
    have hmul := mul_lt_mul_of_pos_left hijR hg
    constructor <;> nlinarith

end CriticalFK.P666
