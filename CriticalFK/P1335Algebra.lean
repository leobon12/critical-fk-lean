import CriticalFK.P1335Defs

/-! P1335: a sum of differences of ring readings: coefficients of the neutral marks, and what is left without them. -/
noncomputable section
open Set
open scoped Classical BigOperators
namespace CriticalFK.P1335
open I01

/-- The number of the neutral mark of a cut. -/
def markOf : MosaicTime → Option ℕ
  | .mark _ _ k => some k
  | _ => none

/-- Coefficient of the neutral mark number `k`. -/
def beta {ι : Type*} [Fintype ι] (g : ι → ℤ) (T U : ι → MosaicTime) (k : ℕ) : ℤ :=
  ∑ i, g i * ((if markOf (U i) = some k then 1 else 0) - (if markOf (T i) = some k then 1 else 0))

variable {ι : Type*} [Fintype ι] {g : ι → ℤ} {T U : ι → MosaicTime} {W : ι → MosaicTime → ℤ}

/-- One mark in front, the rest does not see it. -/
theorem sum_one (k : ℕ) (w : ℤ) (hT : ∀ i, markOf (T i) = some k → W i (T i) = w) (hU : ∀ i, markOf (U i) = some k → W i (U i) = w) :
    ∑ i, g i * (W i (U i) - W i (T i)) = beta g T U k * w +
      ∑ i, g i * ((if markOf (U i) = some k then 0 else W i (U i)) - (if markOf (T i) = some k then 0 else W i (T i))) := by
  unfold beta
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h1 : markOf (U i) = some k <;> by_cases h2 : markOf (T i) = some k <;>
    simp only [h1, h2, ite_true, ite_false] <;> (try rw [hU i h1]) <;> (try rw [hT i h2]) <;> ring

/-- **Only whole rings are left** when every mark has coefficient zero. -/
theorem sum_whole (h0 : ∀ k, beta g T U k = 0) (hT : ∀ i, T i = .start ∨ (markOf (T i)).isSome)
    (hU : ∀ i, U i = .stop ∨ (markOf (U i)).isSome) (hs : ∀ i, W i .start = 0) (w : ℕ → ℤ)
    (hwT : ∀ i k, markOf (T i) = some k → W i (T i) = w k) (hwU : ∀ i k, markOf (U i) = some k → W i (U i) = w k) :
    ∑ i, g i * (W i (U i) - W i (T i)) = ∑ i, if U i = .stop then g i * W i .stop else 0 := by
  let K : Finset ℕ := (Finset.univ.biUnion fun i => (markOf (T i)).toFinset) ∪ Finset.univ.biUnion fun i => (markOf (U i)).toFinset
  have hKT : ∀ i k, markOf (T i) = some k → k ∈ K := fun i k h =>
    Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, by simp [h]⟩)
  have hKU : ∀ i k, markOf (U i) = some k → k ∈ K := fun i k h =>
    Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, by simp [h]⟩)
  have h1 : ∑ k ∈ K, beta g T U k * w k = 0 := Finset.sum_eq_zero fun k _ => by rw [h0, zero_mul]
  have pick : ∀ (o : Option ℕ), (∀ k, o = some k → k ∈ K) →
      ∑ k ∈ K, (if o = some k then w k else 0) = (o.map w).getD 0 := by
    intro o ho
    cases o with
    | none => simp
    | some a => simp [ho a rfl]
  have h2 : ∑ k ∈ K, beta g T U k * w k = ∑ i, g i * (((markOf (U i)).map w).getD 0 - ((markOf (T i)).map w).getD 0) := by
    unfold beta
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← pick _ (hKU i), ← pick _ (hKT i), ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> ring
  have h3 : ∑ i, g i * (W i (U i) - W i (T i)) = ∑ i, g i * (W i (U i) - W i (T i)) -
      ∑ i, g i * (((markOf (U i)).map w).getD 0 - ((markOf (T i)).map w).getD 0) := by rw [← h2, h1, sub_zero]
  rw [h3, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have eT : W i (T i) = ((markOf (T i)).map w).getD 0 := by
    rcases hT i with h | h
    · rw [h, hs]; rfl
    · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 h
      rw [hwT i k hk, hk]; rfl
  rcases hU i with h | h
  · have e : markOf MosaicTime.stop = none := rfl
    rw [eT, if_pos h, h, e, Option.map_none, Option.getD_none]; ring
  · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 h
    have hne : U i ≠ .stop := fun h' => by rw [h'] at hk; cases hk
    rw [eT, if_neg hne, hwU i k hk, hk, Option.map_some, Option.getD_some]; ring

/-- **A whole ring is left.** `R i i'`: the slices `i`, `i'` lie on one ring, `a i < b i` are their ends. Slices on one ring are disjoint. -/
theorem exists_stop (h0 : ∀ k, beta g T U k = 0) (hg : g ≠ 0) (hU : ∀ i, U i = .stop ∨ (markOf (U i)).isSome) (a b : ι → ℕ)
    (hab : ∀ i, a i < b i) (R : ι → ι → Prop) (hR : ∀ i, R i i) (hRs : ∀ i j l, R i j → R i l → R j l)
    (hd : ∀ i j, i ≠ j → R i j → b i ≤ a j ∨ b j ≤ a i)
    (hU' : ∀ i j k, markOf (U i) = some k → markOf (U j) = some k → R i j ∧ b i = b j)
    (hT' : ∀ i j k, markOf (U i) = some k → markOf (T j) = some k → R i j ∧ b i = a j) :
    ∃ i, g i ≠ 0 ∧ U i = .stop := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hg
  obtain ⟨i, hi, hmax⟩ := (Finset.univ.filter fun i => g i ≠ 0 ∧ R i₀ i).exists_max_image b
    ⟨i₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi₀, hR _⟩⟩
  obtain ⟨-, hgi, hRi⟩ := Finset.mem_filter.1 hi
  refine ⟨i, hgi, ?_⟩
  rcases hU i with h | h
  · exact h
  exfalso
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 h
  have h1 := h0 k
  unfold beta at h1
  rw [Finset.sum_eq_single i] at h1
  · rw [if_pos hk, if_neg fun h2 => (hab i).ne' (hT' i i k hk h2).2] at h1
    simp only [sub_zero, mul_one] at h1
    exact hgi h1
  · intro j _ hj
    have e1 : markOf (U j) ≠ some k := fun h2 => by
      obtain ⟨h3, h4⟩ := hU' i j k hk h2
      have := hab i; have := hab j
      rcases hd i j hj.symm h3 with h5 | h5 <;> omega
    rw [if_neg e1]
    by_cases h2 : markOf (T j) = some k
    · obtain ⟨h3, h4⟩ := hT' i j k hk h2
      by_cases hgj : g j = 0
      · rw [hgj, zero_mul]
      · have h5 := hmax j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hgj, hRs i i₀ j (hRs i₀ i i₀ hRi (hR _)) h3⟩)
        have := hab j; omega
    · rw [if_neg h2]; simp
  · exact fun h => absurd (Finset.mem_univ _) h

end CriticalFK.P1335
