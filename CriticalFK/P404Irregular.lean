import CriticalFK.P404Nodes

/-! First part of L11.4: irregular boxes, by packing numbers of the leaves. -/
noncomputable section
open scoped BigOperators Classical
namespace CriticalFK.P404
open CriticalFK.S21

def Sep {n : ℕ} (F : Leaves n) (a : ℝ) (S : Finset (Fin n)) : Prop :=
  ∀ e ∈ S, ∀ f ∈ S, e ≠ f → a ≤ |(F.time e : ℝ) - F.time f|

/-- Largest number of leaves with mutual distances at least `a`. -/
def pack {n : ℕ} (F : Leaves n) (a : ℝ) : ℕ :=
  ((Finset.univ : Finset (Finset (Fin n))).filter (Sep F a)).sup Finset.card

theorem le_pack {n : ℕ} (F : Leaves n) {a : ℝ} {S : Finset (Fin n)} (h : Sep F a S) :
    S.card ≤ pack F a := by
  unfold pack
  exact Finset.le_sup (f := Finset.card) (by simpa using h)

theorem exists_pack {n : ℕ} (F : Leaves n) (a : ℝ) : ∃ S, Sep F a S ∧ S.card = pack F a := by
  have hne : ((Finset.univ : Finset (Finset (Fin n))).filter (Sep F a)).Nonempty :=
    ⟨∅, by simp [Sep]⟩
  obtain ⟨S, hS, h⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  exact ⟨S, by simpa using hS, h.symm⟩

theorem pack_le {n : ℕ} (F : Leaves n) (a : ℝ) : pack F a ≤ n := by
  obtain ⟨S, _, h⟩ := exists_pack F a
  rw [← h]; simpa using Finset.card_le_univ S

theorem pack_anti {n : ℕ} (F : Leaves n) {a b : ℝ} (h : a ≤ b) : pack F b ≤ pack F a := by
  obtain ⟨S, h1, h2⟩ := exists_pack F b
  rw [← h2]
  exact le_pack F fun e he f hf hef => h.trans (h1 e he f hf hef)

/-- Insertion: an irregular leaf lets a new point enter a coarse packing. -/
theorem insert_point {n : ℕ} (F : Leaves n) {r δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ r)
    {S : Finset (Fin n)} (hS : Sep F (200 * r) S) (e f : Fin n)
    (h1 : 2 * δ ≤ |(F.time f : ℝ) - F.time e|) (h2 : |(F.time f : ℝ) - F.time e| ≤ 40 * r) :
    ∃ z : Fin n, |(F.time z : ℝ) - F.time e| ≤ 40 * r ∧
      ∀ s ∈ S, δ ≤ |(F.time z : ℝ) - F.time s| := by
  by_cases h : ∃ s₀ ∈ S, |(F.time s₀ : ℝ) - F.time e| < 100 * r
  · obtain ⟨s₀, hs₀, h0⟩ := h
    have far : ∀ z : Fin n, |(F.time z : ℝ) - F.time e| ≤ 40 * r → ∀ s ∈ S, s ≠ s₀ →
        δ ≤ |(F.time z : ℝ) - F.time s| := by
      intro z hz s hs hne
      have h3 := hS s hs s₀ hs₀ hne
      have h4 := abs_sub_le (F.time s : ℝ) (F.time z) (F.time s₀)
      have h5 := abs_sub_le (F.time z : ℝ) (F.time e) (F.time s₀)
      rw [abs_sub_comm (F.time s : ℝ) (F.time z)] at h4
      rw [abs_sub_comm (F.time e : ℝ) (F.time s₀)] at h5
      linarith
    by_cases h3 : δ ≤ |(F.time e : ℝ) - F.time s₀|
    · have hz : |(F.time e : ℝ) - F.time e| ≤ 40 * r := by simp; linarith
      refine ⟨e, hz, fun s hs => ?_⟩
      by_cases hne : s = s₀
      · rw [hne]; exact h3
      · exact far e hz s hs hne
    · refine ⟨f, h2, fun s hs => ?_⟩
      by_cases hne : s = s₀
      · rw [hne]
        have h4 := abs_sub_le (F.time f : ℝ) (F.time s₀) (F.time e)
        rw [abs_sub_comm (F.time s₀ : ℝ) (F.time e)] at h4
        linarith
      · exact far f h2 s hs hne
  · push Not at h
    refine ⟨e, by simp; linarith, fun s hs => ?_⟩
    have := h s hs
    rw [abs_sub_comm] at this
    linarith

theorem mem_irregular {n : ℕ} (F : Leaves n) (s : Scales) (U : ℝ) (j : ℕ) (k : ℤ) :
    k ∈ F.irregularBoxes s U j ↔ ∃ e, j ≤ F.depth e ∧
      ¬ F.Regular (s.r j) s.R j (F.node (s.r j) e) ∧ gridBox (s.r j) U (F.time e) = k := by
  simp [Leaves.irregularBoxes, Leaves.active, and_assoc]

theorem class_bound {n : ℕ} (F : Leaves n) (s : Scales) (hT : 0 < s.T) (hR : 2 ≤ s.R)
    (U : ℝ) (j : ℕ) (c : ℤ) :
    ((F.irregularBoxes s U j).filter fun k => k % 102 = c).card + pack F (200 * s.r j) ≤
      pack F (s.r j / (s.R : ℝ) ^ 4 / 2) := by
  rcases isEmpty_or_nonempty (Fin n) with hn | hn
  · have h0 : F.irregularBoxes s U j = ∅ := by
      ext k
      simp only [mem_irregular, Finset.notMem_empty, iff_false]
      rintro ⟨e, _⟩
      exact hn.elim e
    have h1 : n = 0 := by
      by_contra h
      exact hn.elim ⟨0, Nat.pos_of_ne_zero h⟩
    have := pack_le F (200 * s.r j)
    simp only [h0, Finset.filter_empty, Finset.card_empty]
    omega
  have hr := r_pos hT hR j
  obtain ⟨hρ0, hρ⟩ := small_radius hr hR
  set r := s.r j with hrdef
  set δ := r / (s.R : ℝ) ^ 4 / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hδr : δ ≤ r := by rw [hδ]; linarith
  obtain ⟨S, hS, hcard⟩ := exists_pack F (200 * r)
  have hz : ∀ k ∈ F.irregularBoxes s U j, ∃ z e : Fin n,
      gridBox r U (F.time e) = k ∧ |(F.time z : ℝ) - F.time e| ≤ 40 * r ∧
        ∀ s ∈ S, δ ≤ |(F.time z : ℝ) - F.time s| := by
    intro k hk
    obtain ⟨e, he, hreg, hbox⟩ := (mem_irregular F s U j k).1 hk
    have hc : ¬ F.RegularCenter (s.r j) s.R j e := fun h => hreg ⟨e, rfl, h⟩
    unfold Leaves.RegularCenter at hc
    push Not at hc
    obtain ⟨f, hf1, hf2⟩ := hc he
    obtain ⟨z, hz1, hz2⟩ := insert_point F hδ0 hδr hS e f (by rw [hδ]; linarith) hf2
    exact ⟨z, e, hbox, hz1, hz2⟩
  choose! z e hbox hze hzS using hz
  set K := (F.irregularBoxes s U j).filter fun k => k % 102 = c with hK
  have hsep : ∀ k ∈ K, ∀ l ∈ K, k ≠ l → δ ≤ |(F.time (z k) : ℝ) - F.time (z l)| := by
    have main : ∀ k ∈ K, ∀ l ∈ K, k < l → δ ≤ |(F.time (z k) : ℝ) - F.time (z l)| := by
      intro k hk l hl hkl
      rw [hK, Finset.mem_filter] at hk hl
      have h102 : k + 102 ≤ l := by omega
      have h1 := Int.lt_floor_add_one (((F.time (e k) : ℝ) - U) / r)
      have h2 := Int.floor_le (((F.time (e l) : ℝ) - U) / r)
      have e1 : ⌊((F.time (e k) : ℝ) - U) / r⌋ = k := hbox k hk.1
      have e2 : ⌊((F.time (e l) : ℝ) - U) / r⌋ = l := hbox l hl.1
      rw [e1, div_lt_iff₀ hr] at h1
      rw [e2, le_div_iff₀ hr] at h2
      have h3 : (k : ℝ) + 102 ≤ l := by exact_mod_cast h102
      have h4 := mul_le_mul_of_nonneg_right h3 hr.le
      have h5 := abs_le.1 (hze k hk.1)
      have h6 := abs_le.1 (hze l hl.1)
      rw [abs_sub_comm]
      exact le_trans (by linarith) (le_abs_self _)
    intro k hk l hl hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact main k hk l hl h
    · rw [abs_sub_comm]; exact main l hl k hk h
  have hinj : Set.InjOn z (K : Set ℤ) := by
    intro k hk l hl hkl
    by_contra hne
    have := hsep k hk l hl hne
    rw [hkl] at this
    simp at this
    linarith
  have hdisj : Disjoint (K.image z) S := by
    rw [Finset.disjoint_left]
    intro x hx hxS
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx
    have := hzS k (Finset.mem_filter.1 hk).1 _ hxS
    simp at this
    linarith
  rw [← hcard, ← Finset.card_image_of_injOn hinj, ← Finset.card_union_of_disjoint hdisj]
  refine le_pack F fun x hx y hy hxy => ?_
  rcases Finset.mem_union.1 hx with hx | hx <;> rcases Finset.mem_union.1 hy with hy | hy
  · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hy
    exact hsep k hk l hl fun h => hxy (by rw [h])
  · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx
    exact hzS k (Finset.mem_filter.1 hk).1 _ hy
  · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hy
    rw [abs_sub_comm]
    exact hzS k (Finset.mem_filter.1 hk).1 _ hx
  · exact le_trans (by linarith) (hS x hx y hy hxy)

theorem level_bound {n : ℕ} (F : Leaves n) (s : Scales) (hT : 0 < s.T) (hR : 2 ≤ s.R)
    (U : ℝ) (j : ℕ) :
    ((F.irregularBoxes s U j).card : ℝ) ≤ 102 *
      ((pack F (s.r j / (s.R : ℝ) ^ 4 / 2) : ℝ) - pack F (200 * s.r j)) := by
  have hmap : ∀ k ∈ F.irregularBoxes s U j, k % 102 ∈ Finset.Ico (0 : ℤ) 102 := by
    intro k _; rw [Finset.mem_Ico]; omega
  have h := Finset.card_eq_sum_card_fiberwise hmap
  have h2 : ((F.irregularBoxes s U j).card : ℝ) ≤ ∑ _c ∈ Finset.Ico (0 : ℤ) 102,
      ((pack F (s.r j / (s.R : ℝ) ^ 4 / 2) : ℝ) - pack F (200 * s.r j)) := by
    rw [h, Nat.cast_sum]
    refine Finset.sum_le_sum fun c _ => ?_
    have := class_bound F s hT hR U j c
    rw [le_sub_iff_add_le]
    exact_mod_cast this
  refine h2.trans (le_of_eq ?_)
  rw [Finset.sum_const, Int.card_Ico, nsmul_eq_mul]
  norm_num

theorem telescope (a : ℕ → ℝ) (B : ℝ) (h0 : ∀ i, 0 ≤ a i) (hB : ∀ i, a i ≤ B) (N m : ℕ) :
    ∑ j ∈ Finset.range N, (a (j + m) - a j) ≤ m * B := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h : ∑ j ∈ Finset.range N, (a (j + (m + 1)) - a j) =
        ∑ j ∈ Finset.range N, (a (j + m) - a j) +
          ∑ j ∈ Finset.range N, (a (j + 1 + m) - a (j + m)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show j + (m + 1) = j + 1 + m by ring]; ring
    rw [h, Finset.sum_range_sub (fun j => a (j + m))]
    have := h0 (0 + m); have := hB (N + m)
    push_cast; linarith

/-- The constant is absolute. -/
theorem irregular_le {n : ℕ} (F : Leaves n) (s : Scales) (hT : 0 < s.T) (hR : 2 ≤ s.R)
    (U : ℝ) (N : ℕ) :
    ∑ j ∈ Finset.range N, ((F.irregularBoxes s U j).card : ℝ) ≤ 1326 * n := by
  have h2 : (2 : ℝ) ≤ s.R := by exact_mod_cast hR
  have hR0 : (0 : ℝ) < s.R := by linarith
  set a : ℕ → ℝ := fun j => pack F (s.T * (s.R : ℝ) ^ 8 / (s.R : ℝ) ^ j) with ha
  have hj : ∀ j, ((F.irregularBoxes s U j).card : ℝ) ≤ 102 * (a (j + 13) - a j) := by
    intro j
    refine (level_bound F s hT hR U j).trans ?_
    have hr := r_pos hT hR j
    have h8 : (256 : ℝ) ≤ (s.R : ℝ) ^ 8 := by
      calc (256 : ℝ) = 2 ^ 8 := by norm_num
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) h2 8
    have e1 : s.T * (s.R : ℝ) ^ 8 / (s.R : ℝ) ^ j = s.r j * (s.R : ℝ) ^ 8 := by
      unfold Scales.r; ring
    have e2 : s.T * (s.R : ℝ) ^ 8 / (s.R : ℝ) ^ (j + 13) = s.r j / (s.R : ℝ) ^ 4 / s.R := by
      unfold Scales.r; field_simp; ring
    have h3 : (pack F (s.r j / (s.R : ℝ) ^ 4 / 2) : ℝ) ≤ a (j + 13) := by
      rw [ha]; dsimp only; rw [e2]
      exact_mod_cast pack_anti F (div_le_div_of_nonneg_left (by positivity) (by norm_num) h2)
    have h4 : a j ≤ (pack F (200 * s.r j) : ℝ) := by
      rw [ha]; dsimp only; rw [e1]
      exact Nat.cast_le.2 (pack_anti F (by nlinarith))
    linarith
  calc _ ≤ ∑ j ∈ Finset.range N, 102 * (a (j + 13) - a j) := Finset.sum_le_sum fun j _ => hj j
    _ = 102 * ∑ j ∈ Finset.range N, (a (j + 13) - a j) := by rw [Finset.mul_sum]
    _ ≤ 102 * ((13 : ℕ) * (n : ℝ)) := by
        refine mul_le_mul_of_nonneg_left (telescope a n (fun i => ?_) (fun i => ?_) N 13)
          (by norm_num)
        · exact Nat.cast_nonneg _
        · exact Nat.cast_le.2 (pack_le F _)
    _ = _ := by push_cast; ring

theorem IrregularBound_of : CriticalFK.S21.IrregularBound := by
  intro R hR
  refine ⟨1326, by norm_num, fun n F s U hs hT => ?_⟩
  exact irregular_le F s hT (by omega) U _

end CriticalFK.P404
