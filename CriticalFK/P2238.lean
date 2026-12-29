import CriticalFK.P2238Run
import CriticalFK.P2130Count

/-! P2238: **`P2133.Gap1`**, slots without a triangle nearby. If no slot within ρ P of the slot n of a side has a triangle of the piece behind it, the whole side has less than
δ P slots (`short`); so there are at most 2 δ P such slots for each piece, and four places for each label. -/
noncomputable section
open Set
open scoped Classical ENNReal
namespace CriticalFK.P2238
open I01 S03 P1856 P2051 P2129 P2133

variable {S : Scene}

/-- **The whole side is short.** -/
theorem short (hF : S.Fit) {δ ρ : ℝ} (hδ : 0 < δ) (hρ : δ < ρ) (hB : Bushy δ S) {k y n v : ℕ} (h : Slot S k y n v)
    (hw : ∀ m c, Behind S c k y m → ¬ |(n : ℝ) - m| ≤ ρ * S.real.scale) : ∀ m v, Slot S k y m v → m < ⌈δ * S.real.scale⌉₊ := by
  intro m v' h'
  by_contra hm
  set L := ⌈δ * S.real.scale⌉₊ with hL
  obtain ⟨a, ha, l, z, hz, R⟩ := reads hF h
  have hn := R.lt h
  have hm' := R.lt h'
  refine hB a ha _ (.inl ⟨l, z, hz, rfl⟩) ?_
  change z.disk.filling ∈ TreeRun L
  rcases Nat.eq_zero_or_pos L with h0 | h0
  · rw [h0]; exact ⟨Nat.zero_le _, 0, by omega, fun r hr => absurd hr (Nat.not_lt_zero r)⟩
  have hP : 0 < δ * S.real.scale := Nat.ceil_pos.1 h0
  have hP0 : 0 < S.real.scale := (mul_pos_iff_of_pos_left hδ).1 hP
  have hL1 : (L : ℝ) < δ * S.real.scale + 1 := Nat.ceil_lt_add_one hP.le
  have down : ∀ j, j ≤ n ∨ j ≤ m → ∃ v, Slot S k y j v := by
    rintro j (hj | hj)
    · exact slot_down hF k y n j v h hj
    · exact slot_down hF k y m j v' h' hj
  -- a stretch of L slots around n
  obtain ⟨i, hi⟩ := R.both.2 (n + 1 - L) L (down _ (by omega))
  refine run_of (i := i) R.fit (by omega) (by omega) fun r hr => ?_
  obtain ⟨j, h1, h2, h3⟩ := hi r hr
  obtain ⟨w, hj⟩ := down j (by omega)
  obtain ⟨t, rfl⟩ := slot_base hF _ _ _ _ hj
  refine ⟨t, h3 _ hj, ?_⟩
  rcases behind_or hF hj with ⟨c, hc⟩ | ⟨y', b', h4⟩
  · refine absurd ?_ (hw j c hc)
    have e1 : (n : ℝ) + 1 ≤ j + L := by exact_mod_cast (show n + 1 ≤ j + L by omega)
    have e2 : (j : ℝ) + 1 ≤ n + L := by exact_mod_cast (show j + 1 ≤ n + L by omega)
    have e3 : δ * S.real.scale ≤ ρ * S.real.scale := mul_le_mul_of_nonneg_right hρ.le hP0.le
    rw [abs_le]; constructor <;> linarith
  · exact R.on _ _ _ h4

/-- Number of pieces, for all blocks of the code. -/
def total (c : FiniteChartCode) : ℕ := (c.groups.map List.length).sum

theorem slot_total {k y b v} (h : Slot S k y b v) : k < total S.code := by
  obtain ⟨i, r, H, -⟩ := num_of_slot h
  have h1 := (List.getElem?_eq_some_iff.1 (show (S.code.groups.getD S.block.val [])[k]? = some i from H.1)).1
  refine h1.trans_le ?_
  rw [List.getD_eq_getElem?_getD] at h1 ⊢
  cases hg : S.code.groups[S.block.val]? with
  | none => simp [hg] at h1
  | some g => exact List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem (List.mem_of_getElem? hg))

/-- **Slots without a triangle nearby.** -/
theorem Gap1_of : CriticalFK.P2133.Gap1 := by
  refine ⟨fun c => 8 * total c, fun S δ ρ hδ hρ hF _ hB => ?_⟩
  set A := {a | (∃ y p, Open S a y p) ∧ Used S a ∧ ¬ Anchored S ρ a} with hA
  set L := ⌈δ * S.real.scale⌉₊ with hL
  have key : ∀ a, ∃ q : ℕ × ℕ × ℕ, a ∈ A → ∃ t, S.flag a = some t ∧ Slot S q.1 q.2.1 q.2.2 (label S t) ∧ q.1 < total S.code ∧ q.2.1 < 2 ∧ q.2.2 < L := fun a => by
    by_cases ha : a ∈ A
    · obtain ⟨-, ⟨t, ht, hs⟩, hn⟩ := ha
      have : ∃ k y n, Slot S k y n (label S t) ∧ ∀ m c, Behind S c k y m → ¬ |(n : ℝ) - m| ≤ ρ * S.real.scale := by
        by_contra hc
        push Not at hc
        exact hn ⟨t, ht, hs, hc⟩
      obtain ⟨k, y, n, h1, h2⟩ := this
      exact ⟨(k,y,n), fun _ => ⟨t, ht, h1, slot_total h1, (slot_lt h1).2, short hF hδ hρ hB h1 h2 _ _ h1⟩⟩
    · exact ⟨(0,0,0), fun h => absurd h ha⟩
  choose f hf using key
  rcases A.eq_empty_or_nonempty with h0 | ⟨a₀, h0⟩
  · rw [h0]; simp
  have hL0 : 0 < L := by obtain ⟨t, -, -, -, -, h⟩ := hf a₀ h0; omega
  have hP : 0 < δ * S.real.scale := Nat.ceil_pos.1 hL0
  let Q : Finset (ℕ × ℕ × ℕ) := Finset.range (total S.code) ×ˢ Finset.range 2 ×ˢ Finset.range L
  have h1 : A.encard ≤ (Q : Set (ℕ × ℕ × ℕ)).encard * 4 := by
    refine P2130.fibre_count f (Finset.finite_toSet _) (fun a ha => ?_) fun q _ => ?_
    · obtain ⟨t, -, -, g1, g2, g3⟩ := hf a ha
      simp only [Q, Finset.coe_product, Finset.coe_range, mem_prod, mem_Iio]
      exact ⟨g1, g2, g3⟩
    · rcases eq_empty_or_nonempty {a ∈ A | f a = q} with h | ⟨a, ha, rfl⟩
      · rw [h]; simp
      obtain ⟨t, -, g1, -⟩ := hf a ha
      have hsub : {a' ∈ A | f a' = f a} ⊆ {a' | S.flag a' = some t} ∪ {a' | S.flag a' = some (seam S.map t)} := by
        rintro a' ⟨ha', e⟩
        obtain ⟨t', g2, g3, -⟩ := hf a' ha'
        rw [e] at g3
        rcases label_cases S (slot_one hF _ _ _ _ _ g1 g3) with rfl | rfl
        · exact .inl g2
        · exact .inr g2
      exact (encard_le_encard hsub).trans ((encard_union_le _ _).trans ((add_le_add (fibre_le hF _) (fibre_le hF _)).trans (by norm_num)))
  have h2 : A.encard ≤ ((8 * total S.code * L : ℕ) : ℕ∞) := by
    refine h1.trans ?_
    rw [encard_coe_eq_coe_finsetCard]
    simp only [Q, Finset.card_product, Finset.card_range]
    exact_mod_cast (by ring_nf; exact le_rfl : total S.code * (2 * L) * 4 ≤ 8 * total S.code * L)
  have h3 : (A.encard : ℝ≥0∞) ≤ ((8 * total S.code * L : ℕ) : ℝ≥0∞) := by exact_mod_cast h2
  refine h3.trans ?_
  rw [← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one hP.le).le (Nat.cast_nonneg _)

end CriticalFK.P2238
#print axioms CriticalFK.P2238.Gap1_of
