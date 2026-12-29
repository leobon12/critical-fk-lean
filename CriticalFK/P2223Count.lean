import CriticalFK.P2223Defs
import CriticalFK.P1648Read
import CriticalFK.P1648Source
import CriticalFK.P1681Count
import CriticalFK.P1343Ring

/-! P2223, part 2, one size: the bases of a slice of a ring and their numbers in its two interfaces. Outer bases have exactly their number in the slice; for the inner ones the number is off by the imbalance of the ring (`fits_inner`). -/
set_option autoImplicit false
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2223
open I01 S03 P965 P1648
open P1646 (Ring Ranks)

section ring
variable {n : ℕ+} {M : ST1.Decorated n} {r : RingPanel M} {rev : Bool} {k l : ℕ} {f g : ℕ → ℕ} {lo hi m : ℕ}

theorem outer_at (H : Ring r rev k l f g) (h2 : hi ≤ k) (hm : m < hi - lo) :
    (r.interface lo hi true)[m]? = some (f ((if rev then k - hi else lo) + m), m) ∧ ∃ i, r.label i = some (f ((if rev then k - hi else lo) + m)) ∧ r.baseIndex i = if rev then hi - 1 - m else lo + m := by
  constructor
  · rw [interface_zip, H.outer (by omega) h2, List.getElem?_zipIdx]
    cases rev <;> simp [hm]
  · obtain ⟨R, S, hR, -, hb, -, -, hf, -⟩ := H.ex
    obtain ⟨i, i1, i2⟩ := hR.surj ((if rev then k - hi else lo) + m) (by split_ifs <;> omega)
    refine ⟨i, by rw [hf i i1, i2], ?_⟩
    rw [hb i i1, i2]
    split_ifs <;> omega

theorem outer_length (H : Ring r rev k l f g) (h1 : lo ≤ hi) (h2 : hi ≤ k) : (r.interface lo hi true).length = hi - lo := by
  have h := congrArg List.length (H.outer h1 h2)
  rw [List.length_map, List.length_map] at h
  rw [h]; split_ifs <;> simp

theorem below_le (H : Ring r rev k l f g) (h0 : 0 < k) (h2 : hi ≤ k) : innerBefore r hi ≤ l := by
  rw [← H.before_all h0]; exact inner_mono r h2

theorem inner_length' (H : Ring r rev k l f g) (h0 : 0 < k) (h1 : lo ≤ hi) (h2 : hi ≤ k) : (r.interface lo hi false).length = innerBefore r hi - innerBefore r lo := by
  have h := congrArg List.length (H.inner lo hi)
  have := below_le H h0 h2
  have := inner_mono r h1
  rw [List.length_map] at h
  rw [h]; split_ifs <;> simp only [List.length_map, List.length_range']
  omega

theorem inner_at (H : Ring r rev k l f g) (h0 : 0 < k) (h1 : lo ≤ hi) (h2 : hi ≤ k) (hm : m < innerBefore r hi - innerBefore r lo) :
    ∃ v i, (r.interface lo hi false)[m]? = some (v, m) ∧ r.label i = some v ∧ r.baseIndex i < k ∧
      if rev then innerBefore r (r.baseIndex i) + m < innerBefore r hi ∧ innerBefore r hi ≤ innerBefore r (r.baseIndex i + 1) + m
      else innerBefore r (r.baseIndex i) ≤ innerBefore r lo + m ∧ innerBefore r lo + m < innerBefore r (r.baseIndex i + 1) := by
  have a1 := below_le H h0 h2
  have a2 := inner_mono r h1
  obtain ⟨R, S, -, hS, -, hmo, hk, -, hg⟩ := H.ex
  obtain ⟨i, i1, i2⟩ := hS.surj ((if rev then l - innerBefore r hi else innerBefore r lo) + m) (by split_ifs <;> omega)
  refine ⟨_, i, ?_, hg i i1, hk i h0, ?_⟩
  · rw [i2, interface_zip, H.inner lo hi, List.getElem?_zipIdx]
    cases rev
    · simp [hm]
    · have : m < l - innerBefore r lo - (l - innerBefore r hi) := by omega
      simp [this]
  · have b1 := below_le H h0 (hk i h0).le
    have b2 := below_le H h0 (hk i h0)
    cases rev with
    | false =>
      have key (o : ℕ) := hS.first (Q := fun i => r.baseIndex i < o) fun i j _ _ hij h => lt_of_le_of_lt (by simpa using hmo i j hij) h
      simp only [← P1646.before_eq] at key
      have c1 := ((key (r.baseIndex i)).2 i i1).not.1 (lt_irrefl _)
      have c2 := ((key (r.baseIndex i + 1)).2 i i1).1 (Nat.lt_succ_self _)
      simp only [Bool.false_eq_true, ite_false] at i2 ⊢
      omega
    | true =>
      have key (o : ℕ) := hS.last (Q := fun i => r.baseIndex i < o) fun i j _ _ hij h => lt_of_le_of_lt (by simpa using hmo i j hij) h
      simp only [← P1646.before_eq] at key
      have c1 := ((key (r.baseIndex i)).2 i i1).not.1 (lt_irrefl _)
      have c2 := ((key (r.baseIndex i + 1)).2 i i1).1 (Nat.lt_succ_self _)
      simp only [ite_true] at i2 ⊢
      omega

end ring

section sized
variable {x : PalmSample} {r : RingPanel (ST1.representative x.2.1.1.1)} {rev : Bool} {k l : ℕ} {f g : ℕ → ℕ} {lo hi : ℕ} {E e : ℝ}

/-- Every label of the ring has its edge over its base. -/
def Over (x : PalmSample) (r : RingPanel (ST1.representative x.2.1.1.1)) : Prop := ∀ i v, r.label i = some v → edge x v ⊆ r.slice (r.baseIndex i) (r.baseIndex i + 1) ∧ (edge x v).Nonempty

theorem edge_some {v : ℕ} (h : ∃ s : TutteSide (ST1.representative x.2.1.1.1), sideNumber s = v) : (edge x v).Nonempty := by
  obtain ⟨s, hs⟩ := h
  exact ⟨sideOrigin _ s, mem_iUnion₂.2 ⟨s, hs, P506.sideOrigin_mem_trace _ _⟩⟩

theorem edge_in {v : ℕ} {A} (h : P1312.Lies (ST1.representative x.2.1.1.1) A v) : edge x v ⊆ A := iUnion₂_subset fun s hs => h s hs

/-- **The outer side**, also without some slots of number 0. -/
theorem fits_outer (H : Ring r rev k l f g) (hO : Over x r) (h1 : lo + 2 ≤ hi) (h2 : hi ≤ k) (hE : 1 ≤ E) {p : ℕ × ℕ → Bool} (hp : ∀ m, m < hi - lo → 1 ≤ m → p (f ((if rev then k - hi else lo) + m), m) = true) :
    Row x r (!rev) lo hi E ((r.interface lo hi true).filter p) := by
  have len := outer_length H (by omega : lo ≤ hi) h2
  refine ⟨fun a ha => ?_, fun m hm => ?_, ?_⟩
  · obtain ⟨m, hm⟩ := List.mem_iff_getElem?.1 (List.mem_filter.1 ha).1
    have hl : m < hi - lo := len ▸ (List.getElem?_eq_some_iff.1 hm).1
    obtain ⟨q1, i, q2, q3⟩ := outer_at H h2 hl
    cases Option.some.inj (hm.symm.trans q1)
    refine ⟨r.baseIndex i, ?_, hO i _ q2⟩
    rw [q3]
    cases rev <;> simp only [place, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_false, ite_true]
    · push_cast; rw [show (lo : ℝ) + m - lo - m = 0 by ring, abs_zero]; linarith
    · have : ((hi - 1 - m : ℕ) : ℝ) = hi - 1 - m := by rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
      rw [this, show (hi : ℝ) - (hi - 1 - m) - m = 1 by ring, abs_one]; exact hE
  · have hl : max m 1 < hi - lo := by omega
    refine ⟨_, List.mem_filter.2 ⟨List.mem_of_getElem? (outer_at H h2 hl).1, hp _ hl (le_max_right _ _)⟩, ?_⟩
    dsimp only
    rcases Nat.eq_zero_or_pos m with rfl | h0
    · simpa using hE
    · rw [max_eq_left (Nat.succ_le_of_lt h0), sub_self, abs_zero]; linarith
  · have g1 : ((r.interface lo hi true).filter p).length ≤ hi - lo := len ▸ List.length_filter_le _ _
    have g2 : hi - lo ≤ ((r.interface lo hi true).filter p).length + 1 := by
      have all : ∀ a ∈ (r.interface lo hi true).drop 1, p a = true := fun a ha => by
        obtain ⟨m, hm⟩ := List.mem_iff_getElem?.1 ha
        rw [List.getElem?_drop] at hm
        have hl : 1 + m < hi - lo := len ▸ (List.getElem?_eq_some_iff.1 hm).1
        rw [(outer_at H h2 hl).1] at hm
        cases Option.some.inj hm
        exact hp _ hl (Nat.le_add_right _ _)
      have h3 := ((List.drop_sublist 1 (r.interface lo hi true)).filter p).length_le
      rw [List.filter_eq_self.2 all, List.length_drop, len] at h3
      omega
    have g1' : (((r.interface lo hi true).filter p).length : ℝ) ≤ (hi - lo : ℕ) := by exact_mod_cast g1
    have g2' : ((hi - lo : ℕ) : ℝ) ≤ ((r.interface lo hi true).filter p).length + 1 := by exact_mod_cast g2
    rw [abs_le]; constructor <;> linarith

/-- **The inner side.** -/
theorem fits_inner (H : Ring r rev k l f g) (hO : Over x r) (h1 : lo ≤ hi) (h2 : hi ≤ k) (hb : ∀ o ≤ k, |(innerBefore r o : ℝ) - o| ≤ e) (hw : 2 * e < (hi : ℝ) - lo) (hE : 2 * e + 2 ≤ E) :
    Row x r (!rev) lo hi E (r.interface lo hi false) := by
  have e0 : 0 ≤ e := (abs_nonneg _).trans (hb 0 (Nat.zero_le _))
  have hlt : lo < hi := by
    have : (lo : ℝ) < hi := by linarith
    exact_mod_cast this
  have h0 : 0 < k := by omega
  have b1 := abs_le.1 (hb lo (by omega))
  have b2 := abs_le.1 (hb hi h2)
  have mono := inner_mono r h1
  have len := inner_length' H h0 h1 h2
  have len' : ((r.interface lo hi false).length : ℝ) = innerBefore r hi - innerBefore r lo := by rw [len, Nat.cast_sub mono]
  have dif : ((hi - lo : ℕ) : ℝ) = hi - lo := Nat.cast_sub h1
  refine ⟨fun a ha => ?_, fun m hm => ?_, ?_⟩
  · obtain ⟨m, hm⟩ := List.mem_iff_getElem?.1 ha
    have hl : m < innerBefore r hi - innerBefore r lo := len ▸ (List.getElem?_eq_some_iff.1 hm).1
    obtain ⟨v, i, q1, q2, q3, q4⟩ := inner_at H h0 h1 h2 hl
    cases Option.some.inj (hm.symm.trans q1)
    refine ⟨r.baseIndex i, ?_, hO i _ q2⟩
    have c1 := abs_le.1 (hb _ q3.le)
    have c2 := abs_le.1 (hb _ q3)
    push_cast at c2
    dsimp only
    cases rev <;> simp only [place, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_false, ite_true] at q4 ⊢
    · obtain ⟨q4, q5⟩ := q4
      have q4 : (innerBefore r (r.baseIndex i) : ℝ) ≤ innerBefore r lo + m := by exact_mod_cast q4
      have q5 : (innerBefore r lo : ℝ) + m < innerBefore r (r.baseIndex i + 1) := by exact_mod_cast q5
      rw [abs_le]; constructor <;> linarith [c1.1, c1.2, c2.1, c2.2, b1.1, b1.2]
    · obtain ⟨q4, q5⟩ := q4
      have q4 : (innerBefore r (r.baseIndex i) : ℝ) + m < innerBefore r hi := by exact_mod_cast q4
      have q5 : (innerBefore r hi : ℝ) ≤ innerBefore r (r.baseIndex i + 1) + m := by exact_mod_cast q5
      rw [abs_le]; constructor <;> linarith [c1.1, c1.2, c2.1, c2.2, b2.1, b2.2]
  · have hpos : 0 < innerBefore r hi - innerBefore r lo := by
      have : (innerBefore r lo : ℝ) < innerBefore r hi := by linarith [b1.2, b2.1]
      have : innerBefore r lo < innerBefore r hi := by exact_mod_cast this
      omega
    obtain ⟨v, i, q1, -⟩ := inner_at H h0 h1 h2 (m := min m (innerBefore r hi - innerBefore r lo - 1)) (by omega)
    refine ⟨_, List.mem_of_getElem? q1, ?_⟩
    dsimp only
    rcases le_total m (innerBefore r hi - innerBefore r lo - 1) with h | h
    · rw [min_eq_left h, sub_self, abs_zero]; linarith
    · rw [min_eq_right h]
      have k1 : ((innerBefore r hi - innerBefore r lo - 1 : ℕ) : ℝ) = innerBefore r hi - innerBefore r lo - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_sub mono]; simp
      have k2 : ((innerBefore r hi - innerBefore r lo - 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast h
      have k3 : (m : ℝ) + lo + 1 ≤ hi := by exact_mod_cast hm
      rw [k1] at k2 ⊢
      rw [abs_le]; constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]
  · rw [len', dif, abs_le]; constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]

/-- Every outer number has a base, so its part of the ring is not empty. -/
theorem slices_some (H : Ring r rev k l f g) (hO : Over x r) {o : ℕ} (ho : o < k) : (r.slice o (o + 1)).Nonempty := by
  obtain ⟨-, i, q1, q2⟩ := outer_at H (lo := o) (hi := o + 1) (m := 0) ho (by omega)
  obtain ⟨q3, q4⟩ := hO i _ q1
  have : r.baseIndex i = o := by rw [q2]; split_ifs <;> omega
  rw [this] at q3
  exact q4.mono q3

end sized
end CriticalFK.P2223
#print axioms CriticalFK.P2223.fits_outer
#print axioms CriticalFK.P2223.fits_inner
#print axioms CriticalFK.P2223.slices_some
