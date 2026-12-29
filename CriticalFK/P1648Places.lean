import CriticalFK.P1647Track

/-! P1648: labels of a ring slice on a rim, and the slots of a state read from its boundary. Finite. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1648
open I01 S08 P965 P1647

def sg : F14.Side → ℤ
  | .left => -1
  | .right => 1

variable {k : ℕ+}

theorem mem_zip {S : List (ℕ × ℕ)} {L : List ℕ} (hS : S = L.zipIdx) {v e : ℕ} : (v, e) ∈ S ↔ L[e]? = some v := by
  rw [hS, List.mem_zipIdx_iff_getElem?]

/-- What a list of the shape `range'.map` has at a place. -/
theorem get_range {f : ℕ → ℕ} {u n e v : ℕ} : ((List.range' u n).map f)[e]? = some v ↔ e < n ∧ f (u + e) = v := by
  rw [List.getElem?_map]
  by_cases h : e < n
  · rw [List.getElem?_range' h]; simp [h]
  · rw [List.getElem?_eq_none (by simpa using h)]; simp [h]

theorem getD_iff {B : List ℕ} (hB : B.Nodup) {k r v : ℕ} (hr : r < B.length) (hk : B[k]? = some v) : B[r]?.getD 0 = v ↔ r = k := by
  obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 hk
  rw [List.getElem?_eq_getElem hr, Option.getD_some, ← h2, hB.getElem_inj_iff]

/-- Read forwards. -/
theorem fwd_rel {S : List (ℕ × ℕ)} {B : List ℕ} (hB : B.Nodup) {lo hi : ℕ} (hh : hi ≤ B.length) (hS : S = (arc B id lo hi).zipIdx) (k d : ℤ) :
    Rel B S k d ↔ (lo : ℤ) ≤ k ∧ k < hi ∧ d = -(lo : ℤ) + 1 * k := by
  constructor
  · rintro ⟨p, v, e, rfl, rfl, h1, h2⟩
    obtain ⟨h3, h4⟩ := get_range.1 ((mem_zip hS).1 h2)
    have := (getD_iff hB (by simp only [id]; omega) h1).1 h4
    simp only [id] at this
    omega
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨p, rfl⟩ := Int.eq_ofNat_of_zero_le ((Int.natCast_nonneg _).trans h1)
    have hp : p < B.length := by omega
    have h4 := List.getElem?_eq_getElem hp
    exact ⟨p, _, p - lo, rfl, by omega, h4, (mem_zip hS).2 (get_range.2 ⟨by omega, (getD_iff hB (by simp only [id]; omega) h4).2 (by simp only [id]; omega)⟩)⟩

/-- Read backwards from the slot 0. -/
theorem back_rel {S : List (ℕ × ℕ)} {B : List ℕ} (hB : B.Nodup) {N u w : ℕ} (hN : B.length = N) (hw : w ≤ N)
    (hS : S = (arc B (fun r => (N - r) % N) u w).zipIdx) (k d : ℤ) :
    Rel B S k d ↔ ((N : ℤ) - w + 1 ≤ k ∧ k < min (N : ℤ) (N - u + 1) ∧ d = N - u + -1 * k) ∨
      (max 0 (u : ℤ) ≤ k ∧ k < min 1 (w : ℤ) ∧ d = 0 + -1 * k) := by
  have md : ∀ r, r < N → (N - r) % N = if r = 0 then 0 else N - r := fun r hr => by
    split_ifs with h
    · rw [h, Nat.sub_zero, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  constructor
  · rintro ⟨p, v, e, rfl, rfl, h1, h2⟩
    obtain ⟨h3, h4⟩ := get_range.1 ((mem_zip hS).1 h2)
    have h5 := (getD_iff hB (by rw [hN]; exact Nat.mod_lt _ (by omega)) h1).1 h4
    have h5 : (N - (u + e)) % N = p := h5
    rw [md _ (by omega)] at h5
    split_ifs at h5 with h6
    · right; omega
    · left; omega
  · intro H
    have hk : 0 ≤ k ∧ k < N := by omega
    obtain ⟨p, rfl⟩ := Int.eq_ofNat_of_zero_le hk.1
    have hp : p < B.length := by omega
    have h4 := List.getElem?_eq_getElem hp
    have hb : ∀ r, (N - r) % N < B.length := fun r => by rw [hN]; exact Nat.mod_lt _ (by omega)
    rcases H with H | H
    · refine ⟨p, _, N - u - p, rfl, by omega, h4, (mem_zip hS).2 (get_range.2 ⟨by omega, (getD_iff hB (hb _) h4).2 ?_⟩)⟩
      rw [md _ (by omega), if_neg (by omega)]; omega
    · refine ⟨p, _, 0, rfl, by omega, h4, (mem_zip hS).2 (get_range.2 ⟨by omega, (getD_iff hB (hb _) h4).2 ?_⟩)⟩
      rw [md _ (by omega), if_pos (by omega)]; omega

/-- The outer side of a slice on the boundary of the survivor. -/
theorem outer_rel {S : List (ℕ × ℕ)} {B : List ℕ} (hB : B.Nodup) {r0 a n : ℕ} (h0 : r0 ∉ B) (hN : a + n ≤ B.length + 1)
    (hS : S = (((List.range' a n).map fun r => if r = 0 then r0 else B[r - 1]?.getD 0).zipIdx).filter fun q => q.1 ∈ B) (k d : ℤ) :
    Rel B S k d ↔ max (a : ℤ) 1 - 1 ≤ k ∧ k < (a : ℤ) + n - 1 ∧ d = 1 - (a : ℤ) + 1 * k := by
  have hm : ∀ v e, (v, e) ∈ S ↔ (e < n ∧ (if a + e = 0 then r0 else B[a + e - 1]?.getD 0) = v) ∧ v ∈ B := fun v e => by
    rw [hS, List.mem_filter, List.mem_zipIdx_iff_getElem?, get_range]; simp
  constructor
  · rintro ⟨p, v, e, rfl, rfl, h1, h2⟩
    obtain ⟨⟨h3, h4⟩, h5⟩ := (hm _ _).1 h2
    split_ifs at h4 with h6
    · exact (h0 (h4 ▸ h5)).elim
    · have := (getD_iff hB (by omega) h1).1 h4
      omega
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨p, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ k by omega)
    have hp : p < B.length := by omega
    have h4 := List.getElem?_eq_getElem hp
    refine ⟨p, _, p + 1 - a, rfl, by omega, h4, (hm _ _).2 ⟨⟨by omega, ?_⟩, List.getElem_mem hp⟩⟩
    rw [if_neg (by omega)]
    exact (getD_iff hB (by omega) h4).2 (by omega)

/-- **Slots of a state on its boundary**, counted from the active slot. -/
theorem slot_place {M : ST1.Decorated k} {w : PeelState M} (hw : w.Valid) {α : ℕ} (hα : w.disk.boundary[α]? = some w.frame.active) :
    w.disk.boundary.length = w.frame.left.length + w.frame.right.length + 2 ∧
    (∀ (s : F14.Side) (i v : ℕ), (w.frame.sideList s)[i]? = some v → ∃ p : ℕ, w.disk.boundary[p]? = some v ∧
      ((p : ℤ) = α - sg s * ((w.frame.sideList s).length - i) ∨ (p : ℤ) = α - sg s * ((w.frame.sideList s).length - i) + w.disk.boundary.length ∨
        (p : ℤ) = α - sg s * ((w.frame.sideList s).length - i) - w.disk.boundary.length)) ∧
    ∃ p : ℕ, w.disk.boundary[p]? = some w.frame.target ∧ ((p : ℤ) = α + w.frame.left.length + 1 ∨ (p : ℤ) = α + w.frame.left.length + 1 - w.disk.boundary.length) := by
  obtain ⟨hi, hf, i, hr⟩ := hw
  have hnd := P656.boundary_nodup w.disk hi
  generalize w.disk.boundary = B at *
  have hL : B.length = w.frame.left.length + w.frame.right.length + 2 := by
    have := congrArg List.length hr
    simp only [SlotFrame.slots, List.length_reverse, List.length_cons, List.length_append, List.length_rotate, List.length_nil] at this
    omega
  have hE : w.frame.slots.reverse = w.frame.right ++ w.frame.active :: (w.frame.left.reverse ++ [w.frame.target]) := by
    simp [SlotFrame.slots]
  have get : ∀ t v, w.frame.slots.reverse[t]? = some v → t < B.length ∧ B[(t + i) % B.length]? = some v := fun t v h => by
    have h1 := (List.getElem?_eq_some_iff.1 h).1
    rw [hr, List.length_rotate] at h1
    rw [hr, List.getElem?_rotate h1] at h
    exact ⟨h1, h⟩
  have ha := (get w.frame.right.length w.frame.active (by rw [hE]; simp)).2
  have hαL := (List.getElem?_eq_some_iff.1 hα).1
  have e : α = (w.frame.right.length + i) % B.length :=
    (List.Nodup.getElem?_inj hαL hnd).1 (hα.trans ha.symm)
  have key : ∀ t, t < B.length → ∃ c : ℤ, (c = 0 ∨ c = 1 ∨ c = -1) ∧ (((t + i) % B.length : ℕ) : ℤ) = α + (t - w.frame.right.length) + c * B.length := by
    intro t ht
    have h1 := Nat.div_add_mod (t + i) B.length
    have h2 := Nat.div_add_mod (w.frame.right.length + i) B.length
    have h3 := Nat.mod_lt (t + i) (show 0 < B.length by omega)
    rw [← e] at h2
    generalize (t + i) % B.length = p at *
    generalize (t + i) / B.length = q1 at *
    generalize (w.frame.right.length + i) / B.length = q2 at *
    refine ⟨(q2 : ℤ) - q1, ?_, by push_cast [← @Nat.cast_inj ℤ] at h1 h2; linarith⟩
    zify at h1 h2 h3 ht hαL hL
    have h4 : ((q2 : ℤ) - q1) * B.length = p - α - (t - w.frame.right.length) := by linarith
    have h5 : ((q2 : ℤ) - q1) < 2 := by
      by_contra h
      have : 2 * (B.length : ℤ) ≤ ((q2 : ℤ) - q1) * B.length := mul_le_mul_of_nonneg_right (not_lt.1 h) (by omega)
      omega
    have h6 : -2 < ((q2 : ℤ) - q1) := by
      by_contra h
      have : ((q2 : ℤ) - q1) * B.length ≤ -2 * (B.length : ℤ) := mul_le_mul_of_nonneg_right (not_lt.1 h) (by omega)
      omega
    omega
  refine ⟨hL, fun s j v hv => ?_, ?_⟩
  · have hj := (List.getElem?_eq_some_iff.1 hv).1
    cases s with
    | left =>
      simp only [SlotFrame.sideList, sg] at hv hj ⊢
      obtain ⟨h1, h2⟩ := get (w.frame.right.length + (w.frame.left.length - j)) v (by
        rw [hE, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
          show w.frame.left.length - j = (w.frame.left.length - j - 1) + 1 by omega, List.getElem?_cons_succ,
          List.getElem?_append_left (by rw [List.length_reverse]; omega), List.getElem?_reverse (by omega), ← hv]
        congr 1; omega)
      obtain ⟨c, h3, h4⟩ := key _ h1
      refine ⟨_, h2, ?_⟩
      rw [h4]
      rcases h3 with rfl | rfl | rfl <;> omega
    | right =>
      simp only [SlotFrame.sideList, sg] at hv hj ⊢
      obtain ⟨h1, h2⟩ := get j v (by rw [hE, List.getElem?_append_left hj]; exact hv)
      obtain ⟨c, h3, h4⟩ := key _ h1
      refine ⟨_, h2, ?_⟩
      rw [h4]
      rcases h3 with rfl | rfl | rfl <;> omega
  · obtain ⟨h1, h2⟩ := get (w.frame.right.length + (w.frame.left.length + 1)) w.frame.target (by
      rw [hE, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_cons_succ,
        List.getElem?_append_right (by simp)]
      simp)
    obtain ⟨c, h3, h4⟩ := key _ h1
    have := Nat.mod_lt (w.frame.right.length + (w.frame.left.length + 1) + i) (show 0 < B.length by omega)
    refine ⟨_, h2, ?_⟩
    rcases h3 with rfl | rfl | rfl <;> omega

/-- The sides of a state in places of its boundary. -/
theorem slot_rel {M : ST1.Decorated k} {w : PeelState M} (hw : w.Valid) {α : ℕ} (hα : w.disk.boundary[α]? = some w.frame.active)
    {S : List (ℕ × ℕ)} (s : F14.Side) (i d : ℤ) : Rel (w.frame.sideList s) S i d ↔
      ((Rel w.disk.boundary S (α - sg s * (w.frame.sideList s).length + sg s * i) d ∨
        Rel w.disk.boundary S (α - sg s * (w.frame.sideList s).length + w.disk.boundary.length + sg s * i) d ∨
        Rel w.disk.boundary S (α - sg s * (w.frame.sideList s).length - w.disk.boundary.length + sg s * i) d) ∧ 0 ≤ i) ∧ i < (w.frame.sideList s).length := by
  obtain ⟨hL, H, -⟩ := slot_place hw hα
  constructor
  · rintro ⟨p, v, e, rfl, rfl, h3, h4⟩
    have h5 := (List.getElem?_eq_some_iff.1 h3).1
    refine ⟨⟨?_, by omega⟩, by exact_mod_cast h5⟩
    obtain ⟨q, h6, h7⟩ := H s p v h3
    have : Rel w.disk.boundary S q e := ⟨q, v, e, rfl, rfl, h6, h4⟩
    rcases h7 with h7 | h7 | h7 <;> rw [h7] at this
    · exact .inl (by convert this using 1; ring)
    · exact .inr (.inl (by convert this using 1; ring))
    · exact .inr (.inr (by convert this using 1; ring))
  · rintro ⟨⟨h1, h2⟩, h3⟩
    obtain ⟨p, rfl⟩ := Int.eq_ofNat_of_zero_le h2
    have h4 : p < (w.frame.sideList s).length := by exact_mod_cast h3
    have h5 := List.getElem?_eq_getElem h4
    obtain ⟨q, h6, h7⟩ := H s p _ h5
    have h8 := (List.getElem?_eq_some_iff.1 h6).1
    have h7 : (q : ℤ) = α - sg s * (w.frame.sideList s).length + sg s * p ∨ (q : ℤ) = α - sg s * (w.frame.sideList s).length + w.disk.boundary.length + sg s * p ∨
        (q : ℤ) = α - sg s * (w.frame.sideList s).length - w.disk.boundary.length + sg s * p := by
      rcases h7 with h | h | h
      · exact .inl (by rw [h]; ring)
      · exact .inr (.inl (by rw [h]; ring))
      · exact .inr (.inr (by rw [h]; ring))
    have key : ∀ y : ℤ, (y = α - sg s * (w.frame.sideList s).length + sg s * p ∨ y = α - sg s * (w.frame.sideList s).length + w.disk.boundary.length + sg s * p ∨
        y = α - sg s * (w.frame.sideList s).length - w.disk.boundary.length + sg s * p) →
        Rel w.disk.boundary S y d → Rel (w.frame.sideList s) S p d := by
      intro y hy hr
      obtain ⟨p', v, e, h9, h10, h11, h12⟩ := hr
      have h13 := (List.getElem?_eq_some_iff.1 h11).1
      have : p' = q := by omega
      subst this
      exact ⟨p, v, e, rfl, h10, by rw [h5, ← h6, h11], h12⟩
    rcases h1 with h1 | h1 | h1
    · exact key _ (.inl rfl) h1
    · exact key _ (.inr (.inl rfl)) h1
    · exact key _ (.inr (.inr rfl)) h1

end CriticalFK.P1648
