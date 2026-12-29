import CriticalFK.P2223Count
import CriticalFK.P2220Step

/-! P2249, part 1, one size: the entry number m of an interface of a slice (lo,hi) of a ring has an exact number on the ring. Outer side of an exposed ring: lo - 1 + m on a left ring and hi - 1 - m on a right ring, counted from the active slot after the step (`outer_num`).
Inner side: B - m from the root of the inner disk, where B is the number of inner bases from the begin of the slice to the end of the inner word (`inner_num`). Blue side of the central ring: lo + m (`blue_num`). -/
set_option autoImplicit false
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2249
open I01 S03 S08 P965 P1648 P2223
open P1646 (Ring Ranks)
open P1798 (sg)

/-- In a numbered list the number gives the entry. -/
theorem zip_get {l : List ℕ} {a : ℕ × ℕ} (h : a ∈ l.zipIdx) : l.zipIdx[a.2]? = some a := by
  obtain ⟨m, hm⟩ := List.mem_iff_getElem?.1 h
  have h1 := hm
  rw [List.getElem?_zipIdx] at h1
  obtain ⟨v, -, hv⟩ := Option.map_eq_some_iff.1 h1
  have : a.2 = m := by rw [← hv]; simp
  rw [this]; exact hm

theorem face_get {n : ℕ+} {M : ST1.Decorated n} (r : RingPanel M) {lo hi : ℕ} {b : Bool} {a : ℕ × ℕ} (h : a ∈ r.interface lo hi b) : (r.interface lo hi b)[a.2]? = some a := by
  rw [interface_zip] at h ⊢; exact zip_get h

/-- The entry m of the list F has the label ℓ, and no other entry has this number. -/
def Entry (F : List (ℕ × ℕ)) (m ℓ : ℕ) : Prop := (ℓ,m) ∈ F ∧ ∀ a ∈ F, a.2 = m → a.1 = ℓ

theorem entry_of {n : ℕ+} {M : ST1.Decorated n} (r : RingPanel M) {lo hi : ℕ} {b : Bool} {m ℓ : ℕ} (h : (r.interface lo hi b)[m]? = some (ℓ,m)) : Entry (r.interface lo hi b) m ℓ := by
  refine ⟨List.mem_of_getElem? h, fun a ha e => ?_⟩
  have := face_get r ha
  rw [e, h] at this
  rw [← Option.some.inj this]

section step
variable {k : ℕ} {x : FiniteSample k} {z : PeelState (ST1.representative x.1.1)} {e : PeelEvent (ST1.representative x.1.1)} {runs : List ℕ}

/-- **The place of a new slot in the rim after a face step.** -/
theorem slot_rim (hx : P872.Exact z.disk) (hv : IsPeelEvent x z e) {i : Fin 2} (hs : e.step = .face (sg i) runs) {X : ℕ} (h0 : 0 < X) (h1 : X + 1 < runs.length) :
    ∃ ℓ, (sideLabels e.after.frame (sg i))[X]? = some (ℓ,X) ∧ e.after.disk.boundary[if sg i = .left then X else runs.length - 2 - X]? = some ℓ := by
  have hlen := P2220.face_len hv hs
  have hF := P1172.event_face hv hs
  have hact := P1646.active_place hx hv hs (by omega)
  have hq := hF.2.2.1
  have hbl := P656.boundary_length e.after.disk
  have hpz := P874.valid_pos hv.1
  have hw := hv.2.1
  set B := e.after.disk.boundary with hB
  set α := if sg i = .left then 0 else runs.length - 2 with hα
  have hαB : α < B.length := by rw [hα]; split_ifs <;> omega
  have hα' : B[α]? = some e.after.frame.active := by rw [hact, List.getElem?_eq_getElem hαB]; rfl
  obtain ⟨hL, hP, -⟩ := P1648.slot_place hw hα'
  have hl : (e.after.frame.sideList (sg i)).length - X < (e.after.frame.sideList (sg i)).length := by omega
  obtain ⟨p, p1, p2⟩ := hP (sg i) _ _ (List.getElem?_eq_getElem hl)
  refine ⟨(e.after.frame.sideList (sg i))[(e.after.frame.sideList (sg i)).length - X], ?_, ?_⟩
  rotate_left
  · have hpB := (List.getElem?_eq_some_iff.1 p1).1
    have hsl : (e.after.frame.sideList (sg i)).length ≤ e.after.frame.left.length + e.after.frame.right.length := by
      fin_cases i <;> simp [P1798.sg, SlotFrame.sideList]
    have hL' : B.length = _ := hL
    have hmc : ((e.after.frame.sideList (sg i)).length : ℤ) - ((e.after.frame.sideList (sg i)).length - X : ℕ) = X := by omega
    rw [hmc] at p2
    have : p = if sg i = .left then X else runs.length - 2 - X := by
      by_cases h4 : sg i = .left
      · have e1 : P1648.sg (sg i) = -1 := by rw [h4]; rfl
        rw [e1] at p2
        have e2 : α = 0 := ite_eq_left h4
        rw [ite_eq_left h4]; omega
      · have e1 : P1648.sg (sg i) = 1 := by cases h5 : sg i <;> simp_all [P1648.sg]
        rw [e1] at p2
        have e2 : α = runs.length - 2 := ite_eq_right h4
        rw [ite_eq_right h4]; omega
    rw [← this]; exact p1
  · obtain ⟨X, rfl⟩ : ∃ X', X = X' + 1 := ⟨X - 1, by omega⟩
    unfold sideLabels
    rw [List.getElem?_zipIdx, List.getElem?_cons_succ, List.getElem?_reverse (by omega), show (e.after.frame.sideList (sg i)).length - 1 - X = (e.after.frame.sideList (sg i)).length - (X + 1) by omega, List.getElem?_eq_getElem hl]
    simp

/-- **Outer side of an exposed ring.** -/
theorem outer_num (hx : P872.Exact z.disk) (hv : IsPeelEvent x z e) {i : Fin 2} (hs : e.step = .face (sg i) runs) {lo hi m : ℕ} (h2 : hi ≤ runs.length) (h3 : 2 ≤ m) (h4 : m + 2 ≤ hi - lo) :
    ∃ ℓ X : ℕ, Entry (((facePanel x z e).interface lo hi true).filter (fun a => a.1 ∈ e.after.disk.boundary)) m ℓ ∧ 0 < X ∧ X + 1 < runs.length ∧ (X : ℤ) = (if sg i = .left then (lo : ℤ) - 1 + m else (hi : ℤ) - 1 - m) ∧
      (sideLabels e.after.frame (sg i))[X]? = some (ℓ,X) := by
  have hF := P1172.event_face hv hs
  obtain ⟨ρ, -, H⟩ := P1646.face_ring hv.1.1 hs hF (P874.valid_pos hv.1)
  have g := (outer_at H h2 (by omega : m < hi - lo)).1
  obtain ⟨X, hX, x0, x1⟩ : ∃ X : ℕ, (X : ℤ) = (if sg i = .left then (lo : ℤ) - 1 + m else (hi : ℤ) - 1 - m) ∧ 0 < X ∧ X + 1 < runs.length := by
    by_cases h : sg i = .left
    · exact ⟨lo + m - 1, by rw [ite_eq_left h]; omega, by omega, by omega⟩
    · exact ⟨hi - 1 - m, by rw [ite_eq_right h]; omega, by omega, by omega⟩
  obtain ⟨ℓ, l1, l2⟩ := slot_rim hx hv hs x0 x1
  have key : (if (!decide (sg i = .left)) = true then runs.length - hi else lo) + m ≠ 0 ∧ (if (!decide (sg i = .left)) = true then runs.length - hi else lo) + m - 1 = if sg i = .left then X else runs.length - 2 - X := by
    by_cases h : sg i = .left
    · rw [ite_eq_left h] at hX ⊢; rw [ite_eq_right (by simp [h])]; omega
    · rw [ite_eq_right h] at hX ⊢; rw [ite_eq_left (by simp [h])]; omega
  rw [ite_eq_right key.1, key.2, l2, Option.getD_some] at g
  have E := entry_of _ g
  exact ⟨ℓ, X, ⟨List.mem_filter.2 ⟨E.1, decide_eq_true (List.mem_of_getElem? l2)⟩, fun a ha => E.2 a (List.mem_filter.1 ha).1⟩, x0, x1, hX, l1⟩

end step

section ring
variable {n : ℕ+} {M : ST1.Decorated n} {r : RingPanel M} {rev : Bool} {k l : ℕ} {f g : ℕ → ℕ} {lo hi m : ℕ}

/-- **Inner side of a ring**: number from the root of the inner disk, whose rim is C. -/
theorem inner_num {C : List ℕ} (hC : C.length = l) (H : Ring r rev k l f fun s => C[(l - s) % l]?.getD 0) (h0 : 0 < k) (h1 : lo ≤ hi) (h2 : hi ≤ k) (h3 : 0 < m) (h4 : m < innerBefore r hi - innerBefore r lo) :
    ∃ ℓ X : ℕ, Entry (r.interface lo hi false) m ℓ ∧ (X : ℤ) = (if rev then (innerBefore r hi : ℤ) else (l : ℤ) - innerBefore r lo) - m ∧ C[X]? = some ℓ := by
  have a1 := below_le H h0 h2
  have a2 := inner_mono r h1
  obtain ⟨X, hX, x1⟩ : ∃ X : ℕ, (X : ℤ) = (if rev then (innerBefore r hi : ℤ) else (l : ℤ) - innerBefore r lo) - m ∧ X < l := by
    cases rev
    · exact ⟨l - innerBefore r lo - m, by simp only [Bool.false_eq_true, ite_false]; omega, by omega⟩
    · exact ⟨innerBefore r hi - m, by simp only [ite_true]; omega, by omega⟩
  have e : (l - ((if rev then l - innerBefore r hi else innerBefore r lo) + m)) % l = X := by
    have : l - ((if rev then l - innerBefore r hi else innerBefore r lo) + m) = X := by
      cases rev
      · simp only [Bool.false_eq_true, ite_false] at hX ⊢; omega
      · simp only [ite_true] at hX ⊢; omega
    rw [this, Nat.mod_eq_of_lt x1]
  have hg : (r.interface lo hi false)[m]? = some (C[(l - ((if rev then l - innerBefore r hi else innerBefore r lo) + m)) % l]?.getD 0, m) := by
    rw [interface_zip, H.inner lo hi, List.getElem?_zipIdx]
    cases rev
    · simp [h4]
    · have : m < l - innerBefore r lo - (l - innerBefore r hi) := by omega
      simp [this]
  have hCX : C[X]? = some (C[X]'(by omega)) := List.getElem?_eq_getElem _
  rw [e, hCX, Option.getD_some] at hg
  exact ⟨_, X, entry_of r hg, hX, hCX⟩

/-- **Blue side of the central ring.** -/
theorem blue_num {C : List ℕ} (hC : C.length = k) (H : Ring r false k l (fun s => C[s]?.getD 0) g) (h2 : hi ≤ k) (h4 : m < hi - lo) :
    ∃ ℓ : ℕ, Entry (r.interface lo hi true) m ℓ ∧ C[lo + m]? = some ℓ := by
  have g := (outer_at H h2 h4).1
  have hCX : C[lo + m]? = some (C[lo + m]'(by omega)) := List.getElem?_eq_getElem _
  simp only [Bool.false_eq_true, ite_false] at g
  rw [hCX, Option.getD_some] at g
  exact ⟨_, entry_of r g, hCX⟩

end ring
end CriticalFK.P2249
#print axioms CriticalFK.P2249.outer_num
#print axioms CriticalFK.P2249.inner_num
#print axioms CriticalFK.P2249.blue_num
