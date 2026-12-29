import CriticalFK.P1925Defs
import CriticalFK.P1981Fin
import CriticalFK.P1649Child
import CriticalFK.P1648Read
import CriticalFK.P1648Source

/-! P2018. Neighbours in a list of slots. `Fol N E R`: two neighbours of the list E satisfy R, but for at most N exceptions (values of the first one).
`Link B`: both slots miss the list B, or they are neighbours in B, in the same order. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2018
open I01 S08 P799
open P1925 (Step)
open P1647 (Rel)

def Adj (B : List ℕ) (v v' : ℕ) : Prop := ∃ q : ℕ, B[q]? = some v ∧ B[q + 1]? = some v'
def Fol (N : ℕ) (E : List ℕ) (R : ℕ → ℕ → Prop) : Prop := ∃ W : List ℕ, W.length ≤ N ∧ ∀ v v', Adj E v v' → v ∉ W → R v v'
def Link (B : List ℕ) (v v' : ℕ) : Prop := (v ∉ B ∧ v' ∉ B) ∨ Adj B v v'

variable {E B D : List ℕ} {N M : ℕ} {R R' : ℕ → ℕ → Prop} {I : List (ℕ × ℕ)} {up : Bool}

theorem Adj.mem {v v' : ℕ} (h : Adj B v v') : v ∈ B ∧ v' ∈ B := by
  obtain ⟨q, h1, h2⟩ := h
  exact ⟨List.mem_of_getElem? h1, List.mem_of_getElem? h2⟩

theorem Fol.mono (h : Fol N E R) (hN : N ≤ M) : Fol M E R := by
  obtain ⟨W, h1, h2⟩ := h; exact ⟨W, h1.trans hN, h2⟩

theorem Fol.imp (h : Fol N E R) (k : ∀ v v', Adj E v v' → R v v' → R' v v') : Fol N E R' := by
  obtain ⟨W, h1, h2⟩ := h; exact ⟨W, h1, fun v v' a b => k v v' a (h2 v v' a b)⟩

theorem Fol.and (h : Fol N E R) (h' : Fol M E R') : Fol (N + M) E fun v v' => R v v' ∧ R' v v' := by
  obtain ⟨W, h1, h2⟩ := h; obtain ⟨W', h1', h2'⟩ := h'
  refine ⟨W ++ W', by rw [List.length_append]; omega, fun v v' a b => ?_⟩
  rw [List.mem_append, not_or] at b
  exact ⟨h2 v v' a b.1, h2' v v' a b.2⟩

/-- From one list to the next. -/
theorem Fol.trans (h : Fol N E (Link B)) (h' : Fol M B R) (k : ∀ v v', v ∈ E → v' ∈ E → v ∉ B → v' ∉ B → R v v') : Fol (N + M) E R := by
  obtain ⟨W, h1, h2⟩ := h; obtain ⟨W', h1', h2'⟩ := h'
  refine ⟨W ++ W', by rw [List.length_append]; omega, fun v v' a b => ?_⟩
  rw [List.mem_append, not_or] at b
  rcases h2 v v' a b.1 with ⟨c, c'⟩ | c
  · exact k v v' a.mem.1 a.mem.2 c c'
  · exact h2' v v' c b.2

theorem Fol.link (h : Fol N E (Link B)) (h' : Fol M B (Link D)) (k : ∀ v ∈ E, v ∈ D → v ∈ B) : Fol (N + M) E (Link D) :=
  h.trans h' fun _ _ a a' b b' => .inl ⟨fun c => b (k _ a c), fun c => b' (k _ a' c)⟩

theorem fol_self : Fol 0 B (Link B) := ⟨[], le_rfl, fun _ _ h _ => .inr h⟩
theorem fol_none (h : ∀ v ∈ E, v ∉ B) : Fol 0 E (Link B) := ⟨[], le_rfl, fun _ _ a _ => .inl ⟨h _ a.mem.1, h _ a.mem.2⟩⟩

/-- An interface without a slot of E. -/
theorem step_none (h : ∀ v ∈ E, ∀ i, (v, i) ∉ I) : Fol 0 E (Step up I) := ⟨[], le_rfl, fun _ _ a _ => .inl fun i => ⟨h _ a.mem.1 i, h _ a.mem.2 i⟩⟩

theorem Fol.steps (h : Fol N E (Link B)) (h' : Fol M B (Step up I)) (k : ∀ v ∈ E, ∀ i, (v, i) ∈ I → v ∈ B) : Fol (N + M) E (Step up I) :=
  h.trans h' fun _ _ a a' b b' => .inl fun i => ⟨fun c => b (k _ a i c), fun c => b' (k _ a' i c)⟩

/-- Entries on a list F are left out. -/
theorem Fol.filter {F : List ℕ} (h : Fol N E (Step up I)) (h' : Fol M E (Link F)) :
    Fol (N + M) E (Step up (I.filter fun a => a.1 ∉ F)) := by
  refine (h.and h').imp fun v v' _ ⟨h1, h2⟩ => ?_
  have hm : ∀ t i, (t, i) ∈ I.filter (fun a => a.1 ∉ F) ↔ (t, i) ∈ I ∧ t ∉ F := fun t i => by rw [List.mem_filter]; simp
  simp only [Step, hm]
  rcases h2 with ⟨a, a'⟩ | a
  · simpa only [Step, a, a', not_false_iff, and_true] using h1
  · exact .inl fun i => ⟨fun c => c.2 a.mem.1, fun c => c.2 a.mem.2⟩

theorem Fol.count (h : Fol N E (Step up I)) (hE : E.Nodup) :
    {p | p + 1 < E.length ∧ ¬ Step up I (E[p]?.getD 0) (E[p + 1]?.getD 0)}.ncard ≤ N := by
  obtain ⟨W, h1, h2⟩ := h
  refine (Set.ncard_le_ncard (t := ((W.map fun v => E.idxOf v).toFinset : Set ℕ)) ?_ (Finset.finite_toSet _)).trans ?_
  · rintro p ⟨hp, h3⟩
    rw [List.getElem?_eq_getElem hp, List.getElem?_eq_getElem (show p < E.length by omega), Option.getD_some, Option.getD_some] at h3
    by_contra h4
    refine h3 (h2 _ _ ⟨p, List.getElem?_eq_getElem _, List.getElem?_eq_getElem _⟩ fun h5 => h4 ?_)
    rw [Finset.mem_coe, List.mem_toFinset, List.mem_map]
    exact ⟨_, h5, hE.idxOf_getElem p _⟩
  · rw [Set.ncard_coe_finset]
    exact (List.toFinset_card_le _).trans (by rw [List.length_map]; exact h1)

/-! Interfaces which are an arc on a list. -/

theorem rel_iff {p v i : ℕ} (h : B[p]? = some v) : (v, i) ∈ I ↔ Rel B I p i := by
  rw [P1647.rel_at h]
  exact ⟨fun a => ⟨i, rfl, a⟩, fun ⟨e, a, b⟩ => by obtain rfl : e = i := by omega
                                                   exact b⟩

theorem arc_up {a b c : ℤ} (h : ∀ k d, Rel B I k d ↔ a ≤ k ∧ k < b ∧ d = c + 1 * k) : Fol 2 B (Step true I) := by
  refine ⟨[B[(a - 1).toNat]?.getD 0, B[(b - 1).toNat]?.getD 0], le_rfl, ?_⟩
  rintro v v' ⟨q, h1, h2⟩ hW
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hW
  have ha : (a - 1).toNat ≠ q := fun e => hW.1 (by rw [e, h1]; rfl)
  have hb : (b - 1).toNat ≠ q := fun e => hW.2 (by rw [e, h1]; rfl)
  simp only [Step, rel_iff h1, rel_iff h2, h, ite_true]
  by_cases h3 : a ≤ q ∧ (q : ℤ) + 1 < b
  · by_cases h4 : 0 ≤ c + q
    · exact .inr ⟨(c + q).toNat, ⟨by omega, by omega, by omega⟩, by push_cast; omega, by push_cast; omega, by push_cast; omega⟩
    · have h0 := (h q (c + 1 * q)).2 ⟨by omega, by omega, rfl⟩
      obtain ⟨p, w, e, -, h5, -⟩ := h0
      omega
  · refine .inl fun i => ⟨fun h5 => h3 ?_, fun h5 => h3 ?_⟩
    · omega
    · push_cast at h5; omega

theorem arcs_down {a b c a' b' c' : ℤ} (hb' : b' ≤ 1)
    (h : ∀ k d, Rel B I k d ↔ (a ≤ k ∧ k < b ∧ d = c + -1 * k) ∨ (a' ≤ k ∧ k < b' ∧ d = c' + -1 * k)) : Fol 3 B (Step false I) := by
  refine ⟨[B[0]?.getD 0, B[(a - 1).toNat]?.getD 0, B[(b - 1).toNat]?.getD 0], le_rfl, ?_⟩
  rintro v v' ⟨q, h1, h2⟩ hW
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hW
  have h0 : 0 ≠ q := fun e => hW.1 (by rw [e, h1]; rfl)
  have ha : (a - 1).toNat ≠ q := fun e => hW.2.1 (by rw [e, h1]; rfl)
  have hb : (b - 1).toNat ≠ q := fun e => hW.2.2 (by rw [e, h1]; rfl)
  simp only [Step, rel_iff h1, rel_iff h2, h, Bool.false_eq_true, ite_false]
  by_cases h3 : a ≤ q ∧ (q : ℤ) + 1 < b
  · by_cases h4 : 0 ≤ c - (q + 1)
    · exact .inr ⟨(c - (q + 1)).toNat, .inl ⟨by omega, by omega, by push_cast; omega⟩, .inl ⟨by push_cast; omega, by push_cast; omega, by push_cast; omega⟩⟩
    · have h0 := (h ((q + 1 : ℕ) : ℤ) (c + -1 * (q + 1 : ℕ))).2 (.inl ⟨by push_cast; omega, by push_cast; omega, rfl⟩)
      obtain ⟨p, w, e, -, h5, -⟩ := h0
      push_cast at h5; omega
  · refine .inl fun i => ⟨fun h5 => h3 ?_, fun h5 => h3 ?_⟩
    · omega
    · push_cast at h5; omega

/-! Rotated lists and frames. -/

theorem adj_rot {i : ℕ} {v v' : ℕ} (h : Adj (B.rotate i) v v') : v = B[B.length - 1]?.getD 0 ∨ Adj B v v' := by
  obtain ⟨q, h1, h2⟩ := h
  have hq := (List.getElem?_eq_some_iff.1 h2).1
  rw [List.length_rotate] at hq
  rw [List.getElem?_rotate (by omega)] at h1
  rw [List.getElem?_rotate hq] at h2
  have h3 := Nat.mod_lt (q + i) (show 0 < B.length by omega)
  by_cases h4 : (q + i) % B.length + 1 = B.length
  · refine .inl ?_
    rw [show B.length - 1 = (q + i) % B.length by omega, h1]; rfl
  · refine .inr ⟨_, h1, ?_⟩
    rw [← h2]
    congr 1
    rw [show q + 1 + i = (q + i) + 1 by omega, Nat.add_mod (q + i) 1, Nat.mod_eq_of_lt (show 1 < B.length by omega), Nat.mod_eq_of_lt (show (q + i) % B.length + 1 < B.length by omega)]

/-- Neighbours on a side of a frame, in the order of the boundary. -/
def Nb (b : SlotFrame) (v v' : ℕ) : Prop := ∃ h : ℕ, (b.left[h + 1]? = some v ∧ b.left[h]? = some v') ∨ (b.right[h]? = some v ∧ b.right[h + 1]? = some v')

theorem slots_rev (b : SlotFrame) : b.slots.reverse = b.right ++ b.active :: (b.left.reverse ++ [b.target]) := by simp [SlotFrame.slots]

theorem slots_nb {b : SlotFrame} {v v' : ℕ} (h : Adj b.slots.reverse v v')
    (hW : v ∉ [b.target, b.active, b.right[b.right.length - 1]?.getD 0, b.left[0]?.getD 0]) : Nb b v v' := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hW
  obtain ⟨w1, w2, w3, w4⟩ := hW
  obtain ⟨q, h1, h2⟩ := h
  rw [slots_rev] at h1 h2
  rcases lt_trichotomy q b.right.length with h3 | h3 | h3
  · rw [List.getElem?_append_left h3] at h1
    by_cases h4 : q + 1 < b.right.length
    · rw [List.getElem?_append_left h4] at h2
      exact ⟨q, .inr ⟨h1, h2⟩⟩
    · exact (w3 (by rw [show b.right.length - 1 = q by omega, h1]; rfl)).elim
  · rw [List.getElem?_append_right h3.ge, h3, Nat.sub_self] at h1
    exact (w2 (by simpa using h1.symm)).elim
  · obtain ⟨j, rfl⟩ : ∃ j, q = b.right.length + (j + 1) := ⟨q - b.right.length - 1, by omega⟩
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_cons_succ] at h1
    rw [List.getElem?_append_right (by omega), show b.right.length + (j + 1) + 1 - b.right.length = (j + 1) + 1 by omega, List.getElem?_cons_succ] at h2
    rcases lt_trichotomy (j + 1) b.left.length with h4 | h4 | h4
    · rw [List.getElem?_append_left (by simp; omega), List.getElem?_reverse (by omega)] at h1 h2
      refine ⟨b.left.length - 1 - (j + 1), .inl ⟨?_, h2⟩⟩
      rw [← h1]; congr 1; omega
    · rw [List.getElem?_append_left (by simp; omega), List.getElem?_reverse (by omega), show b.left.length - 1 - j = 0 by omega] at h1
      exact (w4 (by rw [h1]; rfl)).elim
    · have := (List.getElem?_eq_some_iff.1 h2).1
      simp at this; omega

theorem nb_slots {b : SlotFrame} {v v' : ℕ} (h : Nb b v v') : Adj b.slots.reverse v v' := by
  obtain ⟨h, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := h
  · have h3 := (List.getElem?_eq_some_iff.1 h1).1
    rw [slots_rev]
    refine ⟨b.right.length + (b.left.length - 1 - (h + 1) + 1), ?_, ?_⟩
    · rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_cons_succ, List.getElem?_append_left (by simp; omega),
        List.getElem?_reverse (by omega), ← h1]
      congr 1; omega
    · rw [List.getElem?_append_right (by omega), show b.right.length + (b.left.length - 1 - (h + 1) + 1) + 1 - b.right.length = (b.left.length - 1 - h) + 1 by omega,
        List.getElem?_cons_succ, List.getElem?_append_left (by simp; omega), List.getElem?_reverse (by omega), ← h2]
      congr 1; omega
  · have h3 := (List.getElem?_eq_some_iff.1 h2).1
    rw [slots_rev]
    exact ⟨h, by rw [List.getElem?_append_left (by omega)]; exact h1, by rw [List.getElem?_append_left h3]; exact h2⟩

section state
variable {x : PalmSample} {z : PeelState (ST1.representative x.2.1.1.1)}

theorem nodup (hz : z.Valid) : z.disk.boundary.Nodup := P656.boundary_nodup _ hz.1

/-- Neighbours on the boundary of a state are neighbours on a side, but for four. -/
theorem state_nb (hz : z.Valid) : Fol 4 z.disk.boundary (Nb z.frame) := by
  refine ⟨[z.frame.target, z.frame.active, z.frame.right[z.frame.right.length - 1]?.getD 0, z.frame.left[0]?.getD 0], le_rfl, fun v v' h hW => slots_nb ?_ hW⟩
  obtain ⟨-, -, i, hi⟩ := hz
  obtain ⟨j, hj⟩ := (show z.disk.boundary ~r z.frame.slots.reverse from ⟨i, hi.symm⟩).symm
  rw [← hj] at h
  rcases adj_rot h with h1 | h1
  · refine (hW ?_).elim
    rw [h1, slots_rev, List.getElem?_append_right (by simp)]
    simp
  · exact h1

theorem nb_adj (hz : z.Valid) {v v' : ℕ} (h : Nb z.frame v v') (h' : v ≠ z.disk.boundary[z.disk.boundary.length - 1]?.getD 0) : Adj z.disk.boundary v v' := by
  obtain ⟨-, -, i, hi⟩ := hz
  have h1 := nb_slots h
  rw [hi] at h1
  exact (adj_rot h1).resolve_left h'

/-- **The numbers on one side.** -/
theorem side_step (hz : z.Valid) (s : F14.Side) : Fol 4 z.disk.boundary (Step (decide (s = .left)) (sideLabels z.frame s)) := by
  refine (state_nb hz).imp fun v v' _ h => ?_
  obtain ⟨h, h1⟩ := h
  have key : ∀ (s' : F14.Side) {g t : ℕ}, (z.frame.sideList s')[g]? = some t → ∀ i, (t, i) ∈ sideLabels z.frame s ↔ s = s' ∧ g + i = (z.frame.sideList s').length := by
    intro s' g t h2 i
    rw [P1649.mem_sideLabels]
    constructor
    · rintro (⟨-, h3⟩ | ⟨g', h3, h4⟩)
      · exact (P1649.active_side hz.2.1 h2 h3).elim
      · obtain ⟨rfl, rfl⟩ := P1647.side_unique hz.2.1 h2 h4
        exact ⟨rfl, h3⟩
    · rintro ⟨rfl, h3⟩; exact .inr ⟨g, h3, h2⟩
  rcases h1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have a1 := key .left h1; have a2 := key .left h2
    have h3 := (List.getElem?_eq_some_iff.1 h1).1
    cases s
    · refine .inr ⟨z.frame.left.length - (h + 1), ?_⟩
      simp only [decide_true, ite_true, a1, a2, SlotFrame.sideList, true_and]; omega
    · exact .inl fun i => ⟨by rw [a1]; simp, by rw [a2]; simp⟩
  · have a1 := key .right h1; have a2 := key .right h2
    have h3 := (List.getElem?_eq_some_iff.1 h2).1
    cases s
    · exact .inl fun i => ⟨by rw [a1]; simp, by rw [a2]; simp⟩
    · refine .inr ⟨z.frame.right.length - (h + 1), ?_⟩
      simp only [reduceCtorEq, decide_false, Bool.false_eq_true, ite_false, a1, a2, SlotFrame.sideList, true_and]; omega

theorem sideLabels_mem (hz : z.Valid) {s : F14.Side} {v i : ℕ} (h : (v, i) ∈ sideLabels z.frame s) : v ∈ z.disk.boundary := by
  rcases P1649.mem_sideLabels.1 h with ⟨-, h⟩ | ⟨g, -, h⟩
  · exact (P1649.mem_boundary hz).2 (.inl h)
  · exact (P1649.mem_boundary hz).2 (.inr (.inr ⟨s, g, h⟩))
end state

theorem zip_step : Fol 0 B (Step true B.zipIdx) :=
  ⟨[], le_rfl, fun v v' ⟨q, h1, h2⟩ _ => .inr ⟨q, by simp only [ite_true, List.mem_zipIdx_iff_getElem?]; exact ⟨h1, h2⟩⟩⟩

end CriticalFK.P2018
