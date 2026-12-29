import CriticalFK.P1646
import CriticalFK.P1645Finite

/-! P1681: how many inner bases of a ring lie below an outer number: the sum of the first runs. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1681
open I01 S08 P965

/-- Letters `false` of a word whose block has a number below `o`; `c` letters `true` came before. -/
def cnt (o : ℕ) : List Bool → ℕ → ℕ
  | [], _ => 0
  | true :: w, c => cnt o w (c + 1)
  | false :: w, c => (if c - 1 < o then 1 else 0) + cnt o w c

theorem cnt_eq (o : ℕ) (w : List Bool) : ∀ c, ((List.finRange w.length).filter fun i => w[i] = false ∧ c + (w.take (i.val + 1)).count true - 1 < o).length = cnt o w c := by
  induction w with
  | nil => intro c; rfl
  | cons b w ih =>
    intro c
    have e : List.finRange (b :: w).length = 0 :: (List.finRange w.length).map Fin.succ := List.finRange_succ
    rw [e, List.filter_cons, List.filter_map]
    cases b with
    | true =>
      rw [ite_eq_right (by simp), List.length_map, cnt, ← ih (c + 1)]
      congr 1
      refine List.filter_congr fun i _ => ?_
      have e2 : ((true :: w).take (i.val + 1 + 1)).count true = (w.take (i.val + 1)).count true + 1 := by simp
      have e3 : c + ((w.take (i.val + 1)).count true + 1) = c + 1 + (w.take (i.val + 1)).count true := by omega
      simp only [Function.comp, Fin.val_succ, e2, e3]
      rfl
    | false =>
      rw [cnt, ← ih c]
      have e2 : (List.finRange w.length).filter ((fun i : Fin (false :: w).length => decide ((false :: w)[i] = false ∧
          c + ((false :: w).take (i.val + 1)).count true - 1 < o)) ∘ Fin.succ) =
          (List.finRange w.length).filter fun i => decide (w[i] = false ∧ c + (w.take (i.val + 1)).count true - 1 < o) :=
        List.filter_congr fun i _ => by simp [Function.comp]
      rw [e2]
      split_ifs with h1 h2 h2 <;> simp_all <;> omega

theorem cnt_rep (o r : ℕ) (w : List Bool) (c : ℕ) : cnt o (List.replicate r false ++ w) c = (if c - 1 < o then r else 0) + cnt o w c := by
  induction r with
  | zero => simp
  | succ r ih => rw [List.replicate_succ, List.cons_append, cnt, ih]; split_ifs <;> omega

theorem cnt_word (o : ℕ) (L : List ℕ) : ∀ c, cnt o ((L.map fun r => true :: List.replicate r false).flatten) c = (L.take (o - c)).sum := by
  induction L with
  | nil => intro c; simp [cnt]
  | cons r L ih =>
    intro c
    rw [List.map_cons, List.flatten_cons, List.cons_append, cnt, cnt_rep, ih, Nat.add_sub_cancel]
    split_ifs with h
    · rw [show o - c = (o - (c + 1)) + 1 by omega, List.take_succ_cons, List.sum_cons]
    · rw [show o - c = 0 by omega, show o - (c + 1) = 0 by omega]; simp

/-- Below the outer number `o`: the first `o` runs. -/
theorem below_word (s : F14.Side) (runs : List ℕ) {o : ℕ} (ho : o ≤ runs.length) :
    ((List.finRange (runWord s runs).length).filter fun i => (runWord s runs)[i] = false ∧
      (let j := ((runWord s runs).take (i.val + 1)).count true - 1; if s = .left then j else runs.length - 1 - j) < o).length = (runs.take o).sum := by
  have h0 := fun o' => cnt_eq o' (runWord s runs) 0
  simp only [Nat.zero_add] at h0
  cases s with
  | left =>
    simp only [ite_true]
    rw [h0 o]
    exact (cnt_word o runs 0).trans (by simp)
  | right =>
    have h1 : cnt (runs.length - o) (runWord .right runs) 0 = (runs.drop o).sum := by
      refine (cnt_word (runs.length - o) runs.reverse 0).trans ?_
      rw [Nat.sub_zero, List.take_reverse, List.sum_reverse, Nat.sub_sub_self ho]
    have h2 : ((List.finRange (runWord .right runs).length).filter fun i => (runWord .right runs)[i] = false).length = runs.sum := by
      rw [P1645.count_false]
      have := P490.run_false .right runs
      unfold P490.ct at this
      rw [List.take_length, ← List.countP_eq_length_filter] at this
      exact this
    have h3 := h0 (runs.length - o)
    rw [h1] at h3
    have h4 : (runs.take o).sum + (runs.drop o).sum = runs.sum := by rw [← List.sum_append, List.take_append_drop]
    have split : ∀ {A : Type} (S T : A → Prop) (l : List A), (l.filter fun i => S i).length =
        (l.filter fun i => S i ∧ ¬ T i).length + (l.filter fun i => S i ∧ T i).length := by
      intro A S T l
      induction l with
      | nil => rfl
      | cons a l ih =>
        simp only [List.filter_cons]
        by_cases h1 : S a <;> by_cases h2 : T a <;> simp [h1, h2] at ih ⊢ <;> omega
    have h5 : ∀ a : Fin (runWord .right runs).length, (¬ ((runWord .right runs).take (a.val + 1)).count true - 1 < runs.length - o) ↔
        runs.length - 1 - (((runWord .right runs).take (a.val + 1)).count true - 1) < o := by
      intro a
      have h5 := P1646.number_lt (runWord .right runs) (a.val + 1)
      rw [P490.run_true] at h5
      have h6 : 0 < runs.length := by
        rcases runs with _ | _
        · exact absurd a.2 (by simp [runWord])
        · simp
      have := h5 h6; omega
    have h11 := split (fun i : Fin (runWord .right runs).length => (runWord .right runs)[i] = false)
      (fun i => ((runWord .right runs).take (i.val + 1)).count true - 1 < runs.length - o) (List.finRange _)
    simp only [h5] at h11
    have h12 := h11.symm.trans (show _ = runs.sum by convert h2)
    rw [← h4] at h12
    have h13 : ∀ a b c d : ℕ, a + b = c + d → b = d → a = c := by omega
    simp only [reduceCtorEq, ite_false]
    convert h13 _ _ _ _ h12 (by convert h3)

/-- **Inner bases below an outer number in the ring of a step.** -/
theorem inner_face {x : PalmSample} {z : PeelState (ST1.representative x.2.1.1.1)} {e s runs} (hs : e.step = .face s runs)
    (hf : ∃ f, FacePanelIdentification x.2.1 z s runs e.child e.after.disk f) {o : ℕ} (ho : o ≤ runs.length) :
    innerBefore (facePanel x.2.1 z e) o = (runs.take o).sum := by
  have key : ∀ r : RingPanel (ST1.representative x.2.1.1.1), r = facePanel x.2.1 z e → innerBefore r o = (runs.take o).sum := by
    intro r hrr
    unfold facePanel at hrr
    split at hrr
    · next h => rw [h] at hs; cases hs
    · next s' runs' h =>
      rw [h] at hs
      cases hs
      rw [dite_eq_left hf] at hrr
      subst hrr
      exact below_word s runs ho
  exact key _ rfl

/-- Below the outer number `o` there are exactly `o` outer bases. -/
theorem outer_before {k : ℕ+} {M : ST1.Decorated k} {r : RingPanel M} {K l : ℕ} {f g : ℕ → ℕ} (H : P1646.Ring r false K l f g) {o : ℕ} (ho : o ≤ K) :
    ((List.finRange r.length).filter fun i => r.baseIndex i < o ∧ r.outerBase i = true).length = o := by
  obtain ⟨R, S, hR, -, hb, -⟩ := H.ex
  have h1 := congrArg List.length (hR.interval (P := fun i => r.baseIndex i < o) (u := 0) ho fun i hi => by rw [hb i hi]; simp)
  simpa using h1

/-- The central ring: all bases below `o` are `o` outer bases and the inner ones. -/
theorem inner_central {x : PalmSample} {pair} (hp : embeddedCut (markedLoop x) = some pair) {o : ℕ} (ho : o ≤ palmBlue x) :
    ((List.finRange (centralPanel x).length).filter fun i => 0 ≤ (centralPanel x).baseIndex i ∧ (centralPanel x).baseIndex i < o).length =
      o + innerBefore (centralPanel x) o := by
  have key : ∀ {k : ℕ+} {M : ST1.Decorated k} (r : RingPanel M) (l : List (Fin r.length)),
      (l.filter fun i => 0 ≤ r.baseIndex i ∧ r.baseIndex i < o).length = (l.filter fun i => r.baseIndex i < o ∧ r.outerBase i = true).length +
        (l.filter fun i => r.baseIndex i < o ∧ r.outerBase i = false).length := by
    intro k M r l
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [List.filter_cons]
      cases h2 : r.outerBase a <;> by_cases h3 : r.baseIndex a < o <;> simp [h3] at ih ⊢ <;> omega
  rw [P1646.before_eq, key, outer_before (P1646.central_ring hp) ho]

end CriticalFK.P1681
