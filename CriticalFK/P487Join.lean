import CriticalFK.P487Bridge
import CriticalFK.P487Ring

/-! The outer disk of a discovered ring keeps its vertices; the words of `I01.runWord`. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P487
open S03 Function I01 S08 P160

theorem ring_join {k q : ℕ} (D : Disk k) (E : Disk q) (w : List Bool) (H : RW D E w)
    (T : Filling) (hT : T.1 + ct w w.length = q + 2) (hT0 : 0 < T.1)
    (e : FaceDart D E w.length ≃ DiskDart T.2)
    (h : S48.IsJoin T (faceFlip D E) (faceNext D E w) (faceCrossed D E) (.inl (.inr false)) e) :
    ∃ jE : FillingVertex ⟨q, E⟩ → FillingVertex T, Injective jE ∧
      (∀ a, jE (diskVertex E a) = diskVertex T.2 (e (.inl (.inl (.inr a))))) ∧
      ∀ i, 1 ≤ i → i ≤ T.1 →
        boundaryVertex T.2 i = jE (boundaryVertex E (ct w w.length + i - 2)) := by
  have hn := H.ct_pos H.pos
  have hq : 0 < q := by have := H.outer; omega
  let s : FaceDart D E w.length → FillingVertex T := fun x => diskVertex T.2 (e x)
  have hs : ∀ x, s (faceNext D E w (faceFlip D E x)) = s x := join_turn h
  obtain ⟨jE, a1, -, a3⟩ := disk_lift E (fun a => s (.inl (.inl (.inr a)))) (s (.inl (.inr false)))
    (outer_inv s H hs)
  refine ⟨jE, ?_, a1, ?_⟩
  · intro v w' hvw
    obtain ⟨a, rfl⟩ := (a3 v).resolve_left hq.ne'
    obtain ⟨b, rfl⟩ := (a3 w').resolve_left hq.ne'
    rw [a1, a1] at hvw
    exact Option.some.inj (join_label h (oLabel D E w) (oLabel_turn H) hvw)
  · intro i h1 h2
    rcases Nat.lt_or_ge i T.1 with h3 | h3
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      have h4 : ct w w.length + (j + 1) - 2 = ct w w.length - 1 + j := by omega
      obtain ⟨a, ha⟩ := bd_exists E hq (ct w w.length - 1 + j)
      rw [join_slot h h3, H.iter (by omega) ha, h4, ← bd_vertex E ha]; exact (a1 a).symm
    · obtain rfl : i = T.1 := by omega
      obtain ⟨a, ha⟩ := bd_exists E hq 0
      rw [bv_mod T.2 (show T.1 % T.1 = 0 % T.1 by simp), join_slot h hT0,
        show ct w w.length + T.1 - 2 = q by omega, bv_mod E (show q % q = 0 % q by simp),
        ← bd_vertex E ha, a1]
      exact (root_inv s H hs ha).symm

/-! ### The words of runs -/

def word (l : List ℕ) : List Bool := (l.map fun r => true :: List.replicate r false).flatten

theorem word_true (l : List ℕ) : ((word l).filter id).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have : word (a :: l) = true :: (List.replicate a false ++ word l) := by simp [word]
    rw [this]; simp [ih]

theorem word_length (l : List ℕ) : (word l).length = l.length + l.sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have : word (a :: l) = true :: (List.replicate a false ++ word l) := by simp [word]
    rw [this]; simp [ih]; omega

theorem word_false (l : List ℕ) (h : false ∈ word l) : 0 < l.sum := by
  induction l with
  | nil => simp [word] at h
  | cons a l ih =>
    have : word (a :: l) = true :: (List.replicate a false ++ word l) := by simp [word]
    rw [this] at h
    simp only [List.mem_cons, List.mem_append, List.mem_replicate, List.sum_cons,
      Bool.false_eq_true, false_or] at h ⊢
    rcases h with h | h
    · omega
    · have := ih h; omega

def ord (s : F14.Side) (runs : List ℕ) : List ℕ := if s = .left then runs else runs.reverse

theorem runWord_eq (s : F14.Side) (runs : List ℕ) : runWord s runs = word (ord s runs) := rfl
theorem ord_length (s : F14.Side) (runs : List ℕ) : (ord s runs).length = runs.length := by
  unfold ord; split_ifs <;> simp
theorem ord_sum (s : F14.Side) (runs : List ℕ) : (ord s runs).sum = runs.sum := by
  unfold ord; split_ifs <;> simp

theorem run_ct (s : F14.Side) (runs : List ℕ) :
    ct (runWord s runs) (runWord s runs).length = runs.length := by
  rw [ct_total, runWord_eq, word_true, ord_length]
theorem run_length (s : F14.Side) (runs : List ℕ) :
    (runWord s runs).length = runs.length + runs.sum := by
  rw [runWord_eq, word_length, ord_length, ord_sum]

theorem run_RW {k q : ℕ} (D : Disk k) (E : Disk q) (s : F14.Side) {runs : List ℕ}
    (h : 0 < runs.length) (hk : k = runs.sum) (hq : runs.length ≤ q) :
    RW D E (runWord s runs) where
  pos := by rw [run_length]; omega
  first := by
    have h1 : 0 < (ord s runs).length := by rw [ord_length]; exact h
    have : ∀ l : List ℕ, 0 < l.length → (word l)[0]? = some true := by
      intro l hl
      cases l with
      | nil => simp at hl
      | cons a l => simp [word]
    have h2 := this _ h1
    exact (List.getElem?_eq_some_iff.1 h2).2
  inner i hi := by
    rw [hk, ← ord_sum s runs]
    refine word_false _ ?_
    have h1 : (runWord s runs)[i.val] = false := hi
    rw [← h1]; exact List.getElem_mem i.isLt
  outer := by rw [run_ct]; exact hq

#print axioms ring_join
end CriticalFK.P487
