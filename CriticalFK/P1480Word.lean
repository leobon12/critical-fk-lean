import CriticalFK.P1377Plan
import CriticalFK.P1351
import CriticalFK.P1312Step
import CriticalFK.P1117Runs
import CriticalFK.P1172Caller

/-! P1480: a boundary slot of the disk inside an exposed ring sits on one letter of the ring word. The outer base
number of this letter is found from the sums of the runs. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1480
open I01 S03 ST1 P1117

/-- The inner letter number `r` of a word of runs, with its outer number `k`. -/
theorem letter_find (l : List ℕ) : ∀ r < l.sum, ∃ i, ∃ h : i < (blocks l).length, (blocks l)[i] = false ∧
    ((blocks l).take i).count false = r ∧ ∃ k < l.length, ((blocks l).take (i+1)).count true = k + 1 ∧
      (l.take k).sum ≤ r ∧ r < (l.take (k+1)).sum := by
  induction l with
  | nil => intro r h; simp at h
  | cons a l ih =>
    intro r hr
    have hb : blocks (a :: l) = true :: (List.replicate a false ++ blocks l) := by simp [blocks]
    by_cases h : r < a
    · refine ⟨r+1, by simp [hb]; omega, ?_, ?_, 0, by simp, ?_, by simp, by simpa using h⟩
      · simp only [hb, List.getElem_cons_succ]
        rw [List.getElem_append_left (by simpa using h)]; simp
      · rw [hb, List.take_succ_cons, List.take_append_of_le_length (by simp; omega), List.take_replicate]
        simp; omega
      · rw [hb, List.take_succ_cons, List.take_append_of_le_length (by simp; omega), List.take_replicate]
        simp [List.count_replicate]
    · simp only [List.sum_cons] at hr
      obtain ⟨i, h1, h2, h3, k, h4, h5, h6, h7⟩ := ih (r - a) (by omega)
      have ht : ∀ m, (blocks (a :: l)).take (a + 1 + m) = true :: (List.replicate a false ++ (blocks l).take m) := by
        intro m
        rw [hb, show a + 1 + m = (a + m) + 1 by omega, List.take_succ_cons, List.take_append]
        simp
      refine ⟨a + 1 + i, by simp [hb]; omega, ?_, ?_, k + 1, by simp; omega, ?_, ?_, ?_⟩
      · have : (blocks (a :: l))[a + 1 + i]? = some false := by
          rw [hb, show a + 1 + i = (a + i) + 1 by omega, List.getElem?_cons_succ, List.getElem?_append_right (by simp)]
          simp [h1, h2]
        exact (List.getElem?_eq_some_iff.1 this).2
      · rw [ht]; simp [List.count_append, h3]; omega
      · rw [add_assoc (a+1), ht]; simp [List.count_append, List.count_replicate, h5]
      · simp only [List.take_succ_cons, List.sum_cons]; omega
      · simp only [List.take_succ_cons, List.sum_cons]; omega

/-- The outer number `o` of the inner base `r` of the ring word, in the numbering of `facePanel`. -/
def Over (s : F14.Side) (runs : List ℕ) (r o : ℕ) : Prop :=
  if s = .left then (runs.take o).sum ≤ r ∧ r < (runs.take (o+1)).sum
  else (runs.drop (o+1)).sum ≤ r ∧ r < (runs.drop o).sum

theorem word_letter (s : F14.Side) (runs : List ℕ) {r : ℕ} (hr : r < runs.sum) :
    ∃ i : Fin (runWord s runs).length, (runWord s runs)[i] = false ∧
      (((runWord s runs).take i.val).filter (fun b => b == (runWord s runs)[i])).length = r ∧
      ∃ o < runs.length, P1351.baseAt s runs i = o ∧ Over s runs r o := by
  have hc : ∀ (w : List Bool), (w.filter (fun b => b == false)).length = w.count false := fun w => by
    rw [List.count, List.countP_eq_length_filter]
  by_cases hs : s = .left
  · have hw : runWord s runs = blocks runs := by rw [runWord_blocks, ite_eq_left hs]
    obtain ⟨i, h1, h2, h3, k, h4, h5, h6, h7⟩ := letter_find runs r hr
    have hi : i < (runWord s runs).length := hw ▸ h1
    refine ⟨⟨i, hi⟩, by simpa only [Fin.getElem_fin, hw] using h2, ?_, k, h4, ?_, ?_⟩
    · have : (runWord s runs)[(⟨i, hi⟩ : Fin _)] = false := by simpa only [Fin.getElem_fin, hw] using h2
      rw [this, hc]; dsimp only; rw [hw]; exact h3
    · unfold P1351.baseAt; rw [ite_eq_left hs]; dsimp only; rw [hw]; omega
    · unfold Over; rw [ite_eq_left hs]; exact ⟨h6, h7⟩
  · have hw : runWord s runs = blocks runs.reverse := by rw [runWord_blocks, ite_eq_right hs]
    obtain ⟨i, h1, h2, h3, k, h4, h5, h6, h7⟩ := letter_find runs.reverse r (by simpa using hr)
    rw [List.length_reverse] at h4
    have hi : i < (runWord s runs).length := hw ▸ h1
    refine ⟨⟨i, hi⟩, by simpa only [Fin.getElem_fin, hw] using h2, ?_, runs.length - 1 - k, by omega, ?_, ?_⟩
    · have : (runWord s runs)[(⟨i, hi⟩ : Fin _)] = false := by simpa only [Fin.getElem_fin, hw] using h2
      rw [this, hc]; dsimp only; rw [hw]; exact h3
    · unfold P1351.baseAt; rw [ite_eq_right hs]; dsimp only; rw [hw]; omega
    · unfold Over; rw [ite_eq_right hs]
      rw [List.take_reverse, List.sum_reverse] at h6 h7
      rw [show runs.length - 1 - k + 1 = runs.length - k by omega, show runs.length - 1 - k = runs.length - (k+1) by omega]
      exact ⟨h6, h7⟩

/-- The letter under a slot of the child of a face step. -/
theorem slot_letter {k : ℕ} {x : FiniteSample k} {z : PeelState (representative x.1.1)}
    {a : PeelEvent (representative x.1.1)} (ha : IsPeelEvent x z a) {s : F14.Side} {runs : List ℕ}
    (hs : a.step = .face s runs) (hp : 0 < a.child.filling.1) {i : ℕ} (hi : i < a.child.filling.1) :
    ∃ m : Fin (runWord s runs).length, (runWord s runs)[m] = false ∧
      faceBase a.child.filling.2 a.after.disk.filling.2 (runWord s runs) m =
        some (.inl (.inl (.inl (P656.slotDart a.child hp i)))) ∧
      ∃ o < runs.length, P1351.baseAt s runs m = o ∧ Over s runs ((a.child.filling.1 - i) % a.child.filling.1) o := by
  have hsum : runs.sum = a.child.filling.1 := (P1172.event_face ha hs).2.1
  set r := (a.child.filling.1 - i) % a.child.filling.1 with hr
  have hrp : r < a.child.filling.1 := Nat.mod_lt _ hp
  obtain ⟨m, h1, h2, h3⟩ := word_letter s runs (r := r) (by omega)
  refine ⟨m, h1, ?_, h3⟩
  have hsl := P656.slotDart_spec a.child hp i
  have hidx : (a.child.filling.1 - r) % a.child.filling.1 = i := by
    rcases Nat.eq_zero_or_pos i with h | h
    · rw [hr, h]; simp
    · rw [hr, Nat.mod_eq_of_lt (by omega : a.child.filling.1 - i < _), Nat.sub_sub_self hi.le, Nat.mod_eq_of_lt hi]
  unfold faceBase
  dsimp only
  rw [h2, hidx, ite_eq_right (by rw [h1]; simp), hsl]; rfl

/-- **A slot of the child of a face step lies on the ring, over the outer base which the runs give.** -/
theorem slot_over {k : ℕ} {x : FiniteSample k} {z : PeelState (representative x.1.1)}
    {a : PeelEvent (representative x.1.1)} (hz : P872.Exact z.disk) (ha : IsPeelEvent x z a) {s : F14.Side} {runs : List ℕ}
    (hs : a.step = .face s runs) {i : ℕ} (hi : i < a.child.filling.1) {t : ℕ} (ht : a.child.boundary[i]? = some t) :
    ∃ o < runs.length, Over s runs ((a.child.filling.1 - i) % a.child.filling.1) o ∧
      P1312.Lies (representative x.1.1) ((facePanel x z a).slice o (o+1)) t := by
  have hp : 0 < a.child.filling.1 := by omega
  have hx : ∃ e, FacePanelIdentification x z s runs a.child a.after.disk e := by
    obtain ⟨-, -, -, e, h1, h2, h3, -⟩ := P1172.event_face ha hs
    exact ⟨e, h1, h2, h3⟩
  obtain ⟨m, h1, hfb, o, h3, h4, h5⟩ := slot_letter ha hs hp hi
  refine ⟨o, h3, h5, ?_⟩
  have ht' := Option.some.inj (ht.symm.trans (P656.boundary_get a.child hi))
  have hpanel : facePanel x z a = ⟨(runWord s runs).length, runs.length,
      (fun i => P1351.baseAt s runs i),
      (fun i => crossedFlag (z.disk.dart (hx.choose (.inr (i, (runWord s runs)[i]))))),
      (fun i => (faceBase a.child.filling.2 a.after.disk.filling.2 (runWord s runs) i).map
        (fun b => sideNumber (z.disk.dart (hx.choose b)))),
      (fun i => (runWord s runs)[i])⟩ := by
    unfold facePanel
    rw [hs]
    exact dite_eq_left hx
  have key : ∃ m' : Fin (facePanel x z a).length, (facePanel x z a).baseIndex m' = o ∧ (facePanel x z a).label m' = some t := by
    rw [hpanel]
    refine ⟨m, h4, ?_⟩
    dsimp only
    rw [hfb, Option.map_some, ← hx.choose_spec.2.1, ht']
  obtain ⟨m', k1, k2⟩ := key
  exact P1312.panel_label hz k1.ge (by omega) k2

/-- A point of a slice belongs to one base. -/
theorem slice_point {n : ℕ+} {M : Decorated n} {R : RingPanel M} {lo hi : ℕ} {y} (h : y ∈ R.slice lo hi) :
    ∃ o, lo ≤ o ∧ o < hi ∧ y ∈ R.slice o (o+1) := by
  obtain ⟨t, ⟨i, h1, h2, u, h3, h4⟩, hy⟩ := mem_iUnion₂.1 h
  exact ⟨R.baseIndex i, h1, h2, mem_iUnion₂.2 ⟨t, ⟨i, le_rfl, by omega, u, h3, h4⟩, hy⟩⟩

theorem slice_mono {n : ℕ+} {M : Decorated n} {R : RingPanel M} {lo hi lo' hi' : ℕ} (h1 : lo' ≤ lo) (h2 : hi ≤ hi') :
    R.slice lo hi ⊆ R.slice lo' hi' := by
  intro y h
  obtain ⟨t, ⟨i, k1, k2, h⟩, hy⟩ := mem_iUnion₂.1 h
  exact mem_iUnion₂.2 ⟨t, ⟨i, h1.trans k1, k2.trans_le h2, h⟩, hy⟩

end CriticalFK.P1480
#print axioms CriticalFK.P1480.slot_over
