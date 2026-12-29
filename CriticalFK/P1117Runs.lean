import CriticalFK.I01DefsBlockAtoms
import CriticalFK.P874Trace

/-! P1117: the runs counted in a ring panel are the runs of the face step, and
the discrepancy of a chunk is the sum of its runs minus its outer count. -/
noncomputable section
open Set
open scoped Classical BigOperators
namespace CriticalFK.P1117
open I01

/-- Base numbers along a word, when `a` true letters came before. -/
def ranks : ℕ → List Bool → List ℕ
  | _, [] => []
  | a, true :: v => a :: ranks (a+1) v
  | a, false :: v => (a-1) :: ranks a v

theorem ranks_eq (w : List Bool) : ∀ a, ranks a w =
    (List.finRange w.length).map fun i => a + (w.take (i.val+1)).count true - 1 := by
  induction w with
  | nil => intro a; rfl
  | cons b v ih =>
    intro a
    cases b
    · simp [ranks, ih, List.finRange_succ, Function.comp_def]
    · simp only [ranks, ih, List.length_cons, List.finRange_succ, List.map_cons, List.map_map]
      simp [Function.comp_def]

theorem ranks_false (r a : ℕ) (v : List Bool) :
    ranks (a+1) (List.replicate r false ++ v) = List.replicate r a ++ ranks (a+1) v := by
  induction r with
  | zero => rfl
  | succ r ih => simp [List.replicate_succ, ranks, ih]

def blocks (rs : List ℕ) : List Bool :=
  (rs.map (fun r => true :: List.replicate r false)).flatten

theorem count_ranks (rs : List ℕ) : ∀ a k, (ranks a (blocks rs)).count k =
    if a ≤ k ∧ k < a + rs.length then rs.getD (k-a) 0 + 1 else 0 := by
  induction rs with
  | nil => intro a k; simp [blocks, ranks]
  | cons r rs ih =>
    intro a k
    have h : blocks (r :: rs) = true :: (List.replicate r false ++ blocks rs) := by
      simp [blocks]
    rw [h, ranks, ranks_false, List.count_cons, List.count_append, List.count_replicate, ih]
    rcases lt_trichotomy k a with h | rfl | h
    · have h1 : ¬ (a+1 ≤ k ∧ k < a+1+rs.length) := by omega
      have h2 : ¬ (a ≤ k ∧ k < a+(r::rs).length) := by omega
      rw [ite_eq_right h1, ite_eq_right h2]
      simp [h.ne']
    · simp
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
      have e1 : a + d + 1 - a = d + 1 := by omega
      have e2 : a + d + 1 - (a+1) = d := by omega
      have e3 : ¬ a = a + d + 1 := by omega
      simp only [e1, e2, List.getD_cons_succ, List.length_cons, beq_iff_eq, e3, ite_false]
      by_cases hd : d < rs.length
      · rw [ite_eq_left (by omega), ite_eq_left (by omega)]; omega
      · rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Number of bases of a panel with a given outer number. -/
def fibre {n : ℕ+} {M : ST1.Decorated n} (r : RingPanel M) (k : ℕ) : ℕ :=
  ((List.finRange r.length).filter (fun j => r.baseIndex j = k)).length

theorem fibre_count (w : List Bool) (k : ℕ) :
    ((List.finRange w.length).filter
      (fun i => (w.take (i.val+1)).count true - 1 = k)).length = (ranks 0 w).count k := by
  rw [ranks_eq, List.count_eq_countP (a := k), List.countP_map, List.countP_eq_length_filter]
  congr 1
  apply List.filter_congr
  intro i _
  simp [Function.comp, beq_eq_decide]

theorem runWord_blocks (s : F14.Side) (runs : List ℕ) :
    runWord s runs = blocks (if s = .left then runs else runs.reverse) := rfl

theorem blocks_count (rs : List ℕ) : (blocks rs).count true = rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have h : blocks (r :: rs) = true :: (List.replicate r false ++ blocks rs) := by
      simp [blocks]
    rw [h, List.count_cons, List.count_append, ih]
    simp [List.count_replicate]

theorem take_count (s : F14.Side) (runs : List ℕ) (i : ℕ) :
    ((runWord s runs).take i).count true ≤ runs.length := by
  refine ((List.take_sublist _ _).count_le true).trans ?_
  rw [runWord_blocks, blocks_count]
  split_ifs <;> simp

theorem fibre_pos {n : ℕ+} {M : ST1.Decorated n} {p : Prop} (h : p)
    (f : p → RingPanel M) (g : ¬ p → RingPanel M) (k : ℕ) :
    fibre (dite p f g) k = fibre (f h) k := by rw [dite_eq_left h]

theorem fibre_neg {n : ℕ+} {M : ST1.Decorated n} {p : Prop} (h : ¬ p)
    (f : p → RingPanel M) (g : ¬ p → RingPanel M) (k : ℕ) :
    fibre (dite p f g) k = fibre (g h) k := by rw [dite_eq_right h]

theorem facePanel_eq {k : ℕ} {x : FiniteSample k} {z : PeelState (ST1.representative x.1.1)}
    {e : PeelEvent (ST1.representative x.1.1)} (h : IsPeelEvent x z e)
    {s : F14.Side} {runs : List ℕ} (hs : e.step = .face s runs) (n : ℕ) :
    fibre (facePanel x z e) n - 1 = runs.getD n 0 := by
  obtain ⟨-, -, -, -, h⟩ := h
  rcases e with ⟨st, ins, C, E⟩
  cases hs
  cases ins with
  | bridge => exact h.elim
  | face s' d r c =>
    obtain ⟨-, -, hF, -⟩ := h
    obtain ⟨-, -, -, e, hA, hD, hE, -⟩ := hF
    have hex : ∃ e, FacePanelIdentification x z s runs C E.disk e := ⟨e, hA, hD, hE⟩
    have hp : fibre (facePanel x z ⟨.face s runs, .face s' d r c, C, E⟩) n =
        ((List.finRange (runWord s runs).length).filter (fun i =>
          (if s = .left then ((runWord s runs).take (i.val+1)).count true - 1
            else runs.length-1-(((runWord s runs).take (i.val+1)).count true - 1)) = n)).length := by
      exact (fibre_pos hex _ _ n).trans rfl
    rw [hp]
    by_cases hl : s = .left
    · simp only [ite_eq_left hl]
      rw [fibre_count, runWord_blocks, ite_eq_left hl, count_ranks]
      by_cases hn : n < runs.length
      · simp [hn]
      · simp [hn]
    · simp only [ite_eq_right hl]
      by_cases hn : n < runs.length
      · have hc : ∀ i : Fin (runWord s runs).length,
            (decide (runs.length-1-(((runWord s runs).take (i.val+1)).count true - 1) = n)) =
            decide (((runWord s runs).take (i.val+1)).count true - 1 = runs.length-1-n) := by
          intro i
          have h1 := take_count s runs (i.val+1)
          apply decide_eq_decide.mpr
          omega
        simp only [hc]
        rw [fibre_count, runWord_blocks, ite_eq_right hl, count_ranks]
        have h2 : runs.length - 1 - n < runs.length := by omega
        have h3 : runs.length - 1 - (runs.length - 1 - n) = n := by omega
        simp [h2, h3, hn, List.getD_eq_getElem?_getD]
      · have h0 : (List.finRange (runWord s runs).length).filter (fun i =>
            runs.length-1-(((runWord s runs).take (i.val+1)).count true - 1) = n) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro i _
          have hpos : 0 < runs.length := by
            by_contra h0
            have : runs = [] := List.length_eq_zero_iff.mp (by omega)
            subst this
            exact absurd i.isLt (by simp [runWord])
          simp only [decide_eq_true_eq]
          omega
        rw [h0]
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hn)]

theorem slice_sum (runs : List ℕ) (a : ℕ) : ∀ c,
    ((List.range c).map fun k => runs.getD (a+k) 0).sum = ((runs.drop a).take c).sum := by
  intro c
  induction c with
  | zero => simp
  | succ c ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, List.take_add_one,
      List.sum_append, List.getElem?_drop]
    congr 1
    cases h : runs[a+c]? <;> simp [List.getD_eq_getElem?_getD, h]

/-- Counting a union of fibres, with one base removed from each. -/
theorem fibre_sum {n : ℕ+} {M : ST1.Decorated n} (r : RingPanel M) (a : ℕ) : ∀ c,
    ((List.finRange r.length).filter
      (fun i => a ≤ r.baseIndex i ∧ r.baseIndex i < a+c)).length =
      ((List.range c).map fun k => fibre r (a+k)).sum := by
  intro c
  induction c with
  | zero =>
    rw [List.filter_eq_nil_iff.mpr]
    · rfl
    · intro i _; simp only [decide_eq_true_eq]; omega
  | succ c ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ← ih]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, fibre]
    generalize List.finRange r.length = l
    induction l with
    | nil => rfl
    | cons i l ihl =>
      simp only [List.filter_cons, decide_eq_true_eq]
      by_cases h1 : r.baseIndex i = a + c
      · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left h1]
        simp only [List.length_cons, ihl]; omega
      · by_cases h2 : a ≤ r.baseIndex i ∧ r.baseIndex i < a + c
        · rw [ite_eq_left (by omega), ite_eq_left h2, ite_eq_right h1]
          simp only [List.length_cons, ihl]; omega
        · rw [ite_eq_right (by omega), ite_eq_right h2, ite_eq_right h1, ihl]

theorem sum_pred (f : ℕ → ℕ) (c : ℕ) (h : (∀ k < c, 1 ≤ f k) ∨ ∀ k, f k = 0) :
    ((List.range c).map fun k => f k - 1).sum = ((List.range c).map f).sum - c := by
  rcases h with h | h
  · induction c with
    | zero => rfl
    | succ c ih =>
      have h1 := h c (by omega)
      have h2 : c ≤ ((List.range c).map f).sum := by
        clear ih h1
        induction c with
        | zero => simp
        | succ c ih =>
          have := h c (by omega)
          have := ih fun k hk => h k (by omega)
          rw [List.range_succ, List.map_append, List.sum_append]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
      rw [List.range_succ, List.map_append, List.sum_append, List.map_append, List.sum_append,
        ih fun k hk => h k (by omega)]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  · have h0 : ((List.range c).map f).sum = 0 := by
      apply List.sum_eq_zero; intro a ha
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp ha
      exact h k
    rw [h0, Nat.zero_sub]
    apply List.sum_eq_zero; intro a ha
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp ha
    simp [h k]

/-- In a word with `N` true letters every outer number below `N` occurs. -/
theorem rank_occurs (w : List Bool) (n : ℕ) (hn : n < w.count true) :
    1 ≤ (ranks 0 w).count n := by
  suffices h : ∀ (v : List Bool) (a m : ℕ), a ≤ m → m < a + v.count true →
      1 ≤ (ranks a v).count m from h w 0 n (Nat.zero_le _) (by omega)
  intro v
  induction v with
  | nil => intro a m h1 h2; simp at h2; omega
  | cons b v ih =>
    intro a m h1 h2
    cases b
    · rw [ranks, List.count_cons]
      have := ih a m h1 (by simpa using h2)
      omega
    · rw [ranks, List.count_cons]
      by_cases hm : a = m
      · simp [hm]
      · have := ih (a+1) m (by omega) (by simp at h2; omega)
        omega

theorem central_fibre (x : PalmSample) :
    (∀ k < palmBlue x, 1 ≤ fibre (centralPanel x) k) ∨ ∀ k, fibre (centralPanel x) k = 0 := by
  unfold centralPanel
  dsimp only
  split
  · right; intro k; simp [fibre, emptyPanel]
  · rename_i q hq
    by_cases hex : ∃ e, RingInOriginal (markedLoop x) q.1 q.2.1 q.2.2 e
    · left
      intro k hk
      have h1 := rank_occurs (List.ofFn q.1.val) k
      have hc : (List.ofFn q.1.val).count true = palmBlue x := by
        have hc : ∀ {m : ℕ} (w : Fin m → Bool), (List.ofFn w).count true =
            (Finset.univ.filter (fun i => w i = true)).card := by
          intro m w
          induction m with
          | zero => simp
          | succ m ih =>
            rw [List.ofFn_succ, List.count_cons, ih, Fin.card_filter_univ_succ]
            cases h : w 0 <;> simp [Nat.add_comm]
        exact (hc _).trans q.1.property
      have h2 := h1 (by rw [hc]; exact hk)
      rw [← fibre_count] at h2
      refine h2.trans (le_of_eq ?_)
      refine Eq.trans ?_ (fibre_pos hex _ _ k).symm
      have hcast : ∀ (N : ℕ) (w : List Bool) (hN : w.length = N),
          ((List.finRange w.length).filter
            (fun i => (w.take (i.val+1)).count true - 1 = k)).length =
          ((List.finRange N).filter
            (fun i => (w.take (i.val+1)).count true - 1 = k)).length := by
        intro N w hN; subst hN; rfl
      exact hcast _ _ (List.length_ofFn)
    · right; intro k
      exact (fibre_neg hex _ _ k).trans rfl

end CriticalFK.P1117
