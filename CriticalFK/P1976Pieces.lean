import CriticalFK.P1903
import CriticalFK.P1864Det
import CriticalFK.P1724
import CriticalFK.P1944Defs

/-! P1976: **the new pieces of the branches are the cells of the second generation** (`shown_of`), deterministic part, on one sample. The context is `P212.Ctx`;
`P475.Kd` gives the constant of a positive piece; the labels of the full layer and the means of the sweep are both read from the field (`P211.Reads`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint Metric
open scoped Classical NNReal ENNReal
namespace CriticalFK.P1976
open P211 P212 P1903
open S10 hiding rationalPoint
open S05 hiding D
open P112 (Marks)

variable {d : S04.DiskState} {c : ℝ} {x : ℂ} {y : ℕ → ℂ} {h : Fld dWin}

/-- The labels of the full layer are read from the field. -/
def FullReads (c : ℝ) (h : Fld dWin) : Prop := ∀ n, CellIndex dWin (fullLayer dWin c h) n →
  P211.Reads (cell dWin (fullLayer dWin c h) n) ((fullLayer dWin c h).label n) (restrictField (cell dWin (fullLayer dWin c h) n) h)

abbrev grand (c : ℝ) (h : Fld dWin) (j i : ℕ) : HalfNode := ch (ch (rootNode dWin c h) j) i

section cells
variable (G : P212.Gen (rootNode dWin c h))
include G

theorem first_step {j : ℕ} (hj : CellIndex dWin (halfLayer dWin c h) j) : nextHalf c (rootNode dWin c h) j = ch (rootNode dWin c h) j := by
  have hmj : (ch (rootNode dWin c h) j).mean = c - 1 ∨ (ch (rootNode dWin c h) j).mean = c + 1 := child_mean G.nice.1 hj
  exact next_ch rfl rfl hj (by rcases hmj with e | e <;> rw [e] <;> intro h <;> linarith) (by rcases hmj with e | e <;> rw [e] <;> intro h <;> linarith)

/-- The node of a word of length two, live or finished. -/
theorem word {j i : ℕ} (hj : CellIndex dWin (halfLayer dWin c h) j)
    (hi : CellIndex (ch (rootNode dWin c h) j).domain (HL (ch (rootNode dWin c h) j)) i) :
    (sweepNode dWin c h [j, i]).present = true ∧ (sweepNode dWin c h [j, i]).domain = (grand c h j i).domain ∧
      (sweepNode dWin c h [j, i]).mean = (grand c h j i).mean := by
  have e : sweepNode dWin c h [j, i] = nextHalf c (ch (rootNode dWin c h) j) i := by
    show nextHalf c (nextHalf c (rootNode dWin c h) j) i = _
    rw [first_step G hj]
  rw [e]
  exact ⟨decide_eq_true ⟨rfl, rfl, hi⟩, rfl, rfl⟩

/-- A node of length two which is present is a cell of the second generation. -/
theorem word_cell {s : List ℕ} (hs : s.length = 2) (hp : (sweepNode dWin c h s).present = true) :
    ∃ j i, CellIndex dWin (halfLayer dWin c h) j ∧ CellIndex (ch (rootNode dWin c h) j).domain (HL (ch (rootNode dWin c h) j)) i ∧ s = [j, i] := by
  obtain ⟨j, i, rfl⟩ := List.length_eq_two.1 hs
  have hp' : (nextHalf c (nextHalf c (rootNode dWin c h) j) i).present = true := hp
  have h1 := of_decide_eq_true hp'
  have h2 : CellIndex dWin (halfLayer dWin c h) j := (of_decide_eq_true (h1.1 : (nextHalf c (rootNode dWin c h) j).present = true)).2.2
  refine ⟨j, i, h2, ?_, rfl⟩
  have := h1.2.2
  rwa [first_step G h2] at this

/-- **The label of a finished cell is its mean.** -/
theorem label_mean (R : FullReads c h) {j i n : ℕ} (hj : CellIndex dWin (halfLayer dWin c h) j)
    (hi : CellIndex (ch (rootNode dWin c h) j).domain (HL (ch (rootNode dWin c h) j)) i) (hn : CellIndex dWin (fullLayer dWin c h) n)
    (e : (grand c h j i).domain = cell dWin (fullLayer dWin c h) n) : (fullLayer dWin c h).label n = (grand c h j i).mean * heightGap := by
  have h1 : P211.Reads (grand c h j i).domain ((grand c h j i).mean * heightGap) (grand c h j i).field := (G.grand j i hj hi).read
  have hle : (grand c h j i).domain ≤ (ch (rootNode dWin c h) j).domain := P202.cell_le' _ _ _
  have hf : (grand c h j i).field = restrictField (grand c h j i).domain h := Lib.N21_2.restrictField_trans hle (P202.cell_le' _ _ _) h
  have h2 := R n hn
  rw [hf, e] at h1
  have hD : IsPreconnected (points (cell dWin (fullLayer dWin c h) n)) := P211.cell_preconn _ _ _
  have hb : Bornology.IsBounded (points (cell dWin (fullLayer dWin c h) n)) := G.bdd.subset (P202.cell_le' _ _ _)
  have h3 := P211.reads_unique (s := 0) hb ⟨_, P211.cell_nonempty hn⟩ hD
    (InteractingSLE.GFF.zbAdmissible_mono (P202.cell_le' _ _ _) P1864.disk_adm) h1 (by
    have e0 : shift (restrictField (cell dWin (fullLayer dWin c h) n) h) 0 = restrictField (cell dWin (fullLayer dWin c h) n) h := by
      refine DFunLike.ext _ _ fun φ => ?_
      rw [Lib.N25_2Pin.shift_apply, zero_mul, add_zero]
    rw [e0]; exact h2)
  rw [h3, add_zero]
end cells

theorem off_drawn {W : Set ℂ} (X : Ctx d c x y h) {j i : ℕ} (k : ℕ) (e : W = points (grand c h j i).domain) : W ⊆ D \ FS c x y h k := by
  subst e
  exact fun w hw => ⟨(grand_off X.G hw).1, fun q => (grand_off X.G hw).2 (X.fs_sub k q)⟩

/-- **A positive piece is a finished cell of the second generation**, and its label is the mean. -/
theorem pos_down (X : Ctx d c x y h) (R : FullReads c h) {j k : ℕ} {b : PinchDisk S05.D}
    (hb : (fullFanBranch d c x (y j) h).exploration.offspring k = some b) {n : ℕ} (hn : CellIndex dWin (fullLayer dWin c h) n)
    (e : childDomain b = points (cell dWin (fullLayer dWin c h) n)) : ∃ s : List ℕ, s.length = 2 ∧ (sweepNode dWin c h s).present = true ∧
      points (sweepNode dWin c h s).domain = childDomain b ∧ (sweepNode dWin c h s).mean * heightGap = (fullLayer dWin c h).label n := by
  obtain ⟨s, B, -⟩ := off_born (X.mark j) (X.gen j) hb
  have hz := B.probe
  have e1 := born_piece X B hz
  obtain ⟨j', i', hj', hi', hsub⟩ := P211.locate (N := rootNode dWin c h) X.G.nice.5 hn
  have hsub' : childDomain b ⊆ points (grand c h j' i').domain := e ▸ hsub
  have hW : points (grand c h j' i').domain = childDomain b := by
    refine Subset.antisymm ?_ hsub'
    rw [← e1]
    exact piece_max (P211.cell_preconn _ _ _) (hsub' hz) (off_drawn X j rfl)
  obtain ⟨w1, w2, w3⟩ := word X.G hj' hi'
  refine ⟨[j', i'], rfl, w1, by rw [w2]; exact hW, ?_⟩
  rw [w3]
  exact (label_mean X.G R hj' hi' hn (TopologicalSpace.Opens.ext (hW.trans e))).symm

/-- **Every cell of the second generation is a piece of a branch.** -/
theorem captured (X : Ctx d c x y h) {j' i' : ℕ} (hj' : CellIndex dWin (halfLayer dWin c h) j')
    (hi' : CellIndex (ch (rootNode dWin c h) j').domain (HL (ch (rootNode dWin c h) j')) i') :
    ∃ j i b, (fullFanBranch d c x (y j) h).exploration.offspring i = some b ∧ childDomain b = points (grand c h j' i').domain := by
  set W := points (grand c h j' i').domain with hWd
  have hWo : IsOpen W := (grand c h j' i').domain.isOpen
  have hWp : IsPreconnected W := P211.cell_preconn _ _ _
  have hWin : closure W ⊆ D := grand_inside X.G X.ret hj' hi'
  have hWoff : W ⊆ D \ drawnHalfLayers dWin c h 2 := grand_off X.G
  obtain ⟨z, hz⟩ : W.Nonempty := ⟨_, P211.cell_nonempty hi'⟩
  have hbd : Bornology.IsBounded W := (isBounded_ball : Bornology.IsBounded (ball (0 : ℂ) 1)).subset (subset_closure.trans hWin)
  have hfr : frontier W ⊆ drawnHalfLayers dWin c h 2 := by
    rw [drawn_two X.G.nice.1]
    exact fun w hw => subset_closure (Or.inr (Or.inr (mem_iUnion₂.2 ⟨j', hj',
      P211.frontier_cell (X.G.child j' hj').1.1.A.frontier i' hw⟩)))
  obtain ⟨N₀, hN₀⟩ := X.stab _ hbd.isCompact_closure hWin
  set N := max N₀ 1 with hN
  have hfrN : frontier W ⊆ ⋃ k ∈ Finset.range N, FS c x y h k := by
    intro w hw
    have h1 : w ∈ testedFullTrace d c x y h N ∩ closure W := by
      rw [hN₀ N (le_max_left _ _)]; exact ⟨hfr hw, frontier_subset_closure hw⟩
    have h2 := h1.1
    rw [X.tested] at h2
    exact h2.resolve_left (fr_off (hWin h1.2))
  have hoffj : ∀ j, W ⊆ D \ FS c x y h j := fun j => off_drawn X j hWd
  obtain ⟨j, -, hpj⟩ := piece_one (R := FS c x y h)
    (fun i j hij => apart_found (X.on i) (X.on j) X.loops (X.sep i j hij)) (hWoff hz).1
    (lt_of_lt_of_le one_pos (le_max_right N₀ 1)) fun j _ => (hoffj j hz).2
  have hpW : piece (FS c x y h j) z = W := by
    rw [hpj]
    refine piece_eq hWp hWo (fun w hw => ⟨(hWoff hw).1, fun k => ?_⟩) hfrN hz
    obtain ⟨k, -, h1⟩ := mem_iUnion₂.1 k
    exact (hoffj k hw).2 h1
  obtain ⟨s, B⟩ := (X.tour j).born (X.mark j) (X.gen j) (hoffj j hz) (by rw [hpW]; exact hWin)
  rw [hpW] at B
  obtain ⟨i, b, hb, hdom, -, -⟩ := B.off (X.mark j) (X.gen j)
  exact ⟨j, i, b, hb, hdom⟩

/-- Two nodes of length two with one domain are one node. -/
theorem same_word {s t : List ℕ} (hs : s.length = 2) (ht : t.length = 2) (ps : (sweepNode dWin c h s).present = true) (pt : (sweepNode dWin c h t).present = true)
    (hn : (points (sweepNode dWin c h s).domain).Nonempty) (e : points (sweepNode dWin c h s).domain = points (sweepNode dWin c h t).domain) : s = t := by
  obtain ⟨z, hz⟩ := hn
  exact P214.sweepNode_address_unique dWin c h s t (hs.trans ht.symm) ps pt z hz (e ▸ hz)

/-- **One sample.** -/
theorem pieces_of (X : Ctx d 0 x y h) (R : FullReads 0 h) (K : ∀ j, P475.Kd 0 (fullFanBranch d 0 x (y j) h) h) :
    (∀ j k b, (fullFanBranch d 0 x (y j) h).exploration.offspring k = some b → P1944.NewPiece x b →
      ∃ s : List ℕ, s.length = 2 ∧ (sweepNode dWin 0 h s).present = true ∧ points (sweepNode dWin 0 h s).domain = childDomain b ∧
        (sweepNode dWin 0 h s).mean * heightGap = S44.cutConst 0 b) ∧
    ∀ s : List ℕ, s.length = 2 → (sweepNode dWin 0 h s).present = true → ∃ j k b,
      (fullFanBranch d 0 x (y j) h).exploration.offspring k = some b ∧ P1944.NewPiece x b ∧
        points (sweepNode dWin 0 h s).domain = childDomain b ∧ (sweepNode dWin 0 h s).mean * heightGap = S44.cutConst 0 b := by
  have down : ∀ j k b, (fullFanBranch d 0 x (y j) h).exploration.offspring k = some b → P1944.NewPiece x b →
      ∃ s : List ℕ, s.length = 2 ∧ (sweepNode dWin 0 h s).present = true ∧ points (sweepNode dWin 0 h s).domain = childDomain b ∧
        (sweepNode dWin 0 h s).mean * heightGap = S44.cutConst 0 b := by
    intro j k b hb hnew
    cases hp : b.positive with
    | false =>
      obtain ⟨a, ha, hR, e, -⟩ := X.converse j k b hb hp (hnew.resolve_left (by rw [hp]; decide))
      exact ⟨a, ha, hR.2.2.1, e.symm, by rw [hR.2.2.2, zero_mul, P1724.const_neg hp]⟩
    | true =>
      obtain ⟨n, hn, e⟩ := (K j).pos k b hb hp
      have et : P475.tv dWin 0 h = fullLayer dWin 0 h := by show twoValued _ _ _ _ _ = twoValued _ (0 * heightGap) _ _ _; rw [zero_mul]
      rw [et] at hn e
      have e1 : childDomain b = points (cell dWin (fullLayer dWin 0 h) n) := by
        have := congrArg Prod.fst e
        rw [pD] at this; exact this
      obtain ⟨s, a1, a2, a3, a4⟩ := pos_down X R hb hn e1
      exact ⟨s, a1, a2, a3, a4.trans (congrArg Prod.snd e).symm⟩
  refine ⟨down, fun s hs hp => ?_⟩
  obtain ⟨j', i', hj', hi', rfl⟩ := word_cell X.G hs hp
  obtain ⟨w1, w2, w3⟩ := word X.G hj' hi'
  obtain ⟨j, k, b, hb, e⟩ := captured X hj' hi'
  have hne : (points (sweepNode dWin 0 h [j', i']).domain).Nonempty := by rw [w2]; exact ⟨_, P211.cell_nonempty hi'⟩
  have hnew : P1944.NewPiece x b := Or.inr (by rw [e]; exact no_arc (X.mark 0).1 (grand_inside X.G X.ret hj' hi'))
  obtain ⟨t, t1, t2, t3, t4⟩ := down j k b hb hnew
  obtain rfl := same_word hs t1 w1 t2 hne (by rw [t3, w2, e])
  exact ⟨j, k, b, hb, hnew, t3, t4⟩

end CriticalFK.P1976
