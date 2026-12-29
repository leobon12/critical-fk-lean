import CriticalFK.P1587Size
import CriticalFK.P1587Places
import CriticalFK.P560Subtrees

/-! P1587: entries and pieces of a block which is one terminal at time zero, at finite sizes. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P1587
open I01 P865 P872 P873

section Layout
variable {c : FiniteChartCode} {i : ℕ} (hr : c.rows = [[.terminal i]])
include hr

theorem disks_length (b : Fin c.blocks) (a : BlockAtom c b) : (blockDisks a).length = 1 := by
  have h1 : (compiledLayout c b).terminals.length = 1 := by rw [terminals_one (row_eq hr b)]; rfl
  have h2 : (compiledLayout c b).sweeps.length = 0 := by rw [sweeps_nil (row_eq hr b)]; rfl
  have h3 : List.finRange (compiledLayout c b).sweeps.length = [] := by
    rw [← List.length_eq_zero_iff, List.length_finRange, h2]
  unfold blockDisks
  rw [List.length_append, List.length_ofFn, List.length_mergeSort, h3]
  simpa using h1

theorem disk_zero (b : Fin c.blocks) (a : BlockAtom c b) : (blockDiskAt a 0).2 = (false,0,0) := by
  have h1 : (compiledLayout c b).terminals.length = 1 := by rw [terminals_one (row_eq hr b)]; rfl
  unfold blockDiskAt blockDisks
  rw [List.getElem?_append_left (by rw [List.length_ofFn, h1]; exact one_pos),
    List.getElem?_ofFn, dite_eq_left (by rw [h1]; exact one_pos)]
  rfl

theorem entry_zero (b : Fin c.blocks) (x : PalmSample) (P : ℝ) (m : MosaicMarks) :
    cutEntry c x P m (some b) 0 = ((finiteMosaicPieces x P c.key.requests m)[i]?).bind (terminalEntry x) := by
  change blockEntry c b x P m 0 = _
  unfold blockEntry
  rw [ite_eq_right (by rw [disks_length hr]; omega)]
  dsimp only
  rw [disk_zero hr]
  simp only [Bool.false_eq_true, ite_false, terminals_one (row_eq hr b)]
  rfl

theorem entry_succ (b : Fin c.blocks) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (k : ℕ) :
    cutEntry c x P m (some b) (k+1) = none := by
  change blockEntry c b x P m (k+1) = _
  unfold blockEntry
  rw [ite_eq_left (by rw [disks_length hr]; omega)]

theorem sign_zero (b : Fin c.blocks) (x : PalmSample) (P : ℝ) (m : MosaicMarks) :
    cutSign c x P m (some b) 0 = ((finiteMosaicPieces x P c.key.requests m)[i]?).bind (terminalSign x) := by
  unfold cutSign
  dsimp only
  rw [ite_eq_right (by rw [disks_length hr]; omega), disk_zero hr]
  simp only [Bool.false_eq_true, ite_false, terminals_one (row_eq hr b)]
  rfl

theorem sign_succ (b : Fin c.blocks) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (k : ℕ) :
    cutSign c x P m (some b) (k+1) = none := by
  unfold cutSign
  dsimp only
  rw [ite_eq_left (by rw [disks_length hr]; omega)]

end Layout

section Terminal
variable {x : PalmSample} {P : ℝ} {m : MosaicMarks} {h i : ℕ} {n : S12.Address}
  {d : FanCaller (ST1.representative x.2.1.1.1)}

theorem terminal_piece (hi : (mosaicRequests h)[i]? = some (.terminal n .start)) :
    (finiteMosaicPieces x P h m)[i]? = some (P874.stopPiece x n .start 0) := by
  rw [P874.pieces_get, hi, Option.map_some, P874.read_start]

theorem terminal_cell (hd : mosaicCaller x n = some d) :
    (P874.stopPiece x n .start 0).cell = d.disk.cell := by
  rw [P874.stop_cell (P874.requestState_zero hd)]
  rfl

theorem terminal_entry (hd : mosaicCaller x n = some d) (hf : d.fresh = true) :
    terminalEntry x (P874.stopPiece x n .start 0) = some d := by
  have h1 : (P874.stopPiece x n .start 0).terminalCell.isSome = true := by
    have h2 : (P874.stopPiece x n .start 0).after = some _ := P874.requestState_zero hd
    simp only [MosaicPiece.terminalCell, h2]
    rfl
  obtain ⟨D,hD⟩ := Option.isSome_iff_exists.1 h1
  have h3 : mosaicCaller x (P874.stopPiece x n .start 0).request.address = some d := hd
  unfold terminalEntry
  rw [h3, hD]
  simp only [bind, Option.bind_some]
  exact ite_eq_left ⟨rfl,hf⟩

theorem terminal_sign (hd : mosaicCaller x n = some d) :
    terminalSign x (P874.stopPiece x n .start 0) = some (d.positive,callerDirection x.2.1 d) := by
  change ((mosaicCaller x n)).map _ = _
  rw [hd]; rfl

end Terminal

/-- Positive callers are fresh. -/
theorem fresh_of_positive {x : PalmSample} {a : S12.Address} {d : FanCaller (ST1.representative x.2.1.1.1)}
    (h : mosaicCaller x a = some d) (hp : d.positive = true) : d.fresh = true := by
  have key : ∀ (l : S12.Address) (c d : FanCaller (ST1.representative x.2.1.1.1)),
      (c.positive = true → c.fresh = true) → descendMosaicCaller x c l = some d →
        d.positive = true → d.fresh = true := by
    intro l
    induction l with
    | nil => intro c d hc h; cases Option.some.inj h; exact hc
    | cons k l ih =>
      intro c d hc h
      unfold descendMosaicCaller at h
      obtain ⟨⟨f,q,r⟩,-,h⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at h
      split_ifs at h
      obtain ⟨j,-,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨e,he,h⟩ := Option.bind_eq_some_iff.mp h
      refine ih _ d (fun hp => ?_) h
      cases hs : e.step with
      | face _ _ => simp only [detachedCaller, hs]; rfl
      | bridge _ _ =>
        simp only [detachedCaller, hs] at hp
        split_ifs at hp
        cases hp
  unfold mosaicCaller at h
  obtain ⟨pair,-,h⟩ := Option.bind_eq_some_iff.mp h
  rcases a with _ | ⟨_ | k,l⟩
  · cases Option.some.inj h; rfl
  · exact key l _ d (fun _ => rfl) h hp
  · exact key (k :: l) _ d (fun _ => rfl) h hp

section Cut
variable {c : FiniteChartCode} {i : ℕ} {n : S12.Address} {x : PalmSample} {P : ℝ} {m : MosaicMarks}
  {a : S12.Address} {d : FanCaller (ST1.representative x.2.1.1.1)}

/-- **The cut at the disk**: the fresh caller itself, with its own continuation tree. -/
theorem cut_modes (hr : c.rows = [[.terminal i]]) (hi : (P865.reqs c)[i]? = some (.terminal n .start))
    (hd : mosaicCaller x n = some d) (hp : d.positive = true) (b : Fin c.blocks) (k : ℕ) :
    (finiteChartCut c x P m).2.1 (some b) k =
      if k = 0 then (true,(d.positive,callerDirection x.2.1 d),freshMode.2.2) else freshMode := by
  have hf := fresh_of_positive hd hp
  cases k with
  | zero =>
    change signedMode (cutSign c x P m (some b) 0)
      (((cutEntry c x P m (some b) 0).map (callerMode x.2.1)).getD freshMode) = _
    rw [entry_zero hr, sign_zero hr, terminal_piece hi, Option.bind_some, Option.bind_some,
      terminal_entry hd hf, terminal_sign hd]
    simp [signedMode, callerMode, hf]
  | succ k =>
    change signedMode (cutSign c x P m (some b) (k+1))
      (((cutEntry c x P m (some b) (k+1)).map (callerMode x.2.1)).getD freshMode) = _
    rw [entry_succ hr, sign_succ hr]
    rfl

theorem cut_trees (hr : c.rows = [[.terminal i]]) (hi : (P865.reqs c)[i]? = some (.terminal n .start))
    (hd : mosaicCaller x n = some d) (hp : d.positive = true) (b : Fin c.blocks) (k : ℕ) :
    (finiteChartCut c x P m).2.2 (some b) k =
      if k = 0 then callerTree x.2.1 d P (pairAreaUnit P) else S12.emptyPrimary := by
  cases k with
  | zero =>
    change ((cutEntry c x P m (some b) 0).map _).getD _ = _
    rw [entry_zero hr, terminal_piece hi, Option.bind_some, terminal_entry hd (fresh_of_positive hd hp)]
    rfl
  | succ k =>
    change ((cutEntry c x P m (some b) (k+1)).map _).getD _ = _
    rw [entry_succ hr]
    rfl

/-- The refined pieces of the block at a finite size. -/
theorem refined_cells (hr : c.rows = [[.terminal i]]) (hg : c.groups = [[i]])
    (hi : (P865.reqs c)[i]? = some (.terminal n .start))
    (hd : mosaicCaller x n = some d) (hp : d.positive = true) (b : Fin c.blocks) (r : RefineCode) :
    refinedCell c b x P m r = match r with
      | .inl (k,e) => if k = 0 then ((descendCaller x.2.1 d e).map (·.disk.cell)).getD ∅ else ∅
      | .inr (k,_,_) => if k = 0 then d.disk.cell else ∅ := by
  have hb : b.val = 0 := by
    have h1 : c.blocks = 1 := by change c.rows.length = 1; rw [hr]; rfl
    have := b.2; omega
  rcases r with ⟨k,e⟩ | ⟨k,s,t⟩
  · cases k with
    | zero =>
      simp only [refinedCell, ite_true]
      rw [entry_zero hr, terminal_piece hi, Option.bind_some, terminal_entry hd (fresh_of_positive hd hp)]
      rfl
    | succ k =>
      simp only [refinedCell]
      rw [entry_succ hr]
      rfl
  · cases k with
    | zero =>
      have h1 : blockPiece c b x P m 0 = some (P874.stopPiece x n .start 0) := by
        unfold blockPiece
        simp only [hg, hb, List.getD_cons_zero, List.getElem?_cons_zero, bind, Option.bind_some]
        exact terminal_piece hi
      simp only [refinedCell, h1, ite_true, Option.map_some, Option.getD_some]
      exact terminal_cell hd
    | succ k =>
      have h1 : blockPiece c b x P m (k+1) = none := by
        unfold blockPiece
        simp [hg, hb]
      simp only [refinedCell, h1]
      rfl

/-- The flags outside of the cell of the caller a. -/
def flagsOutside (x : PalmSample) (a : S12.Address) :
    Set (ST1.FlagSphere (ST1.representative x.2.1.1.1).1.val) :=
  ⋃ t : ST1.Flag (ST4.size x.1), ⋃ (_ : ∃ c, finiteCaller x a = some c ∧
      ¬ Set.range (ST1.flagInclusion (ST1.representative x.2.1.1.1).1.val t) ⊆ c.disk.cell),
    Set.range (ST1.flagInclusion (ST1.representative x.2.1.1.1).1.val t)

theorem uncovered_subset (hr : c.rows = [[.terminal i]]) (hg : c.groups = [[i]])
    (hi : (P865.reqs c)[i]? = some (.terminal n .start)) (hd : mosaicCaller x n = some d)
    (ha : finiteCaller x a = some d) (b : Fin c.blocks) :
    P591.uncovered c b x P m ⊆ flagsOutside x a := by
  have hb : b.val = 0 := by
    have h1 : c.blocks = 1 := by change c.rows.length = 1; rw [hr]; rfl
    have := b.2; omega
  have h1 : blockPiece c b x P m 0 = some (P874.stopPiece x n .start 0) := by
    unfold blockPiece
    simp only [hg, hb, List.getD_cons_zero, List.getElem?_cons_zero, bind, Option.bind_some]
    exact terminal_piece hi
  have h2 : d.disk.cell ⊆ blockRegion c b x P m := by
    intro q hq
    refine mem_iUnion.2 ⟨0,?_⟩
    simp only [h1, Option.map_some, Option.getD_some]
    exact Or.inl (terminal_cell hd ▸ hq)
  refine iUnion_mono fun t => ?_
  refine iUnion_subset fun ht => ?_
  exact subset_iUnion_of_subset ⟨d,ha,fun h => ht (h.trans h2)⟩ subset_rfl

end Cut

end CriticalFK.P1587
#print axioms CriticalFK.P1587.refined_cells
#print axioms CriticalFK.P1587.cut_trees
#print axioms CriticalFK.P1587.uncovered_subset
