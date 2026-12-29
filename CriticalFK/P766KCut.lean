import CriticalFK.P766KBead
import CriticalFK.P766KArc
import CriticalFK.P469BankRead

/-! P766: the lengths at a disk of level 1. `out h s u` is the length of the side `s` beyond the distance point `u`. For the disk `v` in the bead `[k]`
(outer point `P`, closing point `V` in the half-plane of the parent, `u` in the half-plane of the disk): `out v s u = out x s P - out x s V`, and the lengths of the
beads before `k` and of the bead `k` leave `out x s V` of the side. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P766.K
open S41 S44 P468 P469
open MoT.S13V (PieceOn)
open P470 (Fine)

/-- The length of the side `s` beyond `u`. -/
def out (h : HField) (s : Side) (u : ℝ) : ℝ := (bank 2 h s (Ioi u)).toReal

theorem len_eq (h : HField) (s : Side) : len 2 s h = bank 2 h s (Ioi 0) := by
  rw [P291.len_bank, P291.bank_restrict, Measure.restrict_apply_univ, Measure.restrict_apply_self]

theorem out_add {h : HField} {s : Side} (hf : len 2 s h < ⊤) {u : ℝ} (hu : 0 < u) :
    (len 2 s h).toReal = (bank 2 h s (Ioc 0 u)).toReal + out h s u := by
  unfold out
  rw [← ENNReal.toReal_add (bank_finite hf _).ne (bank_finite hf _).ne, ← measure_union (by
    rw [disjoint_left]; exact fun x h1 h2 => not_lt.2 h1.2 h2) measurableSet_Ioi, Ioc_union_Ioi_eq_Ioi hu.le, len_eq]

theorem bank_atom {h : HField} (F : Fine h) (s : Side) {u : ℝ} (hu : 0 < u) : bank 2 h s {u} = 0 := by
  rw [bank_apply_lenM h s (singleton_subset_iff.2 hu) (measurableSet_singleton _), image_singleton]
  exact no_atom F _

theorem out_right {h : HField} (F : Fine h) {u : ℝ} (hu : 0 < u) : out h .right u = mL h (Ici (Side.right.sign * u)) := by
  have e : bank 2 h .right (Ioi u) = bank 2 h .right (Ici u) := by
    rw [← Ioi_union_left]
    exact le_antisymm (measure_mono subset_union_left) ((measure_union_le _ _).trans (by rw [bank_atom F _ hu, add_zero]))
  unfold out mL
  rw [e, bank_apply_lenM h .right (Ici_subset_Ioi.2 hu) measurableSet_Ici]
  simp [Side.sign]

theorem out_left {h : HField} {u : ℝ} (hu : 0 < u) : out h .left u = mL h (Iio (Side.left.sign * u)) := by
  unfold out mL
  rw [bank_apply_lenM h .left (Ioi_subset_Ioi hu.le) measurableSet_Ioi]
  simp [Side.sign]

/-- **The three lengths.** -/
theorem cut_lengths {s : Side} {x : Duo} (N : NodesGood x) {k j : ℕ} {b v : Node} (hv : cell s x [k] = some v) (hb : bead s x [k] = some b)
    (hk : ((initialList s x).out k).isSome) (hj : b.piece s s.opp (nodeLine s 1 b.duo.2) j = some v) (hfld : fieldAt (initialList s x).out k = b.duo.1)
    (F : Fine x.1) {P P' u V : ℝ} (hP' : 0 < P') (hu : 0 < u)
    (e0 : ((initialList s x).piece k).F (realPt (s.sign * P')) = realPt (s.sign * P))
    (e1 : ((nodeLists s 1 b s).piece j).F (realPt (s.sign * u)) = realPt (s.sign * P'))
    (hV : ((initialList s x).piece k).F pole = realPt (s.sign * V)) :
    0 < P ∧ P < V ∧ out v.duo.1 s u = out x.1 s P - out x.1 s V ∧
      (len 2 s x.1).toReal - (chainStart 2 (initialList s x).out s k).toReal - (len 2 s b.duo.1).toReal = out x.1 s V := by
  have hG0 : GoodCut 2 (x.1, line x.2) := by simpa [nodeLine] using (N s [] _ rfl).cut
  have hG : GoodNode s 1 b := N s [k] b hb
  have hd := (initialList_spec (fun t => N t [] _ rfl)).1
  have hfx : len 2 s x.1 < ⊤ := ((N s [] _ rfl).lens s).2
  have hfb : len 2 s b.duo.1 < ⊤ := (hG.lens s).2
  obtain ⟨E1, E2⟩ := end_pos hG0 (hd s) hk hV
  obtain ⟨hP, hPV, E3⟩ := E2 P' P hP' e0
  rw [hfld] at E1 E3
  have hfs : chainStart 2 (initialList s x).out s k < ⊤ := lt_of_le_of_lt (le_self_add.trans E1.le) (bank_finite hfx _)
  -- the line in the bead
  have hj' : ((nodeLists s 1 b s).out j).isSome := piece_some_iff.1 (by rw [hj]; rfl)
  have E4 := goodCut_outer_pos hG.cut (nodeLists_spec hG one_ne_zero).1 s hj' hu e1
  have hs0 : (∑' i, if ((nodeLists s 1 b s).out i).isSome ∧ lab (nodeLists s 1 b s).out i < lab (nodeLists s 1 b s).out j
      then len 2 s (fieldAt (nodeLists s 1 b s).out i) else 0) = 0 := by
    refine ENNReal.tsum_eq_zero.2 fun i => ite_eq_right fun h => ?_
    have : i = j := (hG.one one_ne_zero).unique (piece_some_iff.2 h.1) (by rw [hj]; rfl)
    exact absurd (this ▸ h.2) (lt_irrefl _)
  unfold chainPos at E4
  rw [hs0, zero_add, show fieldAt (nodeLists s 1 b s).out j = v.duo.1 from piece_field hj] at E4
  have E5 : len 2 s v.duo.1 = len 2 s b.duo.1 := cell_old_length (List.cons_ne_nil _ _) hb hv hG
  -- the sums
  have hV0 : 0 < V := hP.trans hPV
  have a1 := out_add hfx hP
  have a2 := out_add hfx hV0
  have a3 := out_add hfb hP'
  have a4 := out_add (h := v.duo.1) (s := s) (by rw [E5]; exact hfb) hu
  have a5 : bank 2 x.1 s (Ioo 0 V) = bank 2 x.1 s (Ioc 0 V) := by
    rw [← Ioo_union_right hV0]
    exact le_antisymm (measure_mono subset_union_left) ((measure_union_le _ _).trans (by rw [bank_atom F _ hV0, add_zero]))
  rw [a5] at E1
  replace E1 := congrArg ENNReal.toReal E1
  replace E3 := congrArg ENNReal.toReal E3
  rw [ENNReal.toReal_add hfs.ne hfb.ne] at E1
  rw [ENNReal.toReal_add hfs.ne (bank_finite hfb _).ne] at E3
  have E4' : (bank 2 v.duo.1 s (Ioc 0 u)).toReal = (bank 2 b.duo.1 s (Ioc 0 P')).toReal := congrArg ENNReal.toReal E4
  rw [E5] at a4
  refine ⟨hP, hPV, ?_, ?_⟩ <;> linarith

/-- The value of a path which traces the nested lengths, at the end of the bead `[k]`. -/
theorem trace_value {s : Side} {x : Duo} (N : NodesGood x) {k : ℕ} {b : Node} (hb : bead s x [k] = some b) {y : ℝ → ℝ}
    (hT : S42.Traces (nestLens s x) y) :
    y (foundAt (nestLens s x) [k]) = (len 2 s x.1).toReal - (chainStart 2 (initialList s x).out s k).toReal - (len 2 s b.duo.1).toReal := by
  have hn : nestLens s x [k] = some (b.label, ((len 2 s b.duo.1).toReal, (len 2 s.opp b.duo.1).toReal)) := by simp [nestLens, hb]
  have hrow : (nestLens s x).row [] = fun j => ((initialList s x).out j).map fun p => (p.1, ((len 2 s p.2).toReal, (len 2 s.opp p.2).toReal)) := by
    funext j
    show nestLens s x [j] = _
    simp only [nestLens, List.cons_ne_nil, ite_false, bead_single, Option.map_map]
    rfl
  have hfin : ∀ j p, (initialList s x).out j = some p → len 2 s p.2 < ⊤ := fun j p hp =>
    ((N s [j] ⟨p.1, (p.2, psiIn ((initialList s x).piece j) x.2), ((initialList s x).piece j).F⟩ (by rw [bead_single, hp]; rfl)).lens s).2
  have hG0 : GoodCut 2 (x.1, line x.2) := by simpa [nodeLine] using (N s [] _ rfl).cut
  have h1 : S42.outer ((nestLens s x).row []) = len 2 s x.1 := by
    rw [← (P291.Cut_totals_of _ _ hG0 (initialList_spec (fun t => N t [] _ rfl)).1).1 s, hrow]
    unfold S42.outer chainLen
    refine tsum_congr fun j => ?_
    beta_reduce
    cases hp : (initialList s x).out j with
    | none => rfl
    | some p => exact ENNReal.ofReal_toReal (hfin j p hp).ne
  have hlab : ∀ j, lab ((nestLens s x).row []) j = lab (initialList s x).out j := fun j => by
    rw [hrow]; unfold lab; beta_reduce; cases (initialList s x).out j <;> rfl
  have h2 : S42.outerBefore ((nestLens s x).row []) k = (chainStart 2 (initialList s x).out s k).toReal := by
    unfold S42.outerBefore S42.outer chainStart
    congr 1
    refine tsum_congr fun j => ?_
    simp only [hlab]
    rw [hrow]
    beta_reduce
    cases hp : (initialList s x).out j with
    | none => simp
    | some p =>
      by_cases hl : lab (initialList s x).out j < lab (initialList s x).out k
      · simp only [hl, ite_true, Option.isSome_some, true_and, Option.map_some, Option.elim_some, MoT.S13V.fieldAt_eq (show (initialList s x).out j = some (p.1, p.2) from hp)]
        exact ENNReal.ofReal_toReal (hfin j p hp).ne
      · simp [hl]
  have h := hT k [] _ _ _ hn
  simp only [List.length_nil, Even.zero, ite_true] at h
  have h3 := h.2.2
  have hf : foundAt (nestLens s x) [k] = (nestLens s x).start [k] + (len 2 s.opp b.duo.1).toReal := by
    simp [foundAt, hn]
  rw [hf, h3]
  simp only [S42.Nest.base, List.length_nil, Even.zero, ite_true, h1, h2]
  ring

end CriticalFK.P766.K

#print axioms CriticalFK.P766.K.cut_lengths
#print axioms CriticalFK.P766.K.trace_value
