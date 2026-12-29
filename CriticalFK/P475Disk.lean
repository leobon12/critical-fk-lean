import CriticalFK.P475Late
import CriticalFK.P475Fill
import CriticalFK.P465SignStage
import CriticalFK.P100Match

/-! P475: **the two-valued layer of the disk and the regions which one exploration cuts off** (fixed marks). The region of a loop is a cell of the
layer; in every other region the layer is the two-valued layer of the region; every cell lies in one region. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P475
open S44 S10
open S07 (geometricMarks SignedRecord signedStopPast)
open S05 (parentTrace targetComponent birthTime bornRegion rawCut)
open P465 (Good)

/-- What one exploration does with the cells of the layer. -/
structure Kids (b : ℝ) (x y : ℂ) (J : Fld dWin) : Prop where
  conf : ∀ n ch, rawCut 2 (geometricMarks x y) (geo b x y J) n = some ch →
    MoT.Conf ch.chart dWin dWin ∧ P112.Cht (ch.chart '' points dWin) ch.chart
  pos : ∀ n ch, rawCut 2 (geometricMarks x y) (geo b x y J) n = some ch → ch.positive = true →
    (ch.chart '' points dWin, cutConst b ch) ∈ Cells dWin (tv dWin b J)
  neg : ∀ n ch, rawCut 2 (geometricMarks x y) (geo b x y J) n = some ch → ch.positive = false →
    Inside dWin (wimg ch.chart) (tv dWin b J) (tv (wimg ch.chart) b (restrictField (wimg ch.chart) J))
  all : ∀ q ∈ Cells dWin (tv dWin b J), ∃ n ch, rawCut 2 (geometricMarks x y) (geo b x y J) n = some ch ∧
    q.1 ⊆ ch.chart '' points dWin

variable {b : ℝ} {x y : ℂ}

/-- What is known at one time. -/
structure At (b : ℝ) (x y : ℂ) (J : Fld dWin) (T : ℝ≥0) (a : Layer) : Prop where
  trace : a.trace = closure (frontier IGBlueprint.D ∪ parentTrace (geometricMarks x y) (geo b x y J) '' Icc 0 T)
  rule : ∀ n, CellIndex dWin a n → LabelRule b x y (geo b x y J) T a n
  gr : P201.GR dWin {b} (a, fun n => P465.Yf b a n J)
  same : (P465.flL b (a, fun n => P465.Yf b a n J)).trace = (tv dWin b J).trace ∧
    ∀ n, P201.idx (P201.off dWin (tv dWin b J)) n → (P465.flL b (a, fun n => P465.Yf b a n J)).label n = (tv dWin b J).label n

theorem At.cells {J : Fld dWin} {T : ℝ≥0} {a : Layer} (h : At b x y J T a) :
    Cells dWin (P465.flL b (a, fun n => P465.Yf b a n J)) = Cells dWin (tv dWin b J) := cells_congr h.same.1 h.same.2

theorem ae_at (h1 : P201.TV) (hT : Q13_transport) (h2 : CritMap_exists) (h3 : Q13_trunk) (h4 : Q13_loops) (hd : GoodMarks x y)
    {τ : SignedRecord → ℝ≥0} (hτ : AEStop b x y τ) (hL : LocalAt b x y τ) :
    ∀ᵐ J ∂levelLaw b, ∃ a, At b x y J (τ (signedExploration b x y J)) a := by
  have hg := P201.gap_pos
  obtain ⟨A, hA, eA⟩ := P465.stage h1 hT h2 h3 h4 hd hτ hL (ρ := fun _ => 0) (@measurable_const _ _ _ (signedStopPast τ) _) measurable_const
  have hF := P465.stage_fill h1 hA
  have hB : (0 : ℝ) ≤ |b| + 2 * heightGap := by positivity
  have hcS : ∀ s ∈ ({b, b - 2 * heightGap, b + 2 * heightGap} : Set ℝ), |s| ≤ |b| + 2 * heightGap := by
    have e : |2 * heightGap| = 2 * heightGap := abs_of_pos (by linarith)
    rintro s (rfl | rfl | rfl)
    · linarith
    · exact (abs_sub _ _).trans (by rw [e])
    · exact (abs_add_le _ _).trans (by rw [e])
  have hcg := P201.ae_cellGood P465.bd hB hcS (Set.toFinite _).measurableSet (measurableSet_singleton b) (P465.fil h1) hA
  filter_upwards [eA, hF, hcg, hA.reg, hL.1] with J e1 e2 e3 e4 e5
  refine ⟨A J, ?_, fun n hn => ?_, ⟨e4, fun n hn hs => (e3 n ⟨hn, hs⟩).1⟩, e2⟩
  · rw [e1]; exact e5.2.1
  · have ho : P201.off dWin (A J) = P201.off dWin ((signedExploration b x y J).revealed (τ (signedExploration b x y J))) := by rw [e1]; rfl
    have hn' : P201.idx (P201.off dWin ((signedExploration b x y J).revealed (τ (signedExploration b x y J)))) n := by
      rw [← ho]; exact (P201.cellIndex_iff _ _ _).1 hn
    have h6 := e5.2.2 n ((P201.cellIndex_iff _ _ _).2 hn')
    unfold LabelRule at h6 ⊢
    rw [P201.cell_eq] at h6 ⊢
    rw [ho, show (A J).label n = _ from (congrArg (fun a => a.label n) e1).trans (Function.update_of_ne (P465.out_idx _ hn') _ _)]
    exact h6

/-- The deterministic part. -/
theorem kids_of {J : Fld dWin} (G : Good (chordField b x y J) (geo b x y J)) (hB : Bdd (chordField b x y J)) (hd : GoodMarks x y)
    (h : ∀ M : ℝ≥0, ∃ T a, M ≤ T ∧ At b x y J T a) : Kids b x y J := by
  have hM := P465.marks hd
  have hg := G.tour.fine
  have hf : P100.Fair (geo b x y J) := hg.fair
  have hgap := P201.gap_pos
  have cht : ∀ n ch, rawCut 2 (geometricMarks x y) (geo b x y J) n = some ch →
      (MoT.Conf ch.chart dWin dWin ∧ P112.Cht (ch.chart '' points dWin) ch.chart) ∧
        ch.chart '' points dWin = bornRegion (geometricMarks x y) (geo b x y J) (S05.rationalPoint n) := by
    intro n ch e
    obtain ⟨c1, -, rfl⟩ := P100.raw_iff.1 e
    have h1 := c1.chart hM hf
    have h2 : S05.IsComponentChart (bornRegion (geometricMarks x y) (geo b x y J) (S05.rationalPoint n))
      (S05.componentChart (bornRegion (geometricMarks x y) (geo b x y J) (S05.rationalPoint n))) := ⟨h1.diff, h1.bij⟩
    have h3 : S05.componentChart (bornRegion (geometricMarks x y) (geo b x y J) (S05.rationalPoint n)) '' points dWin =
      bornRegion (geometricMarks x y) (geo b x y J) (S05.rationalPoint n) := by rw [P465.pts]; exact h2.2.image_eq
    exact ⟨⟨P104.comp_conf h2 c1.sub, h3.symm ▸ h1⟩, h3⟩
  -- the region as a cell
  have hcell : ∀ n ch, rawCut 2 (geometricMarks x y) (geo b x y J) n = some ch → ∀ T a, ch.time ≤ T → At b x y J T a →
      P201.idx (P201.off dWin a) n ∧ (P201.cel (P201.off dWin a) n : Set ℂ) = ch.chart '' points dWin ∧ a.label n = cutConst b ch := by
    intro n ch e T a hT ha
    obtain ⟨k1, k2, -⟩ := P465.cut_cell G hd e hT ha.trace
    refine ⟨(P201.cellIndex_iff _ _ _).1 k1, ?_, P465.cut_label G hd e hT ha.trace (ha.rule n k1)⟩
    rw [(cht n ch e).2, ← k2, P201.cell_eq]; rfl
  refine ⟨fun n ch e => (cht n ch e).1, fun n ch e hp => ?_, fun n ch e hp => ?_, fun q hq => ?_⟩
  · obtain ⟨T, a, hT, ha⟩ := h ch.time
    obtain ⟨k1, k2, k3⟩ := hcell n ch e T a hT ha
    have hne : a.label n ≠ b := by
      rw [k3]; unfold cutConst; rw [ite_eq_left hp]; split_ifs <;> intro k <;> linarith
    have := fill_keep ha.gr k1 hne
    rw [ha.cells] at this
    have h3 : ((P201.cel (P201.off dWin a) n : Set ℂ), a.label n) = (ch.chart '' points dWin, cutConst b ch) := Prod.ext k2 k3
    rw [← h3]; exact this
  · obtain ⟨T, a, hT, ha⟩ := h ch.time
    obtain ⟨k1, k2, k3⟩ := hcell n ch e T a hT ha
    have hl : a.label n = b := by rw [k3]; unfold cutConst; rw [ite_eq_right (by rw [hp]; decide)]
    have h4 := (fill_in ha.gr (i := n) hl).congr ha.same.1 ha.same.2
    have hW : wimg ch.chart = P201.cel (P201.off dWin a) n :=
      TopologicalSpace.Opens.ext ((wimg_pts (cht n ch e).1.1).trans k2.symm)
    have hY : P465.Yf b a n J = tv (P201.cel (P201.off dWin a) n) b (restrictField (P201.cel (P201.off dWin a) n) J) := by
      unfold P465.Yf P201.FF
      rw [ite_eq_left (show P201.SelAt dWin {b} a n from ⟨k1, hl⟩), hl]; rfl
    rw [hW, ← hY]; exact h4
  · obtain ⟨w, hw⟩ := cells_ne hq
    have hwD : w ∈ IGBlueprint.D := by rw [← P465.pts]; exact cells_le hq hw
    obtain ⟨M, hM'⟩ := cut_late G hB hd hwD
    obtain ⟨T, a, hT, ha⟩ := h M
    have hq' := hq
    rw [← ha.cells] at hq'
    obtain ⟨i, k1, k2, k3⟩ := fill_old hq' hw
    have hoff : (P201.off dWin a : Set ℂ) = IGBlueprint.D \ parentTrace (geometricMarks x y) (geo b x y J) '' Icc 0 T :=
      P465.off_eq ha.trace G.tame
    set d := geometricMarks x y
    set g := geo b x y J
    have hwt : w ∉ targetComponent d g T := hM' T hT
    have hbT : birthTime d g w ≤ T := iInf_le (fun s : {s : ℝ≥0 // w ∉ targetComponent d g s} => (s.val : ℝ≥0∞)) ⟨T, hwt⟩
    have hbT' : (birthTime d g w).toNNReal ≤ T := by simpa using ENNReal.toNNReal_mono ENNReal.coe_ne_top hbT
    have hbf : birthTime d g w < ⊤ := hbT.trans_lt ENNReal.coe_lt_top
    have hsub : (P201.cel (P201.off dWin a) i : Set ℂ) ⊆ bornRegion d g w := by
      have hi := (P201.mem_cel.1 k2).2.1
      rw [← hi, cel_comp (P201.cel_le _ _ k2), hoff]
      exact connectedComponentIn_mono _ (sdiff_subset_sdiff_right (image_mono (Icc_subset_Icc_right hbT')))
    have hc : P100.Cuts d g w := by
      refine ⟨hwD, hbf, hsub k2, fun e => P212.not_mem_birth hM G.tame hbf ?_⟩
      rw [← e]; exact hsub k2
    have hr := hc.raw hM hf 2
    refine ⟨_, _, hr, k3.trans (hsub.trans ?_)⟩
    rw [(cht _ _ hr).2]
    exact (hc.region_eq hM hf (hc.probe hM hf)).ge

/-- **The regions of one exploration and the cells of the layer.** -/
theorem ae_kids (h1 : P201.TV) (hT : Q13_transport) (h2 : CritMap_exists) (h3 : Q13_trunk) (h4 : Q13_loops) (h5 : Q13_grid) (b : ℝ)
    (hd : GoodMarks x y) : ∀ᵐ J ∂levelLaw b, Kids b x y J := by
  obtain ⟨ς, hς, hg⟩ := h5 b x y hd
  have hs : ∀ᵐ J ∂levelLaw b, ∀ n : ℕ, ∃ a, At b x y J (ς n (signedExploration b x y J)) a :=
    ae_all_iff.2 fun n => ae_at h1 hT h2 h3 h4 hd (hς n).1 (hς n).2
  have hb : ∀ᵐ J ∂levelLaw b, Bdd (chordField b x y J) := by
    have h := ae_bdd h3
    rw [show zeroLaw = _ from (hT.2.1 b x y hd).2.symm] at h
    exact ae_of_ae_map (hT.2.1 b x y hd).1.aemeasurable h
  filter_upwards [hs, hg, P465.ae_disk h1 hT h2 h3 h4 hd, hb] with J e1 e2 G hB
  refine kids_of G hB hd fun M => ?_
  obtain ⟨t, ht, f1, f2⟩ := P465.free_large G M
  obtain ⟨s, hs, -⟩ := e2.2.2.2 t ⟨f1, f2⟩ 1 one_pos
  obtain ⟨n, hn⟩ := exists_nat_ge s
  obtain ⟨a, ha⟩ := e1 n
  exact ⟨_, a, (ht.trans (hs.trans_le (e2.1.monotone hn))).le, ha⟩

end CriticalFK.P475
