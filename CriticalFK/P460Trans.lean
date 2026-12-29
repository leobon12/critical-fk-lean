import CriticalFK.P460Law
import CriticalFK.P460Coup
import CriticalFK.P460Chart
import CriticalFK.P201Main
import IGBlueprint.Lib.N3_2
import MoT.S13R3

/-! P460: transfer from the tree to the field: trunk = first line, loops = final cells. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P460
open CriticalFK.P25 CriticalFK.P25.Tr S10

/-- The layer of the final cells. -/
def LL (ω : Om) : Layer := mkL dWin dsk 0 (RR ω) (FF ω)

/-- The tree belongs to the field. -/
structure Mate (ω : Om) (h : HField) : Prop where
  line : ω [] = S44.line h
  trace : (LL ω).trace = (S44.loopLayer h).trace
  label : ∀ n, CellIndex dWin (LL ω) n → (LL ω).label n = (S44.loopLayer h).label n

abbrev zeroLaw : Measure HField := gffLaw hWin (fun _ => 0)

theorem field0 : (Word.adjacent (-1) (-1)).field 4 = zeroLaw := by
  unfold Word.field
  refine Lib.N15_6.gffLaw_congr fun x hx => ?_
  rw [mean_adj (-1) (-1) hx]
  have h1 : P25.hl (-1) = 0 := by unfold P25.hl; ring
  have h2 : P25.hr (-1) = 0 := by unfold P25.hr; ring
  rw [h1, h2, two_same]

theorem line_meas : Measurable S44.line :=
  (Lib.N15_6.fieldGraph_graphPath (show (0 : ℝ) < 4 by norm_num) (Lib.N3_2.ordered_adj (-1) (-1))).1

theorem exists_mate (hT : P201.TV) : ∃ Q : Measure (Om × HField), IsProbabilityMeasure Q ∧
    Q.map Prod.fst = TT.P ∧ Q.map Prod.snd = zeroLaw ∧ ∀ᵐ q ∂Q, Mate q.1 q.2 := by
  obtain ⟨N, hN⟩ := exists_N
  have := hN.mar
  have hw : (Word.adjacent (-1) (-1)).ordered := Lib.N3_2.ordered_adj (-1) (-1)
  have hm : Measurable fun q : Om × HField => (q.1 [], q.2) :=
    ((measurable_pi_apply []).comp measurable_fst).prodMk measurable_snd
  have h1 := first_law hN
  have h2 : (TT.P ⊗ₘ N).map Prod.snd = zeroLaw := by
    rw [← field0, ← Lib.N37_3.paired_snd (show (0 : ℝ) < 4 by norm_num) hw, ← h1, Measure.map_map measurable_snd hm]; rfl
  have h3 : ∀ᵐ q ∂(TT.P ⊗ₘ N), S44.line q.2 = q.1 [] := by
    have h := (Lib.N15_6.fieldGraph_graphPath (show (0 : ℝ) < 4 by norm_num) hw).2
    rw [← h1] at h
    exact ae_of_ae_map hm.aemeasurable h
  have hg := P201.gap_pos
  have hU := P201.bd_dWin
  have i1 : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hC := coupling_of hdsk hU tt_rgn 0 hN.mar hN.ch
  have hf : Measurable fun q : Om × HField => (fU hdsk 0 q.2, LL q.1) :=
    ((measurable_fU hdsk 0).comp measurable_snd).prodMk ((tt_rgn.measL hdsk 0).comp measurable_fst)
  have h4 := ae_of_ae_map hf.aemeasurable ((hT.2 dWin (Or.inl hU) 0 (2 * heightGap) (2 * heightGap)
    (by positivity) (by positivity) (by linarith)).2 _ hC)
  refine ⟨TT.P ⊗ₘ N, inferInstance, Measure.fst_compProd _ _, h2, ?_⟩
  filter_upwards [h3, h4] with q a b
  refine ⟨a.symm, ?_, ?_⟩
  · have := b.1; rw [fU_eq] at this; exact this
  · have := b.2; rw [fU_eq] at this; exact this

/-- **From the tree to the field.** -/
theorem to_field (hT : P201.TV) {A : Om → Prop} {B : HField → Prop} (hA : ∀ᵐ ω ∂TT.P, A ω)
    (hAB : ∀ ω h, Mate ω h → A ω → B h) : ∀ᵐ h ∂zeroLaw, B h := by
  obtain ⟨Q, hQ, h1, h2, h3⟩ := exists_mate hT
  have i1 : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have : StandardBorelSpace Curve := MoT.S13R3.std_curve
  rw [← h1] at hA
  rw [← h2]
  refine ae_map_of_ae measurable_snd ?_
  filter_upwards [h3, ae_of_ae_map measurable_fst.aemeasurable hA] with q a b using hAB _ _ a b

/-- **From the field to the tree.** -/
theorem to_tree (hT : P201.TV) {A : Om → Prop} {B : HField → Prop} (hB : ∀ᵐ h ∂zeroLaw, B h)
    (hAB : ∀ ω h, Mate ω h → B h → A ω) : ∀ᵐ ω ∂TT.P, A ω := by
  obtain ⟨Q, hQ, h1, h2, h3⟩ := exists_mate hT
  have i1 : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have : StandardBorelSpace Curve := MoT.S13R3.std_curve
  rw [← h2] at hB
  rw [← h1]
  refine ae_map_of_ae measurable_fst ?_
  filter_upwards [h3, ae_of_ae_map measurable_snd.aemeasurable hB] with q a b using hAB _ _ a b

end CriticalFK.P460
