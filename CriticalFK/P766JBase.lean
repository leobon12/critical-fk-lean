import CriticalFK.P766JTyp
import CriticalFK.P766JVals
import CriticalFK.P470Lens
import CriticalFK.P231FieldGood
import CriticalFK.S44StatementsTexts

/-! Copy of `P470Base` for the path `jumpReadout` (P766).
P470: the almost sure facts on a sample. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P766.J
open CriticalFK.P470
open S07 S44 P230
open S05 (MarkedD Geometry PinchDisk rawCut pinchRun duration jumpPayload K J RootInvariant total)
open F04 (positiveQuadrant)
open P112 (Marks)
open P100 (Fine2)

/-- What holds for almost every field in the half-plane. -/
structure FOK (h : HField) : Prop where
  tour : IsTour h (crit h)
  lps : Lps h
  zero : trunkAt h 0 = 0
  dense : ∀ u v : ℝ≥0, u < v → ∃ n, Met h n ∧ contact h n ∈ Ioo u v
  scale : P231.AllScale h

theorem FOK.fin {h : HField} (F : FOK h) : Fine2 (crit h) := P231.tour_fine F.tour F.zero

/-- **`CutVal` for almost every split** (the one new fact about the path of the jumps). -/
def SepCut : Prop := ForSplits fun z => ∀ᵐ w ∂signedInputLaw z 0, CutVal w.1 (S44.signedSample 0 w).2

/-- The statements which are used. -/
structure Hyp : Prop where
  fork : Q13_fork
  fresh : Q13_fresh
  trans : Q13_transport
  loops : Q13_loops
  meet : Q13_meet
  dense : Q13_dense
  trunk : Q13_trunk
  crit : CritMap_exists
  path : JumpPath
  marked : JumpMarked
  sep : SepCut
  sc : Q14_scale
  read : S44.CriticalReadout_measurable
  dil : ∀ᵐ h ∂zeroLaw, P231.AllScale h

theorem Hyp.fok (H : Hyp) : ∀ᵐ h ∂zeroLaw, FOK h := by
  filter_upwards [(crit_spec H.crit).2.2, ae_lps H.loops H.meet, H.trunk.2.2.2, H.dense, H.dil] with h a b c d e
  exact ⟨a, b, c.2.2.2.2.1, d, e⟩

/-- A property of almost every field holds in the chart of two marks, jointly in the marks. -/
theorem ae_chord (H : Q13_transport) {p : HField → Prop} (hp : ∀ᵐ h ∂zeroLaw, p h) {T : Type} [MeasurableSpace T] {ν : Measure T} [SFinite ν]
    {x y : T → ℂ} (hx : Measurable x) (hy : Measurable y) :
    ∀ᵐ q ∂ν.prod (levelLaw 0), GoodMarks (x q.1) (y q.1) → p (chordField 0 (x q.1) (y q.1) q.2) := by
  let N := toMeasurable zeroLaw {h | ¬ p h}
  have hN : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : zeroLaw N = 0 := by rw [measure_toMeasurable]; exact hp
  have hS : MeasurableSet {q : T × Fld dWin | GoodMarks (x q.1) (y q.1)} :=
    ((measurable_const (a := (0 : ℝ))).prodMk ((hx.comp measurable_fst).prodMk (hy.comp measurable_fst)) :
      Measurable fun q : T × Fld dWin => ((0 : ℝ), x q.1, y q.1)) P231.measurableSet_marks
  let r : {q : T × Fld dWin | GoodMarks (x q.1) (y q.1)} → Fld dWin × P231.MarkSp := fun q => (q.1.2, ⟨(0, x q.1.1, y q.1.1), q.2⟩)
  have hr : Measurable r := measurable_subtype_coe.snd.prodMk (Measurable.subtype_mk
    (measurable_const.prodMk ((hx.comp measurable_subtype_coe.fst).prodMk (hy.comp measurable_subtype_coe.fst))))
  let B : Set {q : T × Fld dWin | GoodMarks (x q.1) (y q.1)} := (fun q => chordField 0 (x q.1.1) (y q.1.1) q.1.2) ⁻¹' N
  have hB : MeasurableSet B := (P231.measurable_chordFam.comp hr) hN
  have hB' : MeasurableSet (Subtype.val '' B) := hS.subtype_image hB
  have h0 : (ν.prod (levelLaw 0)) (Subtype.val '' B) = 0 := by
    have : SFinite (levelLaw 0) := by unfold levelLaw; infer_instance
    rw [Measure.measure_prod_null hB']
    refine ae_of_all _ fun t => ?_
    by_cases hg : GoodMarks (x t) (y t)
    · have h3 : ∀ᵐ h ∂zeroLaw, h ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
      obtain ⟨m, e⟩ := H.2.1 0 (x t) (y t) hg
      have e' : Measure.map (chordField 0 (x t) (y t)) (levelLaw 0) = zeroLaw := e
      rw [← e'] at h3
      refine measure_eq_zero_iff_ae_notMem.2 ((ae_of_ae_map m.aemeasurable h3).mono fun J hJ => ?_)
      rintro ⟨q, hq, e2⟩
      refine hJ ?_
      have h4 : chordField 0 (x q.1.1) (y q.1.1) q.1.2 ∈ N := hq
      rw [e2] at h4; exact h4
    · have : Prod.mk t ⁻¹' (Subtype.val '' B) = ∅ := by
        refine eq_empty_of_forall_notMem ?_
        rintro J ⟨q, -, e2⟩
        have := q.2
        rw [e2] at this
        exact hg this
      show levelLaw 0 (Prod.mk t ⁻¹' _) = 0
      rw [this]; exact measure_empty
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with q hq hg
  by_contra hn
  exact hq ⟨⟨q, hg⟩, subset_toMeasurable _ _ hn, rfl⟩

end CriticalFK.P766.J
