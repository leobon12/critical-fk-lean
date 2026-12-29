import CriticalFK.P781Cuts
import CriticalFK.P781Loops
import CriticalFK.P623Plan

/-! P781: `P623.Gap2`, the valid charts are the projection of a Borel relation. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P781
open S08 ST3

/-- The seam of two charts, for all labels, by the rational ones. -/
theorem seam_iff {ν ν' : Measure ℂ} {s u : ℝ} (hs : 0 < s) (H : S04.CircleLength ν s)
    (H' : S04.CircleLength ν' s) (e e' : SphereClosureMap) :
    (∀ t : ℝ, closureExtension e (S04.boundaryLabel ν (-1) t) =
      closureExtension e' (S04.boundaryLabel ν' (-1) (u - t))) ↔
    ∀ r : ℚ, closureExtension e (S04.boundaryLabel ν (-1) (r : ℝ)) =
      closureExtension e' (S04.boundaryLabel ν' (-1) (u - (r : ℝ))) := by
  refine ⟨fun h r => h r, fun h => ?_⟩
  have base : (-1 : ℂ) ∈ S04.boundaryCircle := by simp [S04.boundaryCircle]
  have hm (μ : Measure ℂ) (t : ℝ) : S04.boundaryLabel μ (-1) t ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff]
    exact le_of_eq (P91.label_mem μ base t)
  have h1 : Continuous fun t : ℝ => closureExtension e (S04.boundaryLabel ν (-1) t) :=
    (P495.closureExtension_continuous e).comp_continuous (P91.label_cont hs H base) (hm ν)
  have h2 : Continuous fun t : ℝ => closureExtension e' (S04.boundaryLabel ν' (-1) (u - t)) :=
    (P495.closureExtension_continuous e').comp_continuous
      ((P91.label_cont hs H' base).comp (continuous_const.sub continuous_id)) fun t => hm ν' _
  exact congrFun (h1.ext_on Rat.denseRange_cast h2 (by rintro _ ⟨r, rfl⟩; exact h r))

abbrev PairInput := (PalmPoint × QuantumPair) × (Bool → SphereClosureMap)

/-- The scalar clauses, the lengths and the seam. -/
def PairTest (q : PairInput) : Prop :=
  ((0 < q.1.2.1.1 ∧ 0 < q.1.2.1.2) ∧ (q.1.2.1.2 < 1 ∧ q.1.2.2.2 ∈ Ico (0 : ℝ) 1)) ∧
  (q.1.2.1.2 = sideArea q.1.1 ∧ (S04.CircleLength q.1.2.2.1.1.2.2 q.1.2.1.1 ∧
    S04.CircleLength q.1.2.2.1.2.2.2 q.1.2.1.1)) ∧
  ∀ r : ℚ, closureExtension (q.2 false) (S04.boundaryLabel q.1.2.2.1.1.2.2 (-1) (r : ℝ)) =
    closureExtension (q.2 true) (S04.boundaryLabel q.1.2.2.1.2.2.2 (-1) (q.1.2.2.2 - (r : ℝ)))

theorem measurableSet_pairTest : MeasurableSet {q | PairTest q} := by
  have m1 : Measurable fun q : PairInput => q.1.2.1.1 := measurable_fst.snd.fst.fst
  have m2 : Measurable fun q : PairInput => q.1.2.1.2 := measurable_fst.snd.fst.snd
  have m3 : Measurable fun q : PairInput => q.1.2.2.2 := measurable_fst.snd.snd.snd
  have n1 : Measurable fun q : PairInput => q.1.2.2.1.1.2.2 := measurable_fst.snd.snd.fst.fst.snd.snd
  have n2 : Measurable fun q : PairInput => q.1.2.2.1.2.2.2 := measurable_fst.snd.snd.fst.snd.snd.snd
  have me (b : Bool) : Measurable fun q : PairInput => q.2 b :=
    (measurable_pi_apply b).comp measurable_snd
  refine ((measurableSet_lt measurable_const m1).inter (measurableSet_lt measurable_const m2)).inter
    ((measurableSet_lt m2 measurable_const).inter (m3 measurableSet_Ico)) |>.inter
    (MeasurableSet.inter ?_ ?_)
  · exact (measurableSet_eq_fun m2 (P170.measurable_sideArea.comp measurable_fst.fst)).inter
      ((measurableSet_circleLength2.preimage (n1.prodMk m1)).inter
        (measurableSet_circleLength2.preimage (n2.prodMk m1)))
  · refine forall_meas fun r => measurableSet_eq_fun ?_ ?_
    · exact measurable_ext.comp ((me false).prodMk (P91.measurable_label.comp
        (n1.prodMk (measurable_const.prodMk measurable_const))))
    · exact measurable_ext.comp ((me true).prodMk (P91.measurable_label.comp
        (n2.prodMk (measurable_const.prodMk (m3.sub measurable_const)))))

def cut0 (q : PairInput) : CutInput := (q.1.1, (q.1.2.2.1.1, q.2 false))
def cut1 (q : PairInput) : CutInput :=
  ((q.1.1.1, (q.1.1.2.1, !q.1.1.2.2)), (q.1.2.2.1.2, q.2 true))

def CutOK (q : CutInput) : Prop :=
  Function.Injective q.2.2 ∧ InteriorCut 2 q.1 q.1.2.2 q.2.1 q.2.2

theorem pair_iff (q : PairInput) :
    ActualPair 2 q.1.1 q.1.2 q.2 ↔ PairTest q ∧ CutOK (cut0 q) ∧ CutOK (cut1 q) := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
    exact ⟨⟨⟨⟨h1, h2⟩, h3, h4⟩, ⟨h5, h10, h11⟩, (seam_iff h1 h10 h11 _ _).1 h12⟩, ⟨h8, h6⟩, h9, h7⟩
  · rintro ⟨⟨⟨⟨h1, h2⟩, h3, h4⟩, ⟨h5, h10, h11⟩, h12⟩, ⟨h8, h6⟩, h9, h7⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, (seam_iff h1 h10 h11 _ _).2 h12⟩

theorem measurable_not : Measurable (fun b : Bool => !b) := measurable_of_countable _

theorem cod_pair : Cod {q : PairInput | ActualPair 2 q.1.1 q.1.2 q.2} := by
  have me (b : Bool) : Measurable fun q : PairInput => q.2 b :=
    (measurable_pi_apply b).comp measurable_snd
  have m0 : Measurable cut0 :=
    measurable_fst.fst.prodMk (measurable_fst.snd.snd.fst.fst.prodMk (me false))
  have m1 : Measurable cut1 :=
    (measurable_fst.fst.fst.prodMk (measurable_fst.fst.snd.fst.prodMk
      (measurable_not.comp measurable_fst.fst.snd.snd))).prodMk
      (measurable_fst.snd.snd.fst.snd.prodMk (me true))
  exact ((Cod.of_meas measurableSet_pairTest).inter
    ((cod_cut.preimage m0).inter (cod_cut.preimage m1))).congr pair_iff

abbrev ChartInput := P623.BareCut × (Bool → SphereClosureMap)

/-- The data of the loops on one side; `f` turns the side of the record into this side. -/
def decOf (b : Bool) (f : Bool → Bool) (z : ChartInput) : DecInput :=
  ((z.1.1.2.1, z.1.2.2 b), (z.2 b, (z.1.1.2.2.1, f z.1.1.2.2.2)))

theorem measurable_decOf (b : Bool) (f : Bool → Bool) : Measurable (decOf b f) := by
  have h1 : Measurable fun z : ChartInput => z.1.2.2 b :=
    (measurable_pi_apply b).comp measurable_fst.snd.snd
  have h2 : Measurable fun z : ChartInput => z.2 b := (measurable_pi_apply b).comp measurable_snd
  have h3 : Measurable f := measurable_of_countable _
  exact (measurable_fst.fst.snd.fst.prodMk h1).prodMk
    (h2.prodMk (measurable_fst.fst.snd.snd.fst.prodMk (h3.comp measurable_fst.fst.snd.snd.snd)))

def pairOf (z : ChartInput) : PairInput := (((z.1.1.1, z.1.1.2.2), z.1.2.1), z.2)

theorem measurable_pairOf : Measurable pairOf :=
  ((measurable_fst.fst.fst.prodMk measurable_fst.fst.snd.snd).prodMk measurable_fst.snd.fst).prodMk
    measurable_snd

theorem cod_valid : Cod {z : ChartInput | CutRecord.Valid 2 (P623.withCharts z.1 z.2)} :=
  ((cod_pair.preimage measurable_pairOf).inter
    ((cod_decoration.preimage (measurable_decOf false id)).inter
      (cod_decoration.preimage (measurable_decOf true not)))).congr fun _ => Iff.rfl

/-- **The valid charts are the projection of a Borel relation.** -/
theorem Gap2_of : CriticalFK.P623.Gap2 := by
  obtain ⟨Q, hQ, h⟩ := cod_valid
  exact ⟨Q, hQ, fun b e => h (b, e)⟩

end CriticalFK.P781
