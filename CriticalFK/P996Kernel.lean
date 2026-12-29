import CriticalFK.P932Plan
import CriticalFK.P474TameLengths
import CriticalFK.P474AuxFields
import CriticalFK.P474TameGeometry
import CriticalFK.P474MixtureInputs
import CriticalFK.P463Transport

/-! Universal measurability of the family kernel. Only the lifetime and the length
path of a branch are read, so neither exterior chart values nor birth sides occur. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped NNReal ENNReal Classical
namespace CriticalFK.P996
open S05 S07 P474

def geoOf (p : BranchSeed) : Geometry := S44.geo p.2.1 p.1.1.2 p.1.2 p.2.2

/-- Lifetime and lengths of the branch of a seed. -/
def pathOf (p : BranchSeed) : CornerPath :=
  (duration 2 p.1 (geoOf p), lengthReadout 2 p.1 (geoOf p))

theorem pathOf_eq (d : MarkedD) (c : ℝ) (J : Fld dWin) :
    branchPath (S44.branchInField d c J) = pathOf (d, c, J) := rfl

def good : Set BranchSeed := {p | P112.Marks p.1}

theorem measurableSet_good : MeasurableSet good :=
  P474.measurableSet_marks.preimage measurable_fst

def samples : TameSamples good where
  disk p := p.val.1
  geo p := geoOf p.val
  disk_meas := measurable_subtype_coe.fst
  geo_meas := (P474.measurable_geo P463.Q13_transport_of).comp
    (measurable_subtype_coe.snd.fst.prodMk
      (measurable_subtype_coe.fst.fst.snd.prodMk
        (measurable_subtype_coe.fst.snd.prodMk measurable_subtype_coe.snd.snd)))
  marks p := p.property
  tame p := by
    change P103.Tame (S44.signedExploration _ _ _ _).geometry
    rw [S44.geometry_eq _ _ _ _ p.property]
    exact ⟨(S44.steady_crit _).1, S44.half_crit _⟩

theorem lengths_aemeasurable {X : Type} [MeasurableSpace X] (P : TameSamples X)
    (hc : ∀ x, Continuous (P.geo x).driver) (μ : Measure X) [SFinite μ] :
    AEMeasurable (fun x => lengthReadout 2 (P.disk x) (P.geo x)) μ := by
  exact P.lengthReadout_two_aemeasurable hc (fun d g => S05.lengthReadout_two d g) μ

theorem good_aemeasurable (μ : Measure good) [IsFiniteMeasure μ] :
    AEMeasurable (fun p : good => pathOf p.val) μ :=
  (samples.duration_aemeasurable 2 μ).prodMk
    (lengths_aemeasurable samples (fun _ => (S44.steady_signed _ _ _ _).2.2.1) μ)

/-- Bad marks: the geometry is empty, so lifetime and lengths do not depend on the seed. -/
theorem pathOf_bad {p : BranchSeed} (hp : p ∉ good) : pathOf p = (0, cadOrZero 0) := by
  have h' : ¬ S44.GoodMarks p.1.1.2 p.1.2 := hp
  have hg : geoOf p = emptyGeometry := by
    simp [geoOf, S44.geo, S44.signedExploration, S44.signedExplorationFamily, h']
  have hd := P474.no_tours_duration 2 p.1 (g := emptyGeometry) (fun _ => rfl)
  rw [pathOf, hg, hd]
  congr 1
  change S05.lengthReadout 2 p.1 emptyGeometry = _
  rw [S05.lengthReadout_two, S05.pathReadout_of (z := cadOrZero 0)
    (Filter.Eventually.of_forall fun t _ => ?_)]
  have h0 : IsCadlag (0 : ℝ≥0 → ℝ × ℝ) := continuous_const.isCadlag
  rw [cadOrZero, dite_eq_left h0, S05.rawSplit, hd]
  exact (ite_eq_right not_lt_zero).symm

theorem pathOf_aemeasurable (μ : Measure BranchSeed) [IsFiniteMeasure μ] :
    AEMeasurable pathOf μ := by
  have hg : AEMeasurable pathOf (μ.restrict good) :=
    (aemeasurable_restrict_iff_comap_subtype measurableSet_good).2 (good_aemeasurable _)
  have hb : AEMeasurable pathOf (μ.restrict goodᶜ) := by
    refine (measurable_const (a := ((0 : ℝ≥0∞), cadOrZero 0))).aemeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_good.compl] with p hp
    exact (pathOf_bad hp).symm
  have h := aemeasurable_union_iff.2 ⟨hg, hb⟩
  simpa only [union_compl_self, Measure.restrict_univ] using h

theorem Gap1_of : CriticalFK.P932.Gap1 := by
  intro c m μ hμ
  let := hμ
  have := P474.field_prob c
  have hf : AEMeasurable (fun w : ((Fin m → ℝ) × S05.D) × Fld dWin =>
      S44.familyPaths w.1.2 c w.2 w.1.1) (μ.prod (S44.levelLaw c)) := by
    apply aemeasurable_pi_iff.2
    intro i
    let r : ((Fin m → ℝ) × S05.D) × Fld dWin → BranchSeed :=
      fun w => (freshMarked w.1.2 (w.1.1 i), c, w.2)
    have hm : Measurable r :=
      (P474.measurable_fresh.comp
        (measurable_fst.snd.prodMk ((measurable_pi_apply i).comp measurable_fst.fst))).prodMk
          (measurable_const.prodMk measurable_snd)
    exact (pathOf_aemeasurable ((μ.prod (S44.levelLaw c)).map r)).comp_aemeasurable
      hm.aemeasurable
  exact P932.aemeasurable_section_map μ (S44.levelLaw c) hf

end CriticalFK.P996
#print axioms CriticalFK.P996.Gap1_of
