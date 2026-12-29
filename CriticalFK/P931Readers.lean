import CriticalFK.P474TameLengths
import CriticalFK.P474NullCadlag
import CriticalFK.P474RandomRegularity
import CriticalFK.P474MixtureInputs
import CriticalFK.P474PlanDefs

/-! Universal measurability of the path part of a signed branch. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped NNReal ENNReal Classical
namespace CriticalFK.P931
open S07

private theorem tame_signed (c : ℝ) (x y : ℂ) (J : Fld dWin) :
    P103.Tame (S44.geo c x y J) := by
  refine ⟨(S44.steady_signed c x y J).1, ?_⟩
  intro t
  by_cases h : S44.GoodMarks x y
  · change 0 ≤ ((S44.signedExploration c x y J).geometry.full t).im
    rw [S44.geometry_eq c x y J h]
    exact S44.half_crit _ t
  · simp [S44.geo, S44.signedExploration, S44.signedExplorationFamily, h,
      S05.emptyGeometry]

private theorem empty_path (d : S05.MarkedD) :
    branchPath (cutReadout 2 (d, S05.emptyGeometry)) = (0, S05.constantLengths 0) := by
  have hd := P474.no_tours_duration 2 d
    (g := S05.emptyGeometry) (fun _ => rfl)
  apply Prod.ext
  · exact hd
  · apply Subtype.ext
    change (S05.lengthReadout 2 d S05.emptyGeometry).val = _
    rw [S05.lengthReadout_two, S05.pathReadout_of (z := S05.constantLengths 0)
      (Filter.Eventually.of_forall fun t _ => ?_)]
    change (0 : S05.Split) = S05.rawSplit 2 d S05.emptyGeometry t.toNNReal
    rw [S05.rawSplit, hd]
    exact (ite_eq_right not_lt_zero).symm

private theorem fixed_marks : P112.Marks (geometricMarks 1 (-1)) := by
  constructor
  · change (1 : ℂ) ∈ S04.boundaryCircle
    norm_num [S04.boundaryCircle, Metric.mem_sphere, dist_zero_right]
  constructor
  · change (-1 : ℂ) ∈ S04.boundaryCircle
    norm_num [S04.boundaryCircle, Metric.mem_sphere, dist_zero_right]
  · norm_num [geometricMarks]

/-- The stored path of the input is almost everywhere measurable. -/
theorem path_aemeasurable (ht : S44.Q13_transport) (c : ℝ)
    (μ : Measure P474.FieldInput) [SFinite μ] :
    AEMeasurable (P474.inputPath c) μ := by
  let D : P474.FieldInput → S05.MarkedD := fun w =>
    if P112.Marks w.1 then w.1 else geometricMarks 1 (-1)
  have hD : Measurable D := Measurable.ite
    (measurable_fst P474.measurableSet_marks) measurable_fst measurable_const
  let P : P474.TameSamples P474.FieldInput := {
    disk := D
    geo := fun w => S44.geo c w.1.1.2 w.1.2 w.2
    disk_meas := hD
    geo_meas := (P474.measurable_geo ht).comp
      (measurable_const.prodMk (measurable_fst.fst.snd.prodMk
        (measurable_fst.snd.prodMk measurable_snd)))
    marks := fun w => by
      dsimp [D]
      split_ifs with h
      · exact h
      · exact fixed_marks
    tame := fun w => tame_signed _ _ _ _ }
  have hc : ∀ w, Continuous (P.geo w).driver := fun w =>
    (S44.steady_signed c w.1.1.2 w.1.2 w.2).2.2.1
  have hl : AEMeasurable (fun w => S05.lengthReadout 2 (P.disk w) (P.geo w)) μ :=
    P.lengthReadout_two_aemeasurable hc (fun d g => S05.lengthReadout_two d g) μ
  have hp := (P.duration_aemeasurable 2 μ).prodMk hl
  convert hp using 1
  funext w
  by_cases h : P112.Marks w.1
  · simp only [P474.inputPath, S44.branchInField, S44.signedSample,
      S44.geo, branchPath, cutReadout, P, D, if_pos h]
    rfl
  · have hg : P.geo w = S05.emptyGeometry := by
      have h' : ¬ S44.GoodMarks w.1.1.2 w.1.2 := h
      simp [P, S44.geo, S44.signedExploration, S44.signedExplorationFamily, h']
    change branchPath (cutReadout 2 (w.1, P.geo w)) =
      branchPath (cutReadout 2 (P.disk w, P.geo w))
    rw [hg, empty_path, empty_path]

/-- Labels and disks may depend on the sample, including on its entire parent path. -/
theorem family_aemeasurable (ht : S44.Q13_transport) (c : ℝ) {m : ℕ}
    (μ : Measure (S05.D × (Fin m → ℝ) × Fld dWin)) [IsFiniteMeasure μ] :
    AEMeasurable (fun p => S44.familyPaths p.1 c p.2.2 p.2.1) μ := by
  apply aemeasurable_pi_iff.2
  intro i
  let f : (S05.D × (Fin m → ℝ) × Fld dWin) → P474.FieldInput :=
    fun p => (freshMarked p.1 (p.2.1 i), p.2.2)
  have hf : Measurable f :=
    (P474.measurable_fresh.comp (measurable_fst.prodMk
      ((measurable_pi_apply i).comp measurable_snd.fst))).prodMk measurable_snd.snd
  exact (path_aemeasurable ht c (μ.map f)).comp_aemeasurable hf.aemeasurable

end CriticalFK.P931
