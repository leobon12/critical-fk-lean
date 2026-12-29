import CriticalFK.P977Closed

/-! Launch seeds patched to have valid marks, and the target chart of a
patched seed at a random quantum time. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped NNReal ENNReal Classical
namespace CriticalFK.P977
open S05 S07 P474 P928

theorem measurableSet_marks : MeasurableSet {p : BranchSeed | P112.Marks p.1} :=
  ((P91.measurableSet_circle.preimage measurable_fst.snd).inter
    ((P91.measurableSet_circle.preimage measurable_snd).inter
      (measurableSet_eq_fun measurable_fst.snd measurable_snd).compl)).preimage measurable_fst

def basePoint : BranchSeed := ((((0, 0, 0), 1), -1), 0, 0)

theorem basePoint_marks : P112.Marks basePoint.1 := by
  refine ⟨?_, ?_, ?_⟩
  · change ‖(1 : ℂ)‖ = 1; simp
  · change ‖(-1 : ℂ)‖ = 1; simp
  · change (1 : ℂ) ≠ -1; norm_num

def patch (p : BranchSeed) : BranchSeed := if P112.Marks p.1 then p else basePoint

theorem patch_marks (p : BranchSeed) : P112.Marks (patch p).1 := by
  unfold patch
  split_ifs with h
  · exact h
  · exact basePoint_marks

theorem patch_meas : Measurable patch :=
  Measurable.ite measurableSet_marks measurable_id measurable_const

def patched (ht : S44.Q13_transport) {X : Type} [MeasurableSpace X] {S : X → BranchSeed}
    (hS : Measurable S) : TameSamples X where
  disk x := (patch (S x)).1
  geo x := S44.geo (patch (S x)).2.1 (patch (S x)).1.1.2 (patch (S x)).1.2 (patch (S x)).2.2
  disk_meas := (patch_meas.comp hS).fst
  geo_meas := by
    have h := patch_meas.comp hS
    exact (P474.measurable_geo ht).comp
      (h.snd.fst.prodMk (h.fst.fst.snd.prodMk (h.fst.snd.prodMk h.snd.snd)))
  marks x := patch_marks (S x)
  tame x := by
    change P103.Tame (S44.signedExploration _ _ _ _).geometry
    rw [S44.geometry_eq _ _ _ _ (patch_marks (S x))]
    exact ⟨(S44.steady_crit _).1, S44.half_crit _⟩

/-- The remaining chart at a history-selected time, jointly in the chart argument. -/
theorem target_closed (ht : S44.Q13_transport) {X : Type} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {S : X → BranchSeed} (hS : Measurable S)
    {t : X → ℝ≥0} (hT : AEMeasurable t μ) :
    JointVersion μ (fun x => cl (componentChart (targetComponent
      ((patched ht hS).disk x) ((patched ht hS).geo x)
      (completeAt 2 ((patched ht hS).disk x) ((patched ht hS).geo x) (t x))))) := by
  let P := patched ht hS
  have hc := P.complete_aemeasurable_of_ae 2 μ hT
  let V := P.targetRegion hc.measurable_mk
  have hm : Measurable (Function.uncurry fun (x : X) (z : ℂ) =>
      closedComponentChart (points (V.region x)) z) :=
    (V.comp (fun q : X × ℂ => q.1) measurable_fst).closedChart_meas measurable_snd
  refine ⟨_, hm, ?_⟩
  filter_upwards [hc.ae_eq_mk] with x hx
  funext z
  rw [P.targetRegion_eq hc.measurable_mk x, ← hx]
  rfl

end CriticalFK.P977
