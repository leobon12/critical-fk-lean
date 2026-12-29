import CriticalFK.P1942Plan
import CriticalFK.P1967Cut

/-! P1967, part 4: every scene is well formed, for a fixed cast. The clause on the pole is a hypothesis here (`P1967Final`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1967
open ST3 S08 S48 P495 I01 P1637 P1699 P1816 P1942
open S10 (AuxiliaryField)
open S04 (boundaryLabel boundaryCircle)

/-- `QuantumChart.pull` reads the map only. -/
theorem pull_congr {q q' : S11.QuantumChart} (h : q.chart = q'.chart) (a : ℝ) {U : Window} (g : Fld U) : q.pull a g = q'.pull a g := by
  obtain ⟨d, c⟩ := q
  obtain ⟨d', c'⟩ := q'
  obtain rfl : c = c' := h
  rfl

theorem unit_scale (A : ℝ) (d : S04.DiskState) : S05.unitField 2 (scaleDisk A d) = shift (S05.unitField 2 d) (Real.log A / 2) :=
  MoT.S08J.chg_shift P104.conf_strip _ _

theorem retr_ext (e : SphereClosureMap) {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) : e (S11.closedRetraction z) = closureExtension e z := by
  rw [show closureExtension e z = e ⟨z,hz⟩ from dite_eq_left hz]
  exact congrArg e (S11.closedRetraction_of_mem ⟨z,hz⟩)

variable {F : (CutRecord × P1699.Marks) × AuxiliaryField → Bool × (Bool → Fld dWin)} {y : Cast}

theorem framed_of (hr : RecordGood y.1.1.1.1.1) (hh : RecordGood (here y.1)) (h1 : y.1.1.1.2 2 ∈ redSide y.1.1.1.1.1.1)
    (h2 : ST2.DistinctMarks y.1.1.1.2) (h3 : ST2.DistinctMarks y.1.1.2) : Framed y.1 := by
  refine ⟨hr.central_simple, hr.central_planar, h2, h1, h3, fun hm => hh.central_planar ?_⟩
  change OnePoint.infty ∈ (y.1.1.1.1.1.1.2.2.1.map (ST2.normalizingMap y.1.1.2).symm).trace
  rw [P38.loop_map_trace]
  refine ⟨_, hm, ?_⟩
  rw [Homeomorph.symm_apply_eq]
  exact ((ST2.normalizingMap_spec h3).2 2).symm

/-- The real field of the scene is the field of the record in the frame of J', with the height. -/
theorem real_eq (h : Framed y.1) : (sceneOf F y).real =
    shift (ST2.localField 2 (here y.1).1.1.1) (Real.log y.1.2 - Real.log y.1.1.1.1.1.2.1.1.1) := by
  have k : (K13.framed (faceAt y.1).1.1).1 = (here y.1).1.1 := congrArg (fun t : MarkedTarget => t.1.1) (face_target h)
  change shift (ST2.localField 2 (K13.framed (faceAt y.1).1.1).1.1) _ = _
  rw [k]; rfl

theorem loop_eq (h : Framed y.1) : (here y.1).1.2.2.1.trace = K13.frame (sceneOf F y).face.1.1 '' (sceneOf F y).face.1.2.1.trace := by
  have k : gaugeLoop .marks (faceAt y.1).1 = (here y.1).1.2.2.1 := congrArg (fun t : MarkedTarget => t.2.1.1) (face_target h)
  rw [← k]
  exact P38.loop_map_trace _ _

theorem root_chart (τ : P1854.Tapes) (b : Bool) : (P1854.chartAt (sceneOf F y) τ (b,[])).chart = (here y.1).2.2.1 b := by
  have e : (fun z : S07.ClosedDisk => P1854.emb (sceneOf F y) τ (b,[]) z) = (here y.1).2.2.1 b := by
    funext z
    exact congrArg ((here y.1).2.2.1 b) (S11.closedRetraction_of_mem z)
  change P1854.toMap _ = _
  rw [e]
  exact dite_eq_left ((here y.1).2.2.1 b).continuous

/-- The unit field of the root disk in the units of the sphere. -/
theorem root_unit (τ : P1854.Tapes) (b : Bool) : S05.unitField 2 (P1854.diskAt (sceneOf F y) τ (b,[])) =
    shift (S05.unitField 2 (pairDisk (recordPair (here y.1)) b)) (Real.log y.1.2 - Real.log y.1.1.1.1.1.2.1.1.1) := by
  change S05.unitField 2 (scaleDisk ((y.1.2 * 1) ^ 2) (scaleDisk (y.1.1.1.1.1.2.1.1.1 ^ 2)⁻¹ (pairDisk (recordPair (here y.1)) b))) = _
  rw [unit_scale, unit_scale, Lib.N25_2Pin.shift_shift]
  congr 1
  rw [mul_one, Real.log_inv, Real.log_pow, Real.log_pow]
  push_cast; ring

/-- **Shape for a fixed cast.** -/
theorem shape_of (hr : RecordGood y.1.1.1.1.1) (hh : RecordGood (here y.1)) (h1 : y.1.1.1.2 2 ∈ redSide y.1.1.1.1.1.1)
    (h2 : ST2.DistinctMarks y.1.1.1.2) (h3 : ST2.DistinctMarks y.1.1.2) (hs : 0 < y.1.2)
    (hv : ReadsAt y.2 (here y.1).1.2.2.1 (here y.1).2.2.1 (F ((y.1.1.1.1.1,y.1.1.2),y.2)))
    (hP : ∀ b, ∀ z ∈ points dWin, S11.NoPointPart (S05.unitField 2 (pairDisk (recordPair (here y.1)) b)) z) : P1854.Shape (sceneOf F y) := by
  have hf := framed_of hr hh h1 h2 h3
  have hx : (-1 : ℂ) ∈ boundaryCircle := by norm_num [boundaryCircle]
  refine ⟨hs, fun b => ⟨P91.label_mem _ hx _, ?_⟩, fun t => ?_, ?_, fun b => hv.roots b, fun τ b => ?_⟩
  · exact (hr.regular b).2.1
  · obtain ⟨H₀, -, k₀, -⟩ := record_chart hh false
    obtain ⟨H₁, -, k₁, -⟩ := record_chart hh true
    have hm : ∀ side u v, (sideDisk (recordPair (here y.1)) side u).label v ∈ Metric.closedBall (0 : ℂ) 1 := fun side u v => by
      rw [record_side_label hh side u v]
      exact Metric.sphere_subset_closedBall (mem_sphere_zero_iff_norm.mpr (P91.label_mem _ hx _))
    have k := record_labels_match hh H₀ H₁ k₀ k₁ y.1.1.1.1.2 t
    rw [k₀ _ (hm _ _ _), k₁ _ (hm _ _ _), ← retr_ext _ (hm _ _ _), ← retr_ext _ (hm _ _ _)] at k
    exact k
  · obtain ⟨W, w1, w2, w3⟩ := hv.wall
    exact ⟨W, w1, w2, by rw [w3]; exact loop_eq hf⟩
  · have hc := root_chart (F := F) (y := y) τ b
    have cut := hh.cut b
    have fit : P223.Fits (P1854.chartAt (sceneOf F y) τ (b,[])) (K13.caller (sliceOf y.2 (here y.1).1.2.2.1 ((here y.1).2.2.1 b))
        (rootAt y.2 (here y.1).1.2.2.1 ((here y.1).2.2.1 b) b)).node.domain := cut_fits cut (hh.chart_injective b) hc (hv.region b)
    refine ⟨(hv.roots b).1, ⟨fit.1, fit.2, ?_⟩, ?_⟩
    · change (P1854.chartAt (sceneOf F y) τ (b,[])).Pulls 2 (sceneOf F y).real (S05.unitField 2 (P1854.diskAt (sceneOf F y) τ (b,[])))
      rw [root_unit, real_eq hf]
      exact pulls_resc fit (cut_pulls cut hc fit fun z hz => hP b z (by rw [P189.points_disk]; exact hz.1)) _
    · exact (pull_congr hc 0 _).trans (hv.scalar b)

end CriticalFK.P1967
