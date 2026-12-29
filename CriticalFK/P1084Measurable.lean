import CriticalFK.P1084Exhaust

/-! Measurability checks for the finite-disk observations used by the plan. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1084
open S10 P38 P203

theorem measurable_nodeShift (hF : S43.U6_1a) (R : ℕ) (s : List ℕ) :
    Measurable (fun x : ℝ × Fld (fieldBall R) =>
      nodeShift (fieldBall R) x.1 x.2 s) := by
  cases s with
  | nil => exact measurable_const
  | cons i s =>
    have hm := measurable_nodeWall hF.1 (fieldBall_boundedDisk R).2 (i :: s)
    have hl := P206.measurable_wallCode.snd.snd.comp hm
    have hh := (measurable_of_countable integerHeight).comp hl
    exact hh.sub (((measurable_nodeState hF.1 (fieldBall R) s).snd.add
      (measurable_nodeState hF.1 (fieldBall R) (i :: s)).snd).div_const 2)

theorem measurable_nodeSample (hF : S43.U6_1a) (R : ℕ) (c : ℝ) (s : List ℕ) :
    Measurable (nodeSample R c s) := by
  have hp : Measurable (fun h : Fld (fieldBall R) => (c, h)) :=
    measurable_const.prodMk measurable_id
  have hs := (measurable_nodeShift hF R s).comp hp
  have hw := (measurable_nodeWall hF.1 (fieldBall_boundedDisk R).2 s).comp hp
  dsimp only [Function.comp_def] at hs hw
  change Measurable (fun h : Fld (fieldBall R) =>
    ((h, nodeShift (fieldBall R) c h s), nodeWall (fieldBall R) c h s))
  exact (measurable_id.prodMk hs).prodMk hw

theorem measurableSet_nodeActive (hF : S43.U6_1a) (R : ℕ) (c : ℝ) (s : List ℕ) :
    MeasurableSet {h : Fld (fieldBall R) | s ≠ [] ∧ ActiveNode (fieldBall R) c h s} :=
  (MeasurableSet.const _).inter
    ((measurableSet_activeNode hF.1 (fieldBall R) s).preimage
      (measurable_const.prodMk measurable_id))

theorem measurable_diskEval (R : ℕ) (φ : PlaneTest) : Measurable (diskEval R φ) :=
  ((LQGMetric.measurable_distOn_apply (asTest (fieldBall R) φ)).comp
    measurable_fst.fst).add (measurable_fst.snd.mul_const (mass φ))

theorem measurable_diskJoint (R : ℕ) (φ ψ : PlaneTest) :
    Measurable (diskJoint R φ ψ) :=
  Lib.N27_1Fin.cis_cont.measurable.comp
    ((measurable_diskEval R φ).add (measurable_diskEval R ψ))

theorem norm_diskJoint (R : ℕ) (φ ψ : PlaneTest) (x : DiskPalmSample R) :
    ‖diskJoint R φ ψ x‖ = 1 := Lib.N27_1Fin.norm_cis_one _

theorem measurableSet_pole_left : MeasurableSet {W : S10.Wall | pole ∈ W.side .left} := by
  letI := P12.loop_secondCountable
  exact (P206.measurable_wallCode.fst.prodMk
    (P206.measurable_wallCode.snd.fst.prodMk measurable_const))
      P205.isOpen_component.measurableSet

theorem measurable_sideCharacter (s : Side) (φ : PlaneTest) :
    Measurable (sideCharacter s φ) := P206.measurable_side_character s φ (mass φ)

theorem measurable_diskInner (R : ℕ) (φ ψ : PlaneTest) :
    Measurable (diskInner R φ ψ) := by
  have hφ := Lib.N27_1Fin.cis_cont.measurable.comp (measurable_diskEval R φ)
  have hψ := Lib.N27_1Fin.cis_cont.measurable.comp (measurable_diskEval R ψ)
  exact (hφ.mul ((measurable_sideCharacter .right ψ).comp measurable_snd)).ite
    (measurableSet_pole_left.preimage measurable_snd)
    (((measurable_sideCharacter .left φ).comp measurable_snd).mul hψ)

end CriticalFK.P1084
