import CriticalFK.P1641Plan
import CriticalFK.P209Sides

/-! P1672: one parametrization is fixed for every loop of every class; the placed loop is a Borel function of the stage. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1672
open I01 P557 P1641 ST3

local instance : PolishSpace Loop := loop_polish

/-- The interface loops of a class. -/
abbrev Src (c : Cls) := ST1.Interface c.map.1.val c.map.2

instance src_finite (c : Cls) : Finite (Src c) := inferInstance

/-- The trace of a loop on the sphere of the class. -/
abbrev tr (c : Cls) (i : Src c) : Set (ST1.FlagSphere c.map.1.val) := ST1.interfaceTrace c.map.1.val c.map.2 i

/-- The trace has a simple parametrization. -/
def Par (c : Cls) (i : Src c) : Prop :=
  ∃ σ : C(LoopCircle,ST1.FlagSphere c.map.1.val), Function.Injective σ ∧ range σ = tr c i

/-- The placement of a stage after a curve on the sphere of the class. -/
def after (c : Cls) (s : Stage) (σ : C(LoopCircle,ST1.FlagSphere c.map.1.val)) : ParametrizedLoop :=
  (⟨move c s,move_continuous c s⟩ : C(ST1.FlagSphere c.map.1.val,ST1.Sphere)).comp σ

theorem after_measurable (c : Cls) (σ : C(LoopCircle,ST1.FlagSphere c.map.1.val)) : Measurable fun s => after c s σ :=
  (ContinuousMap.measurable_iff_eval (X := LoopCircle) (Y := ST1.Sphere)).2 fun t => move_measurable c (σ t)

/-- The placed loop, through the fixed parametrization. -/
def lp (c : Cls) (i : Src c) (s : Stage) : Loop :=
  if h : Par c i then loopOf (after c s h.choose) else loopOf (ContinuousMap.const _ OnePoint.infty)

theorem lp_measurable (c : Cls) (i : Src c) : Measurable (lp c i) := by
  unfold lp
  split_ifs with h
  · exact loopOf_continuous.measurable.comp (after_measurable c _)
  · exact measurable_const

/-- The placement, read on the sphere of the class. -/
def pl (s : Stage) : ST1.FlagSphere (cls s.1).map.1.val ≃ₜ ST1.Sphere := place s

theorem pl_eq (s : Stage) (q) : move (cls s.1) s q = pl s q := move_cls s q

theorem after_simple (s : Stage) {σ : C(LoopCircle,ST1.FlagSphere (cls s.1).map.1.val)} (hσ : Function.Injective σ) :
    Function.Injective (after (cls s.1) s σ) := fun t u h => by
  refine hσ ((pl s).injective ?_)
  rw [← pl_eq, ← pl_eq]; exact h

theorem after_range (s : Stage) (σ : C(LoopCircle,ST1.FlagSphere (cls s.1).map.1.val)) :
    range (after (cls s.1) s σ) = pl s '' range σ := by
  rw [← range_comp]
  exact congrArg range (funext fun t => pl_eq s (σ t))

/-- Every simple parametrization of the placed trace is the fixed loop. -/
theorem lp_eq (s : Stage) (i : Src (cls s.1)) {η : ParametrizedLoop} (h1 : Function.Injective η)
    (h2 : range η = pl s '' tr (cls s.1) i) : Par (cls s.1) i ∧ loopOf η = lp (cls s.1) i s := by
  have h : Par (cls s.1) i := by
    refine ⟨(⟨(pl s).symm,(pl s).symm.continuous⟩ : C(ST1.Sphere,ST1.FlagSphere (cls s.1).map.1.val)).comp η,
      (pl s).symm.injective.comp h1,?_⟩
    change range ((pl s).symm ∘ η) = _
    rw [range_comp, h2, ← image_comp]
    convert image_id _ using 2
    exact funext fun q => (pl s).symm_apply_apply q
  refine ⟨h,?_⟩
  rw [lp, dite_eq_left h]
  refine P209.loop_eq_of_trace_eq ⟨η,rfl,h1⟩ ⟨_,rfl,after_simple s h.choose_spec.1⟩ ?_
  rw [trace_loopOf, trace_loopOf, h2, after_range, h.choose_spec.2]

end CriticalFK.P1672
