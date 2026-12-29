import CriticalFK.ST3Topology
import MoT.S05M2
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-! The measurable objects used in P39. The ambient space includes nonsimple
loops; no choice of a parametrization is used to define a random variable. -/
noncomputable section
open Set Topology MeasureTheory
open scoped ENNReal
namespace CriticalFK.P39
open ST3

abbrev TraceSpace := TopologicalSpace.NonemptyCompacts Sphere
instance traceMeasurableSpace : MeasurableSpace TraceSpace := borel TraceSpace
instance traceBorelSpace : BorelSpace TraceSpace := ⟨rfl⟩

def traceCompact (a : Loop) : TraceSpace :=
  ⟨⟨a.trace, isCompact_range (Quot.out a).continuous⟩, Set.range_nonempty _⟩

def planeTrace (a : Loop) : Set ℂ := OnePoint.some ⁻¹' a.trace

def complementWindow (a : Loop) : IGBlueprint.Window :=
  ⟨(planeTrace a)ᶜ,
    ((traceCompact a).isCompact.isClosed.preimage OnePoint.continuous_coe).isOpen_compl⟩

def componentWindow (a : Loop) (z : ℂ) : IGBlueprint.Window :=
  MoT.S05M2.cpt (complementWindow a) z

abbrev OpenDisk := Metric.ball (0 : ℂ) 1
abbrev InteriorMap := C(OpenDisk, ℂ)

/-- The normalized map, identically zero when the component is not a proper
simply connected domain. Its target carries the compact-open Borel structure. -/
def interiorMap (a : Loop) (z : ℂ) : InteriorMap :=
  ⟨fun w => MoT.S05M2.rmap (complementWindow a) z w,
    (MoT.S05M2.rmap_diff _ _).continuousOn.domRestrict⟩

def interiorInverse (a : Loop) (z w : ℂ) : ℂ :=
  MoT.S05M2.rinv (complementWindow a) z w

def conformalRadius (a : Loop) (z : ℂ) : ℝ :=
  ‖deriv (MoT.S05M2.rmap (complementWindow a) z) 0‖

/-- Every occurrence contributes, including repeated copies of the same loop. -/
def countingMeasure (Γ : LoopCollection) : Measure Loop :=
  Measure.sum (fun i : Occurrence Γ => Measure.dirac (occurrenceLoop i))

end CriticalFK.P39
