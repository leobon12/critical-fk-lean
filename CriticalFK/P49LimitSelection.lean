import CriticalFK.P49Sampling
import CriticalFK.ST2Named
import IGBlueprint.Lib.CurveBorel
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! In particular none
of the metric clauses of Theorem 1.1 is used in identifying the selected law. -/
noncomputable section
open MeasureTheory Filter Topology TopologicalSpace
namespace CriticalFK.P49

/-- Uniqueness uses the Hausdorff topology of probability measures on the
norm-field × weak-area state space and the nontrivial left-neighborhood filter. -/
theorem limit_unique {P L : ST2.Law}
    (hP : ST2.ConvergesInLaw ST2.subcriticalLaw P)
    (hL : ST2.ConvergesInLaw ST2.subcriticalLaw L) : P = L :=
  by
    letI : MetricSpace ST2.Sphere := IGBlueprint.Lib.CurveBorel.sphMetric
    let : SecondCountableTopology ST2.Sphere := IGBlueprint.Lib.CurveBorel.sph_secondCountable
    let : MetrizableSpace ST2.SphereProbability := inferInstance
    letI : MetricSpace ST2.SphereProbability := metrizableSpaceMetric ST2.SphereProbability
    let : MetricSpace ST2.State := inferInstance
    exact tendsto_nhds_unique hP hL

/-- Existence validates the epsilon defining `Pcrit`. -/
theorem Pcrit_converges_of_exists
    (h : ∃ L : ST2.Law, ST2.ConvergesInLaw ST2.subcriticalLaw L) :
    ST2.ConvergesInLaw ST2.subcriticalLaw ST2.Pcrit :=
  Classical.epsilon_spec h

/-- Every established limit is the existing ST2 selector; no new law is defined. -/
theorem limit_eq_Pcrit {L : ST2.Law}
    (h : ST2.ConvergesInLaw ST2.subcriticalLaw L) : L = ST2.Pcrit :=
  limit_unique h (Pcrit_converges_of_exists ⟨L, h⟩)

/-- The measure-level equality needed in P2.6 follows from an exact probability
version and convergence of that version. -/
theorem cylinderLimitLaw_eq_Pcrit
    (hp : IsProbabilityMeasure S01.cylinderLimitLaw)
    (hc : ST2.ConvergesInLaw ST2.subcriticalLaw
      (ST2.probabilityVersion S01.cylinderLimitLaw)) :
    S01.cylinderLimitLaw = (ST2.Pcrit : Measure ST2.State) := by
  have he := congrArg (fun P : ST2.Law => (P : Measure ST2.State)) (limit_eq_Pcrit hc)
  have hex := probabilityVersion_exact S01.cylinderLimitLaw hp
  exact hex.symm.trans he

end CriticalFK.P49
