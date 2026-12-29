import CriticalFK.P801LimitDefs
import CriticalFK.P203JointConsistency
import CriticalFK.P38ContinuationDefs

/-! The two distinct completion problems in P801.Gap8. Local observations
retain the signed counting measure, including the canonical side point.
All samplewise statements below are on a countable product of genuine
standard Borel sample spaces, not on an uncountable path-code law. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal

namespace CriticalFK.P1023
open S10

abbrev JointLocalSpace (n : ℕ) :=
  LocalAuxiliaryField (P203.fieldBall n) × Measure S10.Wall

abbrev LocalLaws := ∀ n : ℕ, ProbabilityMeasure (JointLocalSpace n)

/-- Limits of the original mixed joint laws, not separately chosen field
and wall marginals. Probability is part of the type of each local law. -/
def LocalLimits (p : Bool) (ρ : LocalLaws) : Prop :=
  ∀ n, Tendsto (fun R => tv (P203.mixedDiskLocalLaw p R n)
    (ρ n : Measure (JointLocalSpace n))) atTop (𝓝 0)

abbrev LocalSamples := ∀ n : ℕ, LocalAuxiliaryField (P203.fieldBall n) × WallSystem

theorem localSamples_standardBorel : StandardBorelSpace LocalSamples := by
  letI := P206.wall_standardBorel
  letI (n : ℕ) : StandardBorelSpace (LocalAuxiliaryField (P203.fieldBall n)) :=
    P203.local_auxiliary_standardBorel _ (P203.fieldBall_nonempty n)
  exact inferInstanceAs (StandardBorelSpace
    (∀ n : ℕ, LocalAuxiliaryField (P203.fieldBall n) × WallSystem))

def observation (n : ℕ) (x : LocalSamples) : JointLocalSpace n :=
  ((x n).1, P203.wallCounting (x n).2)

/-- Each local count has an actual wall-list realization. Lists may have
different slot numbers in different windows; compatibility concerns counts.
No global spherical diameter finiteness is assumed here. -/
structure LocalRealization (p : Bool) (ρ : LocalLaws)
    (P : Measure LocalSamples) : Prop where
  probability : IsProbabilityMeasure P
  law : ∀ n, P.map (observation n) = (ρ n : Measure (JointLocalSpace n))
  valid : ∀ᵐ x ∂P, ∀ n : ℕ, ValidSystem p (x n).2 ∧
    ∀ W, Occurs (x n).2 W → W.loop.trace ⊆ S43.disk ((n : ℝ) + 1)
  compatible : ∀ᵐ x ∂P, ∀ n m : ℕ, n ≤ m →
    ((x m).1.part (P203.fieldBall n) = (x n).1) ∧
    P203.localWallCounting (S43.disk ((n : ℝ) + 1)) (x m).2 =
      P203.wallCounting (x n).2

/-- The final enumeration preserves all local records on their original
sample space, and has the prescribed spherical loop marginal. -/
def GlobalReadout (p : Bool) (ν : ProbabilityMeasure ST3.LoopCollection)
    (P : Measure LocalSamples) (F : LocalSamples → WallSample) : Prop :=
  Measurable F ∧
  (∀ᵐ x ∂P, ValidSystem p (F x).2 ∧
    (∀ W, Occurs (F x).2 W → pole ∉ W.loop.trace) ∧
    ∀ n, P203.sphereLocalReadout n (F x) = observation n x) ∧
  P.map (fun x => unmarked (F x).2) = (ν : Measure ST3.LoopCollection)

theorem measurable_observation (n : ℕ) : Measurable (observation n) :=
  (measurable_pi_apply n).fst.prodMk
    (P203.measurable_wallCounting.comp (measurable_pi_apply n).snd)

theorem localLimits_consistent (hF : S43.U6_1a) {p : Bool} {ρ : LocalLaws}
    (hρ : LocalLimits p ρ) {m n : ℕ} (hnm : n ≤ m) :
    (ρ m : Measure (JointLocalSpace m)).map (P203.jointLocalRestriction m n) =
      (ρ n : Measure (JointLocalSpace n)) :=
  P203.jointLimits_consistent hF p (fun n => (ρ n : Measure (JointLocalSpace n)))
    hρ hnm

/-- Field identification is already available before any global gluing. -/
theorem localLimits_field (hF : S43.U6_1a) {p : Bool} {ρ : LocalLaws}
    (hρ : LocalLimits p ρ) (n : ℕ) :
    (ρ n : Measure (JointLocalSpace n)).map Prod.fst =
      auxiliaryLaw.map (localField (P203.fieldBall n)) := by
  have (R : ℕ) : IsFiniteMeasure (P203.mixedDiskLocalLaw p R n) :=
    P203.mixedDiskLocalLaw_finite hF p R n
  exact P203.measure_eq_of_common_tv_limit _ _ _
    (Lib.N25_2.tendsto_tv_map measurable_fst (hρ n))
    (P203.mixedDiskLocalLaw_field_tendsto hF p n)

theorem globalReadout_limit {p : Bool} {ρ : LocalLaws}
    {P : Measure LocalSamples} (hP : LocalRealization p ρ P)
    (hρ : LocalLimits p ρ) {ν : ProbabilityMeasure ST3.LoopCollection}
    {F : LocalSamples → WallSample} (hF : GlobalReadout p ν P F) :
    P203.LocalDiskLimit p (P.map F) := by
  intro n
  have he : (P.map F).map (P203.sphereLocalReadout n) =
      (ρ n : Measure (JointLocalSpace n)) := by
    rw [Measure.map_map (P203.measurable_sphereLocalReadout n) hF.1]
    exact (Measure.map_congr (hF.2.1.mono fun x hx => hx.2.2 n)).trans (hP.law n)
  rw [he]
  exact hρ n

end CriticalFK.P1023
