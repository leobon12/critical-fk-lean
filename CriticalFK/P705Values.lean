import CriticalFK.P705Defs
import CriticalFK.P514Marginals
import CriticalFK.P589Passage

/-! P705: passage values as a Borel reading of one finite map, and their profiles at the limit. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P705
open I01

/-- Passage cost of test q with buffer k, unit t, in the chart of the three marks. -/
def palmValue (t : ℝ) (z : PalmSample) (q k : ℕ) : ℝ≥0∞ :=
  ⨅ w : {w : WalkCode // w.Valid z.2.1 ∧ (tests q k).Reads (walkPoint z.2.1 w)},
    ENNReal.ofReal ((w.val.steps.length : ℝ) / t)

theorem palmValue_measurable (t : ℝ) (q k : ℕ) : Measurable fun z => palmValue t z q k := by
  apply P191.measurable_sigma_out
  intro n
  change Measurable fun z : FiniteSample n × ST1.Flag (ST4.size n) =>
    ⨅ w : {w : WalkCode // w.Valid z.1 ∧ (tests q k).Reads (walkPoint z.1 w)},
      ENNReal.ofReal ((w.val.steps.length : ℝ) / t)
  simp only [iInf_subtype]
  apply Measurable.iInf
  intro w
  apply P502.measurable_iInf_prop _ measurable_const
  have ha := (P502.reads_measurableSet q k).preimage
      (P589.chartWalk_measurable (Prod.fst : FiniteSample n × ST1.Flag (ST4.size n) → _) measurable_fst w
        (fun _ => ContinuousMap.id _) measurable_const)
  have hv := (P502.valid_measurableSet w).preimage
    (measurable_fst : Measurable (Prod.fst : FiniteSample n × ST1.Flag (ST4.size n) → _))
  convert hv.inter ha using 1
  ext z
  change (_ ∧ _) ↔ (_ ∧ _)
  by_cases h : w.Valid z.1
  · simp [P589.chartWalk, h]
  · simp [h]

variable {Ω : Type} [MeasurableSpace Ω]

theorem ordinary_value (x : OrdinaryData Ω) (ξ : ℝ) (i : ℤ) (ω : Ω) (j q k : ℕ) :
    (x.observations ξ i ω).value j q k =
      palmValue (x.unit j * S18.weight ξ i) (x.finite i j ω) q k := rfl

theorem surface_value (y : RawSurfaceData Ω) (T : CostUnits) (ω : Ω) (l j q k : ℕ) :
    (surfaceValues .finite y T j ω l q k).1 = palmValue (T.passage l j) (y.primary.finite j ω) q k := by
  simp only [surfaceValues, valuesOf, show surfaceMap .finite y ω = fun _ => ContinuousMap.id _ from
    funext fun _ => stageMap_finite _ _]
  rfl

theorem surface_profile (y : RawSurfaceData Ω) (T : CostUnits) (ω : Ω) (l q : ℕ) :
    (surfaceProfiles .finite y T ω l q).1 =
      (⨆ k, liminf (fun j => palmValue (T.passage l j) (y.primary.finite j ω) q k) atTop,
        ⨆ k, limsup (fun j => palmValue (T.passage l j) (y.primary.finite j ω) q k) atTop) := by
  simp only [surfaceProfiles, profilesOf, show surfaceMap .finite y ω = fun _ => ContinuousMap.id _ from
    funext fun _ => stageMap_finite _ _]
  rfl

/-- Both profiles of a limiting array. -/
def limitProfiles (v : ℕ → ℕ → ℝ≥0∞) : PassageProfiles := (fun q => ⨆ k, v q k,fun q => ⨆ k, v q k)

theorem limitProfiles_measurable : Measurable limitProfiles := by
  have h : Measurable fun v : ℕ → ℕ → ℝ≥0∞ => fun q => ⨆ k, v q k :=
    Measurable.of_eval fun q => Measurable.iSup fun k => by
      have h1 : Measurable fun v : ℕ → ℕ → ℝ≥0∞ => v q := measurable_pi_apply q
      exact (measurable_pi_apply k).comp h1
  exact h.prodMk h

end CriticalFK.P705
