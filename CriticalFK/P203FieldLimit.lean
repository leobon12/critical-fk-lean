import CriticalFK.S10DefsField
import IGBlueprint.Lib.N25_2Two
import IGBlueprint.Lib.N21_2AnchorRestrict

/-! The field limit in the signed sphere construction, in the exact quotient
used by S10. The analytic input is the proved expanding-domain total-variation
theorem, IG II node 25.2. Geometric stopping-domain hypotheses remain explicit. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal

namespace CriticalFK.P203
open S10 Lib.N25_2

theorem localAuxiliaryLaw_eq_reduced_pin {V : Window}
    (hV : (points V).Nonempty) :
    ((Gauge.turns commonPeriod).planeLaw V).map (reduceField commonPeriod) =
      auxiliaryLaw.map (localField V) := by
  have hr : Measurable (reduceField (U := V) commonPeriod) := fun _ h => h
  have hm := (Lib.N25_2Pin.measurable_pin_turns hV commonPeriod_pos).comp
    ((Lib.N25_2.measurable_restrictField le_top).comp
      (Lib.N21_2.measurable_rep commonPeriod_pos))
  change Measurable (fun J : AuxiliaryField =>
    (Gauge.turns commonPeriod).pin (restrictField V J.rep)) at hm
  change ((wpField commonPeriod).map (fun J : AuxiliaryField =>
    (Gauge.turns commonPeriod).pin (restrictField V J.rep))).map
      (reduceField commonPeriod) = (wpField commonPeriod).map (localField V)
  rw [Measure.map_map hr hm]
  apply Measure.map_congr
  filter_upwards [] with J
  exact (Lib.N25_2Pin.rep_spec hV commonPeriod_pos
    (reduceField commonPeriod (restrictField V J.rep))).1

theorem dirichletLocalLaw_eq_reduced_pin {U V : Window}
    (hVU : V ≤ U) (hV : (points V).Nonempty) (m : ℂ → ℝ) :
    ((Gauge.turns commonPeriod).properLaw U m V).map (reduceField commonPeriod) =
      (gffLaw U m).map (fun h => reduceField commonPeriod (restrictField V h)) := by
  have hr : Measurable (reduceField (U := V) commonPeriod) := fun _ h => h
  have hm := (Lib.N25_2Pin.measurable_pin_turns hV commonPeriod_pos).comp
    (Lib.N25_2.measurable_restrictField hVU)
  change ((gffLaw U m).map ((Gauge.turns commonPeriod).pin ∘ restrictField V)).map
    (reduceField commonPeriod) = _
  rw [Measure.map_map hr hm]
  apply Measure.map_congr
  filter_upwards [] with h
  exact (Lib.N25_2Pin.rep_spec hV commonPeriod_pos
    (reduceField commonPeriod (restrictField V h))).1

/-- A fixed ball sees the correct scalar field modulo the common period as
the Dirichlet boundary recedes. No covariance-limit assumption is needed. -/
theorem dirichlet_localField_tendsto (z : ℂ) (r : ℝ) (hr : 0 < r)
    (U : ℕ → Window) (m : ℕ → ℂ → ℝ) (R : ℕ → ℝ)
    (hU : ∀ n, Greenian (U n) ∧ Harmonic (points (U n)) (m n) ∧
      Metric.ball z (R n) ⊆ points (U n))
    (hR : Tendsto R atTop atTop)
    (hC : ∃ C, ∀ n, ∀ w ∈ points (U n), |m n w| ≤ C) :
    Tendsto (fun n => tv
      ((gffLaw (U n) (m n)).map (fun h =>
        reduceField commonPeriod (restrictField (win (Metric.ball z r)) h)))
      (auxiliaryLaw.map (localField (win (Metric.ball z r))))) atTop (𝓝 0) := by
  let V := win (Metric.ball z r)
  have hpoints : points V = Metric.ball z r := Lib.N25_2.points_ballWin z r
  have hV : (points V).Nonempty := ⟨z, hpoints.symm ▸ Metric.mem_ball_self hr⟩
  have (n : ℕ) : IsProbabilityMeasure (gffLaw (U n) (m n)) :=
    isProbabilityMeasure_gffLaw (hU n).1.2
      ((continuousOn_of_harmonic (hU n).2.1).locallyIntegrableOn
        (U n).isOpen.measurableSet)
  have : IsProbabilityMeasure (wpField commonPeriod) := auxiliaryLaw_probability
  have (n : ℕ) : IsFiniteMeasure ((Gauge.turns commonPeriod).properLaw (U n) (m n) V) :=
    inferInstanceAs (IsFiniteMeasure ((gffLaw (U n) (m n)).map _))
  have : IsFiniteMeasure ((Gauge.turns commonPeriod).planeLaw V) :=
    inferInstanceAs (IsFiniteMeasure ((wpField commonPeriod).map _))
  have hreduce : Measurable (reduceField (U := V) commonPeriod) := fun _ h => h
  have hT := tendsto_tv_map hreduce
    (clause_two (g := .turns commonPeriod) commonPeriod_pos z r hr U m R hU hR hC)
  rw [localAuxiliaryLaw_eq_reduced_pin hV] at hT
  apply hT.congr'
  filter_upwards [hR.eventually_ge_atTop r] with n hn
  have hVU : V ≤ U n := by
    intro w hw
    apply (hU n).2.2
    exact (Metric.ball_subset_ball hn) (hpoints ▸ hw)
  rw [dirichletLocalLaw_eq_reduced_pin hVU hV]

end CriticalFK.P203
