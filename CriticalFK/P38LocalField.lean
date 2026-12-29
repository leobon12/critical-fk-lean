import CriticalFK.P38Period
import IGBlueprint.Lib.N25_2Two
import IGBlueprint.Lib.N21_2AnchorRestrict

/-! Local total variation convergence for the unsigned, period-2λ field.
This is a field theorem; identifying the nested loops on the common window
requires the separate separating-loop argument. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint

namespace CriticalFK.P38
open Lib.N25_2

def localUnsignedField (V : Window) (J : WPField unsignedPeriod) :
    ModField V unsignedPeriod :=
  reduceField unsignedPeriod (restrictField V J.rep)

theorem measurable_localUnsignedField (V : Window) :
    Measurable (localUnsignedField V) := by
  have hr : Measurable (reduceField (U := V) unsignedPeriod) := fun _ h => h
  exact hr.comp
    ((Lib.N25_2.measurable_restrictField le_top).comp
      (Lib.N21_2.measurable_rep unsignedPeriod_pos))

theorem unsignedLocalLaw_eq_reduced_pin {V : Window}
    (hV : (points V).Nonempty) :
    ((Gauge.turns unsignedPeriod).planeLaw V).map (reduceField unsignedPeriod) =
      (wpField unsignedPeriod).map (localUnsignedField V) := by
  have hr : Measurable (reduceField (U := V) unsignedPeriod) := fun _ h => h
  have hm := (Lib.N25_2Pin.measurable_pin_turns hV unsignedPeriod_pos).comp
    ((Lib.N25_2.measurable_restrictField le_top).comp
      (Lib.N21_2.measurable_rep unsignedPeriod_pos))
  change Measurable (fun J : WPField unsignedPeriod =>
    (Gauge.turns unsignedPeriod).pin (restrictField V J.rep)) at hm
  change ((wpField unsignedPeriod).map (fun J : WPField unsignedPeriod =>
    (Gauge.turns unsignedPeriod).pin (restrictField V J.rep))).map
      (reduceField unsignedPeriod) = _
  rw [Measure.map_map hr hm]
  apply Measure.map_congr
  filter_upwards [] with J
  exact (Lib.N25_2Pin.rep_spec hV unsignedPeriod_pos
    (reduceField unsignedPeriod (restrictField V J.rep))).1

theorem dirichletUnsignedLaw_eq_reduced_pin {U V : Window}
    (hVU : V ≤ U) (hV : (points V).Nonempty) (m : ℂ → ℝ) :
    ((Gauge.turns unsignedPeriod).properLaw U m V).map (reduceField unsignedPeriod) =
      (gffLaw U m).map (fun h => reduceField unsignedPeriod (restrictField V h)) := by
  have hr : Measurable (reduceField (U := V) unsignedPeriod) := fun _ h => h
  have hm := (Lib.N25_2Pin.measurable_pin_turns hV unsignedPeriod_pos).comp
    (Lib.N25_2.measurable_restrictField hVU)
  change ((gffLaw U m).map ((Gauge.turns unsignedPeriod).pin ∘ restrictField V)).map
    (reduceField unsignedPeriod) = _
  rw [Measure.map_map hr hm]
  apply Measure.map_congr
  filter_upwards [] with h
  exact (Lib.N25_2Pin.rep_spec hV unsignedPeriod_pos
    (reduceField unsignedPeriod (restrictField V h))).1

theorem dirichlet_unsigned_local_tendsto (z : ℂ) (r : ℝ) (hr : 0 < r)
    (U : ℕ → Window) (m : ℕ → ℂ → ℝ) (R : ℕ → ℝ)
    (hU : ∀ n, Greenian (U n) ∧ Harmonic (points (U n)) (m n) ∧
      Metric.ball z (R n) ⊆ points (U n))
    (hR : Tendsto R atTop atTop)
    (hC : ∃ C, ∀ n, ∀ w ∈ points (U n), |m n w| ≤ C) :
    Tendsto (fun n => tv
      ((gffLaw (U n) (m n)).map (fun h =>
        reduceField unsignedPeriod (restrictField (win (Metric.ball z r)) h)))
      ((wpField unsignedPeriod).map (localUnsignedField (win (Metric.ball z r)))))
      atTop (𝓝 0) := by
  let V := win (Metric.ball z r)
  have hpoints : points V = Metric.ball z r := Lib.N25_2.points_ballWin z r
  have hV : (points V).Nonempty := ⟨z, hpoints.symm ▸ Metric.mem_ball_self hr⟩
  have (n : ℕ) : IsProbabilityMeasure (gffLaw (U n) (m n)) :=
    isProbabilityMeasure_gffLaw (hU n).1.2
      ((continuousOn_of_harmonic (hU n).2.1).locallyIntegrableOn
        (U n).isOpen.measurableSet)
  have : IsProbabilityMeasure (wpField unsignedPeriod) :=
    (Classical.epsilon_spec (Lib.N21_2.exists_isWPField unsignedPeriod_pos)).1
  have (n : ℕ) : IsFiniteMeasure ((Gauge.turns unsignedPeriod).properLaw (U n) (m n) V) :=
    inferInstanceAs (IsFiniteMeasure ((gffLaw (U n) (m n)).map _))
  have : IsFiniteMeasure ((Gauge.turns unsignedPeriod).planeLaw V) :=
    inferInstanceAs (IsFiniteMeasure ((wpField unsignedPeriod).map _))
  have hreduce : Measurable (reduceField (U := V) unsignedPeriod) := fun _ h => h
  have hT := tendsto_tv_map hreduce
    (clause_two (g := .turns unsignedPeriod) unsignedPeriod_pos z r hr U m R hU hR hC)
  rw [unsignedLocalLaw_eq_reduced_pin hV] at hT
  apply hT.congr'
  filter_upwards [hR.eventually_ge_atTop r] with n hn
  have hVU : V ≤ U n := by
    intro w hw
    exact (hU n).2.2 ((Metric.ball_subset_ball hn) (hpoints ▸ hw))
  rw [dirichletUnsignedLaw_eq_reduced_pin hVU hV]

#print axioms dirichlet_unsigned_local_tendsto

end CriticalFK.P38
