import CriticalFK.P203PeriodLimit
import CriticalFK.P38FieldCoupling

/-! Couplings retaining the signed field, modulo 4 lambda. The complete
fields remain in the sample, so measurable decorations can be read from
them without changing their joint laws. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical ENNReal

namespace CriticalFK.P203
open S10

theorem measurable_local_field (V : Window) : Measurable (localField V) :=
  (Lib.N21_2Fin.measurable_reduce _).comp
    ((Lib.N25_2.measurable_restrictField le_top).comp
      (Lib.N21_2.measurable_rep commonPeriod_pos))

theorem exists_signed_field_coupling {U V : Window} (hVU : V ≤ U)
    (hV : (points V).Nonempty) (m : ℂ → ℝ)
    [IsProbabilityMeasure (gffLaw U m)] :
    ∃ Q : ProbabilityMeasure (Fld U × AuxiliaryField),
      (Q : Measure (Fld U × AuxiliaryField)).map Prod.fst = gffLaw U m ∧
      (Q : Measure (Fld U × AuxiliaryField)).map Prod.snd = auxiliaryLaw ∧
      (Q : Measure (Fld U × AuxiliaryField))
        {x | reduceField commonPeriod (restrictField V x.1) ≠ localField V x.2} ≤
        ENNReal.ofReal (tv
          ((gffLaw U m).map (fun k => reduceField commonPeriod (restrictField V k)))
          (auxiliaryLaw.map (localField V))) := by
  letI := LQGMetric.standardBorelSpace_distOn U
  letI := P38.standardBorel_modField hV commonPeriod_pos
  letI := P38.standardBorel_modField (V := ⊤) ⟨0, trivial⟩ commonPeriod_pos
  letI := auxiliaryLaw_probability
  exact P38.exists_coupling_local_eq _ _
    ((Lib.N21_2Fin.measurable_reduce _).comp (Lib.N25_2.measurable_restrictField hVU))
    (measurable_local_field V)

/-- No bound on the constant data is needed, including for the actual
integer heights selected by an outer stopping loop. -/
theorem eventually_signed_field_coupling (z : ℂ) (r : ℝ) (hr : 0 < r)
    (U : ℕ → Window) (c R : ℕ → ℝ)
    (hU : ∀ n, Greenian (U n) ∧ Metric.ball z (R n) ⊆ points (U n))
    (hR : Tendsto R atTop atTop) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ Q : ProbabilityMeasure (Fld (U n) × AuxiliaryField),
      (Q : Measure (Fld (U n) × AuxiliaryField)).map Prod.fst =
        gffLaw (U n) (fun _ => c n) ∧
      (Q : Measure (Fld (U n) × AuxiliaryField)).map Prod.snd = auxiliaryLaw ∧
      (Q : Measure (Fld (U n) × AuxiliaryField)) {x |
        reduceField commonPeriod (restrictField (win (Metric.ball z r)) x.1) ≠
          localField (win (Metric.ball z r)) x.2} ≤ ENNReal.ofReal ε := by
  have ht := constant_dirichlet_localField_tendsto z r hr U c R hU hR
  filter_upwards [hR.eventually_ge_atTop r, ht.eventually_lt_const hε] with n hn hne
  let V := win (Metric.ball z r)
  have hp : points V = Metric.ball z r := Lib.N25_2.points_ballWin z r
  have hV : (points V).Nonempty := ⟨z, hp.symm ▸ Metric.mem_ball_self hr⟩
  have hVU : V ≤ U n := fun _ hw =>
    (hU n).2 ((Metric.ball_subset_ball hn) (hp ▸ hw))
  letI : IsProbabilityMeasure (gffLaw (U n) (fun _ => c n)) :=
    Lib.N25_2.isProbabilityMeasure_gffLaw (hU n).1.2 (locallyIntegrableOn_const _)
  obtain ⟨Q, h₁, h₂, h₃⟩ := exists_signed_field_coupling hVU hV (fun _ => c n)
  exact ⟨Q, h₁, h₂, h₃.trans (ENNReal.ofReal_le_ofReal hne.le)⟩

end CriticalFK.P203
