import CriticalFK.P203FieldLimit

/-! Constant boundary data may be reduced modulo the common period before
applying the expanding-domain theorem. Thus no bound on the actual integer
height of a surrounding wall is required. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal

namespace CriticalFK.P203
open S10 Lib.N25_2

theorem gffLaw_eq_map_zero {U : Window} (hU : LQGMetric.ZBAdmissible U)
    {m : ℂ → ℝ} (hm : LocallyIntegrableOn m (points U)) :
    gffLaw U m = (gffLaw U (fun _ => 0)).map (fun h => h + regular U m) := by
  have he := map_eq_gffLaw_zero hU (isZeroBoundaryGFF_gffLaw hU hm)
  have he' := congrArg (Measure.map (fun h => h + regular U m)) he
  rw [Measure.map_map (measurable_add_fld _) (measurable_sub_fld _)] at he'
  simpa only [Function.comp_def, sub_add_cancel, Measure.map_id'] using he'

theorem reduced_dirichlet_constant_periodic {U V : Window}
    (hU : LQGMetric.ZBAdmissible U) (hVU : V ≤ U) (c : ℝ) (k : ℤ) :
    (gffLaw U (fun _ => c + k * commonPeriod)).map
        (fun h => reduceField commonPeriod (restrictField V h)) =
      (gffLaw U (fun _ => c)).map
        (fun h => reduceField commonPeriod (restrictField V h)) := by
  have hred : Measurable (reduceField (U := V) commonPeriod) := fun _ h => h
  have hm := hred.comp (measurable_restrictField hVU)
  change Measurable (fun h : Fld U => reduceField commonPeriod (restrictField V h)) at hm
  rw [gffLaw_eq_map_zero hU (m := fun _ => c + k * commonPeriod) (locallyIntegrableOn_const _),
    gffLaw_eq_map_zero hU (m := fun _ => c) (locallyIntegrableOn_const _),
    Measure.map_map hm (measurable_add_fld _),
    Measure.map_map hm (measurable_add_fld _)]
  apply Measure.map_congr
  filter_upwards [] with h
  change reduceField commonPeriod (restrictField V (shift h (c + k * commonPeriod))) =
    reduceField commonPeriod (restrictField V (shift h c))
  rw [Lib.N21_2.restrict_shift hVU, Lib.N21_2.restrict_shift hVU,
    ← Lib.N21_2.shift_shift_window]
  exact (Quot.sound (show fieldCongr commonPeriod
    (shift (restrictField V h) c)
    (shift (shift (restrictField V h) c) (k * commonPeriod)) from ⟨k, rfl⟩)).symm

/-- Arbitrary constant boundary levels have the same local limiting field
class. The levels may depend on the domain index and need not be bounded. -/
theorem constant_dirichlet_localField_tendsto (z : ℂ) (r : ℝ) (hr : 0 < r)
    (U : ℕ → Window) (c R : ℕ → ℝ)
    (hU : ∀ n, Greenian (U n) ∧ Metric.ball z (R n) ⊆ points (U n))
    (hR : Tendsto R atTop atTop) :
    Tendsto (fun n => tv
      ((gffLaw (U n) (fun _ => c n)).map (fun h =>
        reduceField commonPeriod (restrictField (win (Metric.ball z r)) h)))
      (auxiliaryLaw.map (localField (win (Metric.ball z r))))) atTop (𝓝 0) := by
  let d : ℕ → ℝ := fun n => c n - (⌊c n / commonPeriod⌋ : ℝ) * commonPeriod
  have hd (n : ℕ) : 0 ≤ d n ∧ d n < commonPeriod := by
    have h1 := Int.floor_le (c n / commonPeriod)
    have h2 := Int.lt_floor_add_one (c n / commonPeriod)
    have h1' := (le_div_iff₀ commonPeriod_pos).mp h1
    have h2' := (div_lt_iff₀ commonPeriod_pos).mp h2
    dsimp [d]
    constructor <;> linarith
  have hT := dirichlet_localField_tendsto z r hr U (fun n _ => d n) R
    (fun n => ⟨(hU n).1, fun _ _ => InnerProductSpace.harmonicAt_const _, (hU n).2⟩) hR
    ⟨commonPeriod, fun n _ _ => (abs_of_nonneg (hd n).1).symm ▸ (hd n).2.le⟩
  apply hT.congr'
  filter_upwards [hR.eventually_ge_atTop r] with n hn
  have hVU : win (Metric.ball z r) ≤ U n := by
    intro w hw
    apply (hU n).2
    exact (Metric.ball_subset_ball hn) ((points_ballWin z r) ▸ hw)
  have he := reduced_dirichlet_constant_periodic (hU n).1.2 hVU
    (d n) ⌊c n / commonPeriod⌋
  have hd' : d n + (⌊c n / commonPeriod⌋ : ℝ) * commonPeriod = c n := sub_add_cancel _ _
  rw [hd'] at he
  rw [he]

end CriticalFK.P203
