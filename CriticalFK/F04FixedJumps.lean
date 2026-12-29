import CriticalFK.F04StrongMarkov
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # A Lévy process has no jump at a prescribed deterministic time.

Stationarity identifies the small backward increment law with a small forward
increment law. Right continuity at zero and uniqueness of limits in measure
then identify the left limit with the value.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace CriticalFK.F04.Jumps

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → ℝ}

theorem no_fixed_jump (hX : MoT.Lev.IsLevy X P) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, Function.leftLim (fun s => X s ω) t = X t ω := by
  rcases eq_or_ne t 0 with rfl | ht0
  · exact .of_forall fun ω => leftLim_eq_of_eq_bot _ (show 𝓝[<] (0 : ℝ≥0) = ⊥ by simp)
  let s : ℕ → ℝ≥0 := fun n => t - 1 / ((n : ℝ≥0) + 1)
  let d : ℕ → ℝ≥0 := fun n => t - s n
  have hs : Tendsto s atTop (𝓝 t) := by
    simpa only [tsub_zero] using (tendsto_const_nhds (x := t)).sub
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
  have hsl : Tendsto s atTop (𝓝[<] t) :=
    tendsto_nhdsWithin_iff.mpr ⟨hs, .of_forall fun n =>
      tsub_lt_self (pos_iff_ne_zero.mpr ht0) (by positivity)⟩
  have hd : Tendsto d atTop (𝓝[≥] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, .of_forall fun n => show 0 ≤ d n from zero_le⟩
    simpa only [tsub_self] using (tendsto_const_nhds (x := t)).sub hs
  have hforward : TendstoInMeasure P (fun n ω => X (d n) ω) atTop (fun _ => (0 : ℝ)) := by
    apply tendstoInMeasure_of_tendsto_ae (fun n => (hX.meas (d n)).aestronglyMeasurable)
    filter_upwards [hX.cadlag, hX.zero] with ω hc h0
    have h := (continuousWithinAt_Ioi_iff_Ici.mp (hc.isRightContinuous 0)).tendsto.comp hd
    simpa only [MoT.Lev.path, Function.comp_def, h0] using h
  have hbackward : TendstoInMeasure P (fun n ω => X t ω - X (s n) ω) atTop (fun _ => (0 : ℝ)) := by
    rw [tendstoInMeasure_iff_norm] at hforward ⊢
    intro ε hε
    have he : ∀ n, P {ω | ε ≤ ‖X t ω - X (s n) ω - 0‖} =
        P {ω | ε ≤ ‖X (d n) ω - 0‖} := by
      intro n
      exact (hX.stat (s n) t tsub_le_self).measure_mem_eq
        (measurableSet_le measurable_const (measurable_id.sub_const 0).norm)
    simpa only [he] using hforward ε hε
  have hleft : TendstoInMeasure P (fun n ω => X t ω - X (s n) ω) atTop
      (fun ω => X t ω - Function.leftLim (fun u => X u ω) t) := by
    apply tendstoInMeasure_of_tendsto_ae (fun n =>
      ((hX.meas t).sub (hX.meas (s n))).aestronglyMeasurable)
    filter_upwards [hX.cadlag] with ω hc
    exact tendsto_const_nhds.sub ((hc.tendsto_nhdsLT_leftLim t).comp hsl)
  have he := tendstoInMeasure_ae_unique hbackward hleft
  filter_upwards [he] with ω hω
  linarith

#print axioms no_fixed_jump

end CriticalFK.F04.Jumps
