import CriticalFK.P328Clock
import CriticalFK.P328Meas
import CriticalFK.P328Tight

/-! P328: the four clock statements of `S15StatementsClocks.lean`, all without hypotheses. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P328
open CriticalFK.S15

theorem measurable_un (t : ℝ) : Measurable fun γ : Curve ℂ => unnormalizedClock γ t := by
  refine measurable_const.add (f := fun _ => t)
    (g := fun γ : Curve ℂ => ∑' k, wt k * scaleClock γ (lev k) t) ?_
  exact measurable_of_tendsto_metrizable
    (f := fun (n : ℕ) (γ : Curve ℂ) => ∑ k ∈ Finset.range n, wt k * scaleClock γ (lev k) t)
    (fun n => Finset.measurable_fun_sum _ fun k _ =>
      (measurable_scaleClock (lev_pos k) t).const_mul _)
    (tendsto_pi_nhds.2 fun γ => (un_summable γ t).hasSum.tendsto_sum_nat)

theorem measurable_ex (t : ℝ) : Measurable fun γ : Curve ℂ => exitClock γ t := by
  simp only [ex_eq]
  exact (measurable_un t).div (measurable_un 1)

theorem inverse_le_iff (γ : Curve ℂ) (u : Time) (t : ℝ) :
    inverseClock γ u ≤ t ↔ (u : ℝ) ≤ exitClock γ t := by
  obtain ⟨f, -, h1, h2, -⟩ := retime_spec γ
  rw [← h1 u, ← (ex_strictMono γ).le_iff_le, h2 u]

theorem measurable_inverse (u : Time) : Measurable fun γ : Curve ℂ => inverseClock γ u := by
  refine measurable_of_Iic fun t => ?_
  have : (fun γ : Curve ℂ => inverseClock γ u) ⁻¹' Iic t = {γ | (u : ℝ) ≤ exitClock γ t} := by
    ext γ
    exact inverse_le_iff γ u t
  rw [this]
  exact measurableSet_le measurable_const (measurable_ex t)

theorem measurable_retimed : Measurable (retimedPath : Curve ℂ → Curve ℂ) := by
  rw [ContinuousMap.measurable_iff_eval]
  intro u
  have : (fun γ : Curve ℂ => retimedPath γ u) = fun γ => pathAt γ (inverseClock γ u) := by
    funext γ
    obtain ⟨f, -, h1, -, h3⟩ := retime_spec γ
    rw [h3, ← h1 u, pathAt, timeClamp_of_mem (f u).2]
    rfl
  change Measurable fun γ : Curve ℂ => retimedPath γ u
  rw [this]
  exact measurable_pathAt measurable_id (measurable_inverse u)

/-- `S15.U8_5_clock_regular`, no hypotheses. -/
theorem U8_5_clock_regular_of : S15.U8_5_clock_regular := by
  refine ⟨fun s hs => ⟨measurable_greedy hs, measurable_terminal hs⟩, measurable_retimed,
    fun γ => ⟨(un_one γ).1, (un_one γ).2, ex_zero γ, ex_one γ, (ex_cont γ).continuousOn,
      (ex_strictMono γ).strictMonoOn _, ?_⟩⟩
  obtain ⟨f, h0, h1, -, h3⟩ := retime_spec γ
  exact ⟨f, h0, h1, h3⟩

/-- `S15.U8_5_clock_tight`, no hypotheses. -/
theorem U8_5_clock_tight_of : S15.U8_5_clock_tight :=
  tight_of_regular_modulus U8_5_clock_regular_of U8_5_clock_modulus_of

end CriticalFK.P328

example : CriticalFK.S15.U8_5_clock_exits := CriticalFK.P328.U8_5_clock_exits_of
example : CriticalFK.S15.U8_5_clock_regular := CriticalFK.P328.U8_5_clock_regular_of
example : CriticalFK.S15.U8_5_clock_modulus := CriticalFK.P328.U8_5_clock_modulus_of
example : CriticalFK.S15.U8_5_clock_tight := CriticalFK.P328.U8_5_clock_tight_of
#print axioms CriticalFK.P328.U8_5_clock_exits_of
#print axioms CriticalFK.P328.U8_5_clock_regular_of
#print axioms CriticalFK.P328.U8_5_clock_modulus_of
#print axioms CriticalFK.P328.U8_5_clock_tight_of
