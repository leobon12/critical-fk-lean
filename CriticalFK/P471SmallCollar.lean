import CriticalFK.P471SplitShift
import CriticalFK.P471CriticalParent

/-! Small intervals of quantum labels stay in an untouched target collar. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P471
open S04 S05 P114

theorem small_label_interval {ν : Measure ℂ} {L : ℝ} {a : ℂ} {O : Set ℂ}
    (hL : 0 < L) (H : CircleLength ν L) (ha : a ∈ boundaryCircle)
    (hO : IsOpen O) (haO : a ∈ O) :
    ∃ δ > 0, ∀ q ∈ Icc (0 : ℝ) δ, lab ν a L true q ∈ O := by
  have hc : Continuous (fun q : ℝ => lab ν a L true q) :=
    (P91.label_cont hL H ha).comp (continuous_id.div_const L)
  have hn : {q : ℝ | lab ν a L true q ∈ O} ∈ 𝓝 0 :=
    hc.continuousAt.preimage_mem_nhds (hO.mem_nhds (by simpa [lab_zero] using haO))
  obtain ⟨ε, hε, he⟩ := Metric.mem_nhds_iff.1 hn
  refine ⟨ε / 2, half_pos hε, fun q hq => he ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hq.1]
  exact hq.2.trans_lt (half_lt_self hε)

theorem eventually_label_interval {ν : Measure ℂ} {L : ℝ} {a : ℂ} {O : Set ℂ}
    (hL : 0 < L) (H : CircleLength ν L) (ha : a ∈ boundaryCircle)
    (hO : IsOpen O) (haO : a ∈ O) {q : ℕ → ℝ}
    (hq : Tendsto q atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∀ r ∈ Icc 0 (q n), lab ν a L true r ∈ O := by
  obtain ⟨δ, hδ, hsub⟩ := small_label_interval hL H ha hO haO
  filter_upwards [hq.eventually (eventually_lt_nhds hδ)] with n hn r hr
  exact hsub r ⟨hr.1, hr.2.trans hn.le⟩

theorem label_difference {ν : Measure ℂ} {L u v : ℝ} {x : ℂ}
    (hL : 0 < L) (H : CircleLength ν L) (hx : x ∈ boundaryCircle) :
    boundaryLabel ν x v = boundaryLabel ν (boundaryLabel ν x u) (L * (v - u) / L) := by
  rw [mul_div_cancel_left₀ _ hL.ne', P114.label_add hL H hx]
  congr 1
  ring

#print axioms eventually_label_interval
end CriticalFK.P471
