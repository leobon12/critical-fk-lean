import CriticalFK.P928Plan
import CriticalFK.P474TameInverse
import CriticalFK.P474TotalCharts

/-! Joint versions of continuous charts cut to the closed disk, and the continuity
of every component chart of a tame trace, for all marks. No exterior equation is used. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped NNReal ENNReal Classical
namespace CriticalFK.P977
open S05 S07 P474 P928

/-- A chart cut to the closed unit disk. -/
def cl (f : ℂ → ℂ) (z : ℂ) : ℂ := if ‖z‖ ≤ 1 then f z else 0

/-- The radial retraction to the closed unit disk. -/
def retr (z : ℂ) : ℂ := (((max 1 ‖z‖)⁻¹ : ℝ) : ℂ) * z

theorem retr_cont : Continuous retr := by
  have h : Continuous fun z : ℂ => (max 1 ‖z‖)⁻¹ :=
    (continuous_const.max continuous_norm).inv₀ fun z =>
      (lt_of_lt_of_le one_pos (le_max_left 1 ‖z‖)).ne'
  exact (Complex.continuous_ofReal.comp h).mul continuous_id

theorem retr_mem (z : ℂ) : retr z ∈ Metric.closedBall (0 : ℂ) 1 := by
  have h : 0 < max 1 ‖z‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
  rw [mem_closedBall_zero_iff, retr, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (inv_pos.2 h), inv_mul_le_iff₀ h, mul_one]
  exact le_max_right _ _

theorem retr_eq {z : ℂ} (hz : ‖z‖ ≤ 1) : retr z = z := by
  simp [retr, max_eq_left hz]

variable {X : Type} [MeasurableSpace X] {μ : Measure X}

/-- Coordinatewise readable charts which are continuous on the closed disk
have one jointly Borel version, equal as a whole function almost everywhere. -/
theorem joint_of_closed {E : X → ℂ → ℂ} (hE : AEMeasurable E μ)
    (hc : ∀ x, ContinuousOn (E x) (Metric.closedBall 0 1)) :
    JointVersion μ (fun x => cl (E x)) := by
  let N : Set X := toMeasurable μ {x | E x ≠ hE.mk E x}
  have hN : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : μ N = 0 := by
    rw [measure_toMeasurable]
    exact hE.ae_eq_mk
  have hin : ∀ x ∉ N, E x = hE.mk E x := fun x hx => by
    by_contra h
    exact hx (subset_toMeasurable _ _ h)
  let u : ℂ → X → ℂ := fun z x => if x ∈ N then 0 else hE.mk E x (retr z)
  have hu : Measurable (Function.uncurry u) := by
    apply measurable_uncurry_of_continuous_of_measurable
    · intro x
      by_cases hx : x ∈ N
      · simpa only [u, hx, ite_true] using continuous_const
      · simp only [u, hx, ite_false, ← hin x hx]
        exact (hc x).comp_continuous retr_cont retr_mem
    · intro z
      exact Measurable.ite hN measurable_const
        ((measurable_pi_apply (retr z)).comp hE.measurable_mk)
  refine ⟨fun x z => if ‖z‖ ≤ 1 then u z x else 0, ?_, ?_⟩
  · exact Measurable.ite (measurableSet_le measurable_snd.norm measurable_const)
      (hu.comp measurable_swap) measurable_const
  · have hae : ∀ᵐ x ∂μ, x ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
    filter_upwards [hae] with x hx
    funext z
    by_cases hz : ‖z‖ ≤ 1
    · simp only [cl, hz, ite_true, u, hx, ite_false, retr_eq hz, hin x hx]
    · simp only [cl, hz, ite_false]

/-- A selection along a null-measurable event. -/
theorem joint_ite {F G : X → ℂ → ℂ} {p : X → Prop}
    (hp : NullMeasurableSet {x | p x} μ) (hF : JointVersion μ F) (hG : JointVersion μ G) :
    JointVersion μ (fun x => if p x then F x else G x) := by
  obtain ⟨t, ht, he⟩ := hp
  refine (JointVersion.ite (p := fun x => x ∈ t) ht hF hG).congr ?_
  filter_upwards [he] with x hx
  have hx' : p x ↔ x ∈ t := iff_of_eq hx
  simp only [hx']

/-- No simple connectivity and no condition on the marks is needed. -/
theorem component_cont {d : MarkedD} {g : Geometry} (hg : P103.Tame g) {s : ℝ≥0}
    {U : Set ℂ} (hU : IsComp (complementAt d g s) U) :
    ContinuousOn (componentChart U) (Metric.closedBall 0 1) := by
  unfold componentChart
  split_ifs with h
  · refine (P103.chart_closure (P103.pathTo d hg s) ?_ h.choose_spec.1).1
    rw [P103.range_pathTo]
    exact hU
  · exact continuousOn_const

theorem target_cont (d : MarkedD) {g : Geometry} (hg : P103.Tame g) (s : ℝ≥0) :
    ContinuousOn (componentChart (targetComponent d g s)) (Metric.closedBall 0 1) := by
  by_cases h : ∃! U, IsTargetComponent d g s U
  · have he : targetComponent d g s = h.exists.choose := dite_eq_left h
    rw [he]
    exact component_cont hg h.exists.choose_spec.1
  · have he : targetComponent d g s = ∅ := dite_eq_right h
    have hz : componentChart ∅ = fun _ => 0 := by
      apply dite_eq_right
      rintro ⟨f, hf, -⟩
      exact hf.2.mapsTo (Metric.mem_ball_self one_pos)
    rw [he, hz]
    exact continuousOn_const

end CriticalFK.P977
