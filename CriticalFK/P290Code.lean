import CriticalFK.P283Circle
import CriticalFK.P285State
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! P290, 17: countably many numbers which determine a state; compact sets of good states and what converges to them. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical BoundedContinuousFunction

namespace CriticalFK.P290
open CriticalFK.S41
open CriticalFK.S04 (DiskState StripField)
open CriticalFK.P283 (rho rho_cont rho_norm rho_id)

/-! ## Tests on the closed disk -/

abbrev Ball : Type := Metric.closedBall (0 : ℂ) 1

instance : CompactSpace Ball := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)

def toBall (w : ℂ) : Ball := ⟨rho w, by rw [mem_closedBall_zero_iff]; exact rho_norm w⟩
theorem toBall_cont : Continuous toBall := rho_cont.subtype_mk _

/-- Countably many tests. -/
def dt (j : ℕ) : ℂ →ᵇ ℝ := (BoundedContinuousFunction.mkOfCompact (TopologicalSpace.denseSeq C(Ball, ℝ) j)).compContinuous ⟨toBall, toBall_cont⟩

theorem dt_close (f : ℂ →ᵇ ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ j, ∀ w : ℂ, ‖w‖ ≤ 1 → |f w - dt j w| ≤ ε := by
  let F : C(Ball, ℝ) := ⟨fun x => f x, f.continuous.comp continuous_subtype_val⟩
  obtain ⟨_, ⟨j, rfl⟩, h⟩ := Metric.mem_closure_iff.1 (TopologicalSpace.denseRange_denseSeq C(Ball, ℝ) F) ε hε
  refine ⟨j, fun w hw => ?_⟩
  have h1 := (ContinuousMap.dist_apply_le_dist (f := F) (g := TopologicalSpace.denseSeq C(Ball, ℝ) j) (toBall w)).trans h.le
  have e : (toBall w : ℂ) = w := rho_id hw
  rw [Real.dist_eq] at h1
  calc |f w - dt j w| = |f (toBall w : ℂ) - TopologicalSpace.denseSeq C(Ball, ℝ) j (toBall w)| := by rw [e]; rfl
    _ ≤ ε := h1

theorem ae_ball {μ : FiniteMeasure ℂ} (h : (μ : Measure ℂ) {w | ‖w‖ ≤ 1}ᶜ = 0) : ∀ᵐ w ∂(μ : Measure ℂ), ‖w‖ ≤ 1 := mem_ae_iff.2 h

theorem int_close {μ : FiniteMeasure ℂ} (h : (μ : Measure ℂ) {w | ‖w‖ ≤ 1}ᶜ = 0) {f g : ℂ →ᵇ ℝ} {ε : ℝ} (hfg : ∀ w : ℂ, ‖w‖ ≤ 1 → |f w - g w| ≤ ε) :
    |∫ w, f w ∂(μ : Measure ℂ) - ∫ w, g w ∂(μ : Measure ℂ)| ≤ ε * (μ : Measure ℂ).real univ := by
  rw [← integral_sub (f.integrable _) (g.integrable _)]
  exact norm_integral_le_of_norm_le_const (C := ε) ((ae_ball h).mono fun w hw => by rw [Real.norm_eq_abs]; exact hfg w hw)

/-- The tests determine weak convergence on the closed disk. -/
theorem fm_of_tests {μ : ℕ → FiniteMeasure ℂ} {ν : FiniteMeasure ℂ} (h : ∀ n, (μ n : Measure ℂ) {w | ‖w‖ ≤ 1}ᶜ = 0)
    (h₀ : (ν : Measure ℂ) {w | ‖w‖ ≤ 1}ᶜ = 0) (H : ∀ j, Tendsto (fun n => ∫ w, dt j w ∂(μ n : Measure ℂ)) atTop (𝓝 (∫ w, dt j w ∂(ν : Measure ℂ)))) :
    Tendsto μ atTop (𝓝 ν) := by
  -- the masses are bounded
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in atTop, (μ n : Measure ℂ).real univ ≤ M := by
    obtain ⟨j, hj⟩ := dt_close (BoundedContinuousFunction.const ℂ 1) (half_pos one_pos)
    refine ⟨2 * (|∫ w, dt j w ∂(ν : Measure ℂ)| + 1), by positivity, ?_⟩
    filter_upwards [(H j).eventually (gt_mem_nhds (lt_add_one _))] with n hn
    have h1 := int_close (h n) hj
    simp only [BoundedContinuousFunction.const_apply, integral_const, smul_eq_mul, mul_one] at h1
    have h2 := (abs_le.1 h1).2
    have h3 := le_abs_self (∫ w, dt j w ∂(ν : Measure ℂ))
    linarith
  refine FiniteMeasure.tendsto_iff_forall_integral_tendsto.2 fun f => Metric.tendsto_atTop'.2 fun ε hε => ?_
  set M' := M + (ν : Measure ℂ).real univ + 1
  have hν : 0 ≤ (ν : Measure ℂ).real univ := measureReal_nonneg
  have hM' : 0 < M' := by positivity
  obtain ⟨j, hj⟩ := dt_close f (show 0 < ε / (3 * M') by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hM.and ((Metric.tendsto_nhds.1 (H j)) (ε / 3) (by positivity)))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨a, b⟩ := hN n hn.le
  have h1 := int_close (h n) hj
  have h2 := int_close h₀ hj
  have k : ∀ x : ℝ, 0 ≤ x → x ≤ M' → ε / (3 * M') * x ≤ ε / 3 := fun x _ hx => by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have h3 := h1.trans (k _ measureReal_nonneg (by linarith))
  have h4 := h2.trans (k _ hν (by linarith))
  rw [Real.dist_eq] at b ⊢
  have := abs_lt.1 b; have := abs_le.1 h3; have := abs_le.1 h4
  rw [abs_lt]; constructor <;> linarith

/-! ## The code -/

/-- Countably many numbers. -/
abbrev Code : Type := (LQGMetric.CoordJ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ)

def code (d : DiskState) : Code :=
  (LQGMetric.pairJ quantumStrip d.1, fun j => ∫ w, dt j w ∂(d.2.1 : Measure ℂ), fun j => ∫ w, dt j w ∂(d.2.2 : Measure ℂ))

theorem code_cont : Continuous code := by
  have h : ∀ j, Continuous fun μ : FiniteMeasure ℂ => ∫ w, dt j w ∂(μ : Measure ℂ) := fun j =>
    continuous_iff_continuousAt.2 fun μ => FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 tendsto_id (dt j)
  refine Continuous.prodMk (continuous_pi fun c => ?_) ((continuous_pi fun j => (h j).comp continuous_snd.fst).prodMk (continuous_pi fun j => (h j).comp continuous_snd.snd))
  exact ((continuous_apply (LQGMetric.comb quantumStrip c)).comp continuous_induced_dom).comp continuous_fst

theorem measurable_code : Measurable code := by
  have h : ∀ {f : DiskState → ℝ}, Continuous f → Measurable f := fun hf => P98.measurable_weak_state _ hf
  refine Measurable.prodMk (measurable_pi_iff.2 fun c => h ?_) (Measurable.prodMk (measurable_pi_iff.2 fun j => h ?_) (measurable_pi_iff.2 fun j => h ?_))
  · exact (continuous_apply c).comp (continuous_fst.comp code_cont)
  · exact (continuous_apply j).comp (continuous_snd.fst.comp code_cont)
  · exact (continuous_apply j).comp (continuous_snd.snd.comp code_cont)

/-! ## Compact sets -/

theorem exists_compact {X Y : Type} [MeasurableSpace X] [StandardBorelSpace X] [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure X) [IsFiniteMeasure μ] {T : X → Y} (hT : Measurable T) {N : Set X} (hN : MeasurableSet N) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ K : Set Y, IsCompact K ∧ K ⊆ T '' N ∧ μ (N \ T ⁻¹' K) ≤ ε := by
  let _ := upgradeStandardBorel X
  have mg : Measurable fun x : X => (x, T x) := measurable_id.prodMk hT
  let G : Set (X × Y) := {p | p.1 ∈ N ∧ T p.1 = p.2}
  have hG : MeasurableSet G := (measurable_fst hN).inter (measurableSet_eq_fun (hT.comp measurable_fst) measurable_snd)
  let ν := μ.map fun x : X => (x, T x)
  have hν : ν G = μ N := by
    rw [Measure.map_apply mg hG]; congr 1; ext x; exact ⟨fun h => h.1, fun h => ⟨h, rfl⟩⟩
  obtain ⟨C, hCG, hC, h1⟩ := hG.exists_isCompact_lt_add (μ := ν) (measure_ne_top _ _) hε
  refine ⟨Prod.snd '' C, hC.image continuous_snd, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨p.1, (hCG hp).1, (hCG hp).2⟩
  · have h2 : (fun x : X => (x, T x)) ⁻¹' C ⊆ N := fun x hx => (hCG hx).1
    have h3 : N \ T ⁻¹' (Prod.snd '' C) ⊆ N \ (fun x : X => (x, T x)) ⁻¹' C := fun x hx => ⟨hx.1, fun h => hx.2 ⟨_, h, rfl⟩⟩
    refine (measure_mono h3).trans ?_
    rw [measure_sdiff h2 (mg hC.measurableSet).nullMeasurableSet (measure_ne_top _ _), ← Measure.map_apply mg hC.measurableSet, ← hν]
    exact tsub_le_iff_left.2 h1.le

/-- A distance to a compact set, with its use. -/
theorem exists_gauge {Y : Type} [TopologicalSpace Y] [TopologicalSpace.MetrizableSpace Y] {K : Set Y} (hK : IsCompact K) :
    ∃ κ : Y → ℝ, Continuous κ ∧ (∀ y, 0 ≤ κ y) ∧ (∀ y ∈ K, κ y = 0) ∧
      ∀ y : ℕ → Y, Tendsto (fun n => κ (y n)) atTop (𝓝 0) → ∃ k ∈ K, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (y ∘ φ) atTop (𝓝 k) := by
  let _ := TopologicalSpace.metrizableSpaceMetric Y
  rcases K.eq_empty_or_nonempty with rfl | hn
  · refine ⟨fun _ => 1, continuous_const, fun _ => zero_le_one, fun _ h => absurd h (notMem_empty _), fun y h => ?_⟩
    exact absurd (tendsto_nhds_unique h tendsto_const_nhds) zero_ne_one
  refine ⟨fun y => Metric.infDist y K, Metric.continuous_infDist_pt K, fun _ => Metric.infDist_nonneg, fun y hy => Metric.infDist_zero_of_mem hy, fun y h => ?_⟩
  choose z hz hzy using fun n => hK.exists_infDist_eq_dist hn (y n)
  obtain ⟨k, hk, φ, hφ, h1⟩ := hK.tendsto_subseq hz
  refine ⟨k, hk, φ, hφ, ?_⟩
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => dist_triangle _ (z (φ n)) _) ?_)
  have h2 := h.comp hφ.tendsto_atTop
  simp only [hzy, Function.comp_def] at h2
  simpa using h2.add (tendsto_iff_dist_tendsto_zero.1 h1)

/-- Convergence of the code to the code of a state. -/
theorem conv_of_code {d : ℕ → DiskState} {d₀ : DiskState} (h : ∀ n, ((d n).2.1 : Measure ℂ) {w | ‖w‖ ≤ 1}ᶜ = 0 ∧ ((d n).2.2 : Measure ℂ) {w | ‖w‖ ≤ 1}ᶜ = 0)
    (h₀ : (d₀.2.1 : Measure ℂ) {w | ‖w‖ ≤ 1}ᶜ = 0 ∧ (d₀.2.2 : Measure ℂ) {w | ‖w‖ ≤ 1}ᶜ = 0) (H : Tendsto (fun n => code (d n)) atTop (𝓝 (code d₀))) :
    (∀ c, Tendsto (fun n => LQGMetric.pairJ quantumStrip (d n).1 c) atTop (𝓝 (LQGMetric.pairJ quantumStrip d₀.1 c))) ∧
      Tendsto (fun n => (d n).2) atTop (𝓝 d₀.2) := by
  have a := (continuous_fst.tendsto _).comp H
  have b := (continuous_snd.fst.tendsto _).comp H
  have c := (continuous_snd.snd.tendsto _).comp H
  exact ⟨fun j => (tendsto_pi_nhds.1 a) j, (fm_of_tests (fun n => (h n).1) h₀.1 fun j => (tendsto_pi_nhds.1 b) j).prodMk_nhds
    (fm_of_tests (fun n => (h n).2) h₀.2 fun j => (tendsto_pi_nhds.1 c) j)⟩

/-- A condition which holds eventually for each fixed level holds for a level which grows. -/
theorem exists_diag {p : ℕ → ℕ → Prop} (h : ∀ j, ∀ᶠ n in atTop, p j n) : ∃ J : ℕ → ℕ, Tendsto J atTop atTop ∧ ∀ᶠ n in atTop, p (J n) n := by
  refine ⟨fun n => Nat.findGreatest (fun j => ∀ i ≤ j, p i n) n, tendsto_atTop.2 fun j => ?_, ?_⟩
  · have h1 : ∀ᶠ n in atTop, ∀ i ≤ j, p i n := (eventually_all_finite (Set.finite_le_nat j)).2 fun i _ => h i
    filter_upwards [h1, eventually_ge_atTop j] with n a b using Nat.le_findGreatest b a
  · filter_upwards [h 0] with n hn
    exact (Nat.findGreatest_spec (P := fun j => ∀ i ≤ j, p i n) (Nat.zero_le n) fun i hi => by rwa [Nat.le_zero.1 hi]) _ le_rfl

end CriticalFK.P290
