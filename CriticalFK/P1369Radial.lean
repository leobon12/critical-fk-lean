import CriticalFK.P1319Plan
import IGBlueprint.Lib.N37_3Carry

/-! P1369: functions of the log-depth in a disk chart. If a smooth profile lives on a compact
interval of positive depths, then the function and its source are smooth tests, and the normalized
Laplacian of `F ∘ depth` is the source with profile `-F''`. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint Metric
open scoped Classical ContDiff Laplacian
namespace CriticalFK.P1369
open S10 P801 P205 P1180 P1246 P1319

/-- The log-depth of a coordinate `c`. -/
def dep (c : ℂ → ℂ) (z : ℂ) : ℝ := -Real.log ‖c z‖

/-- `F ∘ depth`, zero outside `O`. -/
def rad (O : Set ℂ) (c : ℂ → ℂ) (F : ℝ → ℝ) (z : ℂ) : ℝ := if z ∈ O then F (dep c z) else 0

/-- The source with profile `b`, zero outside `O`. -/
def src (O : Set ℂ) (c : ℂ → ℂ) (b : ℝ → ℝ) (z : ℂ) : ℝ :=
  if z ∈ O then b (dep c z) * ‖deriv c z‖ ^ 2 / (2 * Real.pi * ‖c z‖ ^ 2) else 0

variable {O K : Set ℂ} {c : ℂ → ℂ} {b F : ℝ → ℝ}

theorem dep_smooth (hO : IsOpen O) (hc : DifferentiableOn ℂ c O) {z : ℂ} (hz : z ∈ O)
    (h0 : c z ≠ 0) : ContDiffAt ℝ (⊤ : ℕ∞) (dep c) z := by
  have h1 : ContDiffAt ℝ (⊤ : ℕ∞) c z :=
    ((hc.analyticAt (hO.mem_nhds hz)).contDiffAt (n := (⊤ : ℕ∞))).restrict_scalars ℝ
  exact ((h1.norm ℝ h0).log (norm_ne_zero_iff.2 h0)).neg

theorem rad_smooth (hO : IsOpen O) (hc : DifferentiableOn ℂ c O) (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    {z : ℂ} (hz : z ∈ O) (h0 : c z ≠ 0) : ContDiffAt ℝ (⊤ : ℕ∞) (rad O c F) z := by
  refine (hF.contDiffAt.comp z (dep_smooth hO hc hz h0)).congr_of_eventuallyEq ?_
  filter_upwards [hO.mem_nhds hz] with y hy
  simp [rad, hy]

theorem src_smooth (hO : IsOpen O) (hc : DifferentiableOn ℂ c O) (hb : ContDiff ℝ (⊤ : ℕ∞) b)
    {z : ℂ} (hz : z ∈ O) (h0 : c z ≠ 0) : ContDiffAt ℝ (⊤ : ℕ∞) (src O c b) z := by
  have h1 : ContDiffAt ℝ (⊤ : ℕ∞) c z :=
    ((hc.analyticAt (hO.mem_nhds hz)).contDiffAt (n := (⊤ : ℕ∞))).restrict_scalars ℝ
  have h2 : ContDiffAt ℝ (⊤ : ℕ∞) (deriv c) z :=
    ((hc.analyticAt (hO.mem_nhds hz)).deriv.contDiffAt (n := (⊤ : ℕ∞))).restrict_scalars ℝ
  have h3 := (hb.contDiffAt.comp z (dep_smooth hO hc hz h0)).mul (h2.norm_sq ℝ)
  have h4 : ContDiffAt ℝ (⊤ : ℕ∞) (fun z => 2 * Real.pi * ‖c z‖ ^ 2) z :=
    contDiffAt_const.mul (h1.norm_sq ℝ)
  have h5 : 2 * Real.pi * ‖c z‖ ^ 2 ≠ 0 :=
    mul_ne_zero (by positivity) (pow_ne_zero _ (norm_ne_zero_iff.2 h0))
  refine (h3.div h4 h5).congr_of_eventuallyEq ?_
  filter_upwards [hO.mem_nhds hz] with y hy
  simp [src, hy]

theorem smooth_of_compact {g : ℂ → ℝ} (hK : IsCompact K) (h0 : ∀ z ∉ K, g z = 0)
    (h1 : ∀ z ∈ K, ContDiffAt ℝ (⊤ : ℕ∞) g z) :
    ContDiff ℝ (⊤ : ℕ∞) g ∧ HasCompactSupport g ∧ tsupport g ⊆ K := by
  have hs : tsupport g ⊆ K :=
    closure_minimal (fun z hz => by_contra fun h => hz (h0 z h)) hK.isClosed
  refine ⟨contDiff_iff_contDiffAt.2 fun z => ?_, hK.of_isClosed_subset (isClosed_tsupport g) hs, hs⟩
  by_cases hz : z ∈ K
  · exact h1 z hz
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hz] with y hy using h0 y hy

theorem lap_re (hF : ContDiff ℝ (⊤ : ℕ∞) F) (a : ℝ) (z : ℂ) :
    Δ (fun w : ℂ => F (w.re - a)) z = deriv (deriv F) (z.re - a) := by
  have hd : ∀ (g : ℝ → ℝ), Differentiable ℝ g → ∀ w : ℂ,
      HasFDerivAt (fun w : ℂ => g (w.re - a)) (deriv g (w.re - a) • Complex.reCLM) w := by
    intro g hg w
    exact (hg _).hasDerivAt.comp_hasFDerivAt w (Complex.reCLM.hasFDerivAt.sub_const a)
  have h1 : fderiv ℝ (fun w : ℂ => F (w.re - a)) =
      fun w => deriv F (w.re - a) • Complex.reCLM :=
    funext fun w => (hd F (hF.differentiable (by simp)) w).fderiv
  have h2 : Differentiable ℝ (deriv F) :=
    (contDiff_infty_iff_deriv.1 hF).2.differentiable (by simp)
  rw [Lib.N37_3Cy.laplacian_eq_ffC, h1, ((hd _ h2 z).smul_const Complex.reCLM).fderiv]
  simp

/-- The Laplacian of `F ∘ depth`. -/
theorem lap_rad (hO : IsOpen O) (hc : DifferentiableOn ℂ c O) (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    {z : ℂ} (hz : z ∈ O) (h0 : c z ≠ 0) :
    Δ (rad O c F) z = (‖deriv c z‖ ^ 2 / ‖c z‖ ^ 2) * deriv (deriv F) (dep c z) := by
  have hca : ContinuousAt c z := (hc.differentiableAt (hO.mem_nhds hz)).continuousAt
  have hq : ContinuousAt (fun y => c y / c z) z := hca.div_const _
  have hU : ∀ᶠ y in 𝓝 z, y ∈ O ∧ c y / c z ∈ Complex.slitPlane :=
    (hO.eventually_mem hz).and (hq.eventually (Complex.isOpen_slitPlane.mem_nhds (by
      show c z / c z ∈ _
      rw [div_self h0]; exact Complex.one_mem_slitPlane)))
  obtain ⟨U, hUs, hUo, hzU⟩ := _root_.eventually_nhds_iff.1 hU
  let m : ℂ → ℂ := fun y => -Complex.log (c y / c z)
  have hder : ∀ y ∈ U, HasDerivAt m (-(deriv c y / c z / (c y / c z))) y := fun y hy =>
    ((((hc.differentiableAt (hO.mem_nhds (hUs y hy).1)).hasDerivAt).div_const (c z)).clog
      (hUs y hy).2).neg
  have hm : DifferentiableOn ℂ m U := fun y hy => (hder y hy).differentiableAt.differentiableWithinAt
  have hre : ∀ y ∈ U, dep c y = (m y).re - Real.log ‖c z‖ := by
    intro y hy
    have h1 : c y ≠ 0 := fun h => by
      have := (hUs y hy).2
      rw [h, zero_div] at this
      exact Complex.zero_notMem_slitPlane this
    simp only [m, dep, Complex.neg_re, Complex.log_re, norm_div]
    rw [Real.log_div (norm_ne_zero_iff.2 h1) (norm_ne_zero_iff.2 h0)]
    ring
  have hev : rad O c F =ᶠ[𝓝 z] fun y => (fun w : ℂ => F (w.re - Real.log ‖c z‖)) (m y) := by
    filter_upwards [hUo.mem_nhds hzU] with y hy
    simp only [rad, (hUs y hy).1, ite_true, hre y hy]
  have hH : ContDiff ℝ 2 (fun w : ℂ => F (w.re - Real.log ‖c z‖)) :=
    (hF.of_le (by norm_cast)).comp (Complex.reCLM.contDiff.sub contDiff_const)
  rw [(InnerProductSpace.laplacian_congr_nhds hev).eq_of_nhds,
    Lib.N37_3Cy.laplacian_comp_holo_at hUo hH hm hzU, lap_re hF, ← hre z hzU, (hder z hzU).deriv,
    div_self h0, div_one, norm_neg, norm_div, div_pow]

end CriticalFK.P1369
