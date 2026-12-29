import CriticalFK.P98Maps
import CriticalFK.P88Fields
import CriticalFK.P99Raw

/-! P283: dilations of the half-plane on the closed disk, and weak convergence of the images under a convergent family of dilations. -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
set_option autoImplicit false
namespace CriticalFK.P283
open CriticalFK.S04 (compactify stripBoundary finiteVersion cayley)

/-- Projection on the closed disk. -/
def rho (w : ℂ) : ℂ := ((max 1 ‖w‖ : ℝ) : ℂ)⁻¹ * w

theorem rho_cont : Continuous rho := by
  unfold rho
  refine (Continuous.inv₀ (by fun_prop) fun w => ?_).mul continuous_id
  exact Complex.ofReal_ne_zero.2 (one_pos.trans_le (le_max_left _ _)).ne'

theorem rho_norm (w : ℂ) : ‖rho w‖ ≤ 1 := by
  have h : 0 < max 1 ‖w‖ := one_pos.trans_le (le_max_left _ _)
  rw [rho, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg h.le, inv_mul_le_iff₀ h, mul_one]
  exact le_max_right _ _

theorem rho_id {w : ℂ} (h : ‖w‖ ≤ 1) : rho w = w := by simp [rho, max_eq_left h]

/-- The dilation `ζ ↦ tζ` of the half-plane, read on the disk. -/
def mob (t : ℝ) (w : ℂ) : ℂ := (t * (1 + w) - (1 - w)) / (t * (1 + w) + (1 - w))

theorem mob_den {t : ℝ} (ht : 0 < t) {w : ℂ} (hw : ‖w‖ ≤ 1) : (t : ℂ) * (1 + w) + (1 - w) ≠ 0 := by
  intro h
  have h1 : ((t + 1 : ℝ) : ℂ) = ((1 - t : ℝ) : ℂ) * w := by push_cast; linear_combination h
  have h2 := congrArg norm h1
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at h2
  have h3 : ‖1 - t‖ < t + 1 := by rw [Real.norm_eq_abs, abs_lt]; constructor <;> linarith
  nlinarith [norm_nonneg w, norm_nonneg (1 - t)]

theorem mob_cayley {t : ℝ} (ht : 0 < t) {z : ℂ} (hz : 0 ≤ z.im) : mob t (cayley z) = cayley (t * z) := by
  have h1 := P98.cayley_den hz
  have h2 : (t : ℂ) * z + Complex.I ≠ 0 := P98.cayley_den (by simpa using mul_nonneg ht.le hz)
  have h3 : ‖cayley z‖ ≤ 1 := by
    rw [cayley, norm_div, div_le_one (norm_pos_iff.2 h1)]
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im]
    nlinarith
  have h4 := mob_den ht h3
  rw [mob, div_eq_iff h4]
  unfold cayley
  field_simp
  ring

theorem cayley_norm {z : ℂ} (hz : 0 ≤ z.im) : ‖cayley z‖ ≤ 1 := by
  rw [cayley, norm_div, div_le_one (norm_pos_iff.2 (P98.cayley_den hz))]
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im]
  nlinarith

/-- The dilation as a map of the plane which is continuous. -/
def turn (t : ℝ) (w : ℂ) : ℂ := mob t (rho w)

theorem turn_joint : ContinuousOn (fun p : ℝ × ℂ => turn p.1 p.2) (Ioi 0 ×ˢ univ) := by
  have h1 : Continuous fun p : ℝ × ℂ => (p.1 : ℂ) := Complex.continuous_ofReal.comp continuous_fst
  have h2 : Continuous fun p : ℝ × ℂ => rho p.2 := rho_cont.comp continuous_snd
  unfold turn mob
  exact ((h1.mul (continuous_const.add h2)).sub (continuous_const.sub h2)).continuousOn.div
    ((h1.mul (continuous_const.add h2)).add (continuous_const.sub h2)).continuousOn fun p hp => mob_den hp.1 (rho_norm _)

theorem turn_cont {t : ℝ} (ht : 0 < t) : Continuous (turn t) := by
  have h2 : Continuous rho := rho_cont
  unfold turn mob
  exact ((continuous_const.mul (continuous_const.add h2)).sub (continuous_const.sub h2)).div
    ((continuous_const.mul (continuous_const.add h2)).add (continuous_const.sub h2)) fun w => mob_den ht (rho_norm _)

theorem turn_cayley {t : ℝ} (ht : 0 < t) {z : ℂ} (hz : 0 ≤ z.im) : turn t (cayley z) = cayley (t * z) := by
  rw [turn, rho_id (cayley_norm hz), mob_cayley ht hz]

theorem coe_fv {μ : Measure ℂ} (h : μ univ < ⊤) : (finiteVersion μ : Measure ℂ) = μ := by
  have : IsFiniteMeasure μ := ⟨h⟩
  exact P99.finiteVersion_coe μ

/-- **Images under convergent dilations.** -/
theorem tendsto_turn {m : ℕ → Measure ℂ} {μ : Measure ℂ} (hm : ∀ n, m n univ < ⊤) (hμ : μ univ < ⊤)
    (h0 : ∀ n, m n {w | ‖w‖ ≤ 1}ᶜ = 0) (H : Tendsto (fun n => finiteVersion (m n)) atTop (𝓝 (finiteVersion μ)))
    {t : ℕ → ℝ} {t₀ : ℝ} (ht : ∀ n, 0 < t n) (ht₀ : 0 < t₀) (Ht : Tendsto t atTop (𝓝 t₀)) :
    Tendsto (fun n => finiteVersion ((m n).map (turn (t n)))) atTop (𝓝 (finiteVersion (μ.map (turn t₀)))) := by
  have mu : ∀ {ν : Measure ℂ}, ν univ < ⊤ → ∀ {s : ℝ}, 0 < s → ν.map (turn s) univ < ⊤ := fun h _ hs => by
    rw [Measure.map_apply (turn_cont hs).measurable MeasurableSet.univ]; exact h
  refine FiniteMeasure.tendsto_iff_forall_integral_tendsto.2 fun f => ?_
  simp only [coe_fv (mu hμ ht₀), fun n => coe_fv (mu (hm n) (ht n))]
  have e : ∀ (ν : Measure ℂ) {s : ℝ}, 0 < s → ∫ x, f x ∂ν.map (turn s) = ∫ x, f (turn s x) ∂ν := fun ν s hs =>
    integral_map (turn_cont hs).aemeasurable f.continuous.aestronglyMeasurable
  simp only [e _ ht₀, fun n => e _ (ht n)]
  let g : ℝ → BoundedContinuousFunction ℂ ℝ := fun s => if hs : 0 < s then
    BoundedContinuousFunction.ofNormedAddCommGroup (fun x => f (turn s x)) (f.continuous.comp (turn_cont hs)) ‖f‖ (fun x => f.norm_coe_le_norm _) else 0
  have h1 := FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 H (g t₀)
  have hg : ∀ {s : ℝ}, 0 < s → ∀ x, g s x = f (turn s x) := fun hs x => by simp only [g, dite_eq_left hs]; rfl
  simp only [coe_fv hμ, fun n => coe_fv (hm n), hg ht₀] at h1
  have hmass : Tendsto (fun n => (m n univ).toReal) atTop (𝓝 (μ univ).toReal) := by
    have h2 := FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 H (BoundedContinuousFunction.const ℂ 1)
    simp only [coe_fv hμ, fun n => coe_fv (hm n), BoundedContinuousFunction.const_apply, integral_const, smul_eq_mul, mul_one] at h2
    exact h2
  -- uniform closeness on the disk
  have hu : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x : ℂ, ‖x‖ ≤ 1 → |f (turn (t n) x) - f (turn t₀ x)| ≤ ε := by
    intro ε hε
    have hK : IsCompact {w : ℂ | ‖w‖ ≤ 1} := by
      have : {w : ℂ | ‖w‖ ≤ 1} = Metric.closedBall 0 1 := by ext w; simp
      rw [this]; exact isCompact_closedBall _ _
    have hc : ContinuousOn (fun p : ℝ × ℂ => f (turn p.1 p.2)) (Ioi 0 ×ˢ {w : ℂ | ‖w‖ ≤ 1}) :=
      f.continuous.comp_continuousOn (turn_joint.mono (prod_mono_right (subset_univ _)))
    have h3 := hK.mem_uniformity_of_prod (f := fun (s : ℝ) (x : ℂ) => f (turn s x)) hc (show t₀ ∈ Ioi (0 : ℝ) from ht₀) (Metric.dist_mem_uniformity hε)
    have h4 : {q : ℝ | ∀ x ∈ {w : ℂ | ‖w‖ ≤ 1}, (f (turn q x), f (turn t₀ x)) ∈ {p : ℝ × ℝ | dist p.1 p.2 < ε}} ∈ 𝓝 t₀ := by
      rw [← isOpen_Ioi.nhdsWithin_eq ht₀]
      obtain ⟨v, hv, h5⟩ := h3
      exact mem_of_superset hv h5
    filter_upwards [Ht h4] with n hn x hx
    exact (show dist _ _ < ε from hn x hx).le
  have h5 : Tendsto (fun n => ∫ x, f (turn (t n) x) ∂m n - ∫ x, f (turn t₀ x) ∂m n) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hp : 0 < (μ univ).toReal + 1 := by positivity
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((hu (ε / (2 * ((μ univ).toReal + 1))) (by positivity)).and
      (hmass.eventually (gt_mem_nhds (lt_add_one _))))
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨a1, a2⟩ := hN n hn
    have : IsFiniteMeasure (m n) := ⟨hm n⟩
    have i : ∀ {s : ℝ}, 0 < s → Integrable (fun x => f (turn s x)) (m n) := fun hs =>
      Integrable.of_bound (f.continuous.comp (turn_cont hs)).aestronglyMeasurable ‖f‖ (ae_of_all _ fun x => f.norm_coe_le_norm _)
    rw [dist_zero_right, ← integral_sub (i (ht n)) (i ht₀)]
    have hae : ∀ᵐ x ∂m n, ‖f (turn (t n) x) - f (turn t₀ x)‖ ≤ ε / (2 * ((μ univ).toReal + 1)) := by
      have : ∀ᵐ x ∂m n, x ∈ {w : ℂ | ‖w‖ ≤ 1} := by rw [ae_iff]; exact h0 n
      exact this.mono fun x hx => a1 x hx
    refine (norm_integral_le_of_norm_le_const hae).trans_lt ?_
    show _ * (m n univ).toReal < ε
    calc _ ≤ ε / (2 * ((μ univ).toReal + 1)) * ((μ univ).toReal + 1) := by gcongr
      _ = ε / 2 := by field_simp
      _ < ε := half_lt_self hε
  simpa using h5.add h1

end CriticalFK.P283
