import CriticalFK.P25DiscDet
import CriticalFK.P25DiscPush
import InteractingSLE.Foundations.Complex.Kernel

/-! P25: cells in the plane with their Riemann maps: conformal radius, the weighted disc seen in
the cell, and the comparison of a cell with a larger one. -/
noncomputable section
open Set Filter Topology Metric Complex Real MeasureTheory
open scoped ENNReal
namespace CriticalFK.P25
open Disc

/-- A cell with a Riemann map `φ` to the unit disc which vanishes at `z`, and its inverse `f`. -/
structure Cell (V : Set ℂ) (z : ℂ) (φ f : ℂ → ℂ) : Prop where
  isOpen : IsOpen V
  dφ : DifferentiableOn ℂ φ V
  mφ : MapsTo φ V (ball 0 1)
  df : DifferentiableOn ℂ f (ball 0 1)
  mf : MapsTo f (ball 0 1) V
  left : ∀ x ∈ ball (0 : ℂ) 1, φ (f x) = x
  right : ∀ y ∈ V, f (φ y) = y
  zero : f 0 = z

theorem exists_cell {V : Set ℂ} (hVo : IsOpen V) (hVc : IsConnected V) (hVs : IsSimplyConnected V)
    (hVne : V ≠ univ) {z : ℂ} (hz : z ∈ V) : ∃ φ f, Cell V z φ f := by
  obtain ⟨φ, ⟨hφ, -, -⟩, hf, h0, -⟩ :=
    InteractingSLE.exists_isConformalBijection_ball_and_inv hVo hVc hVs hVne hz
  refine ⟨φ, _, hVo, hφ.1, hφ.2.mapsTo, hf.1, hf.2.mapsTo, fun x hx => ?_, fun y hy => ?_, h0⟩
  · exact Function.invFunOn_eq (hφ.2.surjOn hx)
  · exact hφ.2.injOn.leftInvOn_invFunOn hy

/-- Conformal radius, read from any map to the disc. -/
def cr (φ : ℂ → ℂ) (y : ℂ) : ℝ := (1 - ‖φ y‖ ^ 2) / ‖deriv φ y‖

/-- The weighted disc of radius `ρ`, seen in the cell. -/
def dens (V : Set ℂ) (φ : ℂ → ℂ) (ρ : ℝ) : ℂ → ℝ≥0∞ :=
  (V ∩ {y | ‖φ y‖ < ρ}).indicator fun y => ENNReal.ofReal (‖deriv φ y‖ ^ 2 * wt ‖φ y‖)

namespace Cell
variable {V O : Set ℂ} {z : ℂ} {φ f φ' f' : ℂ → ℂ}

theorem deriv_mul (h : Cell V z φ f) {x : ℂ} (hx : x ∈ ball (0 : ℂ) 1) :
    deriv φ (f x) * deriv f x = 1 := by
  have h1 := (h.dφ.differentiableAt (h.isOpen.mem_nhds (h.mf hx))).hasDerivAt
  have h2 := (h.df.differentiableAt (isOpen_ball.mem_nhds hx)).hasDerivAt
  have h3 := h1.comp x h2
  have h4 : φ ∘ f =ᶠ[𝓝 x] id := by
    filter_upwards [isOpen_ball.mem_nhds hx] with w hw using h.left w hw
  exact (h3.congr_of_eventuallyEq h4.symm).unique (hasDerivAt_id x)

theorem injf (h : Cell V z φ f) : InjOn f (ball 0 1) := fun a ha b hb e => by
  rw [← h.left a ha, e, h.left b hb]

theorem injφ (h : Cell V z φ f) : InjOn φ V := fun a ha b hb e => by
  rw [← h.right a ha, e, h.right b hb]

theorem φ_zero (h : Cell V z φ f) : φ z = 0 := by
  rw [← h.zero, h.left 0 (by simp)]

theorem mem (h : Cell V z φ f) : z ∈ V := h.zero ▸ h.mf (by simp)

theorem deriv_pos (h : Cell V z φ f) {y : ℂ} (hy : y ∈ V) : 0 < ‖deriv φ y‖ := by
  have := h.deriv_mul (h.mφ hy)
  rw [h.right y hy] at this
  exact norm_pos_iff.2 (left_ne_zero_of_mul_eq_one this)

theorem cr_pos (h : Cell V z φ f) {y : ℂ} (hy : y ∈ V) : 0 < cr φ y := by
  have h1 : ‖φ y‖ < 1 := by simpa using h.mφ hy
  have h2 : 0 < 1 - ‖φ y‖ ^ 2 := by nlinarith [norm_nonneg (φ y)]
  exact div_pos h2 (h.deriv_pos hy)

/-- The conformal radius is comparable with the distance to the boundary. -/
theorem cr_koebe (h : Cell V z φ f) {y : ℂ} (hy : y ∈ V) :
    infDist y Vᶜ ≤ cr φ y ∧ cr φ y ≤ 48 * infDist y Vᶜ := by
  have ha : ‖φ y‖ < 1 := by simpa using h.mφ hy
  have hna : ‖-φ y‖ < 1 := by simpa using ha
  have hab : φ y ∈ ball (0 : ℂ) 1 := h.mφ hy
  set g : ℂ → ℂ := fun x => f (quo (-φ y) x) with hg
  have hin : MapsTo (quo (-φ y)) (ball 0 1) (ball 0 1) := fun ζ hζ => by
    rw [mem_ball_zero_iff] at hζ ⊢; exact quo_norm_lt hna hζ
  have hdq : ∀ b ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ (quo (-φ y)) b := fun b hb =>
    (hasDerivAt_quo (den_ne hna (mem_ball_zero_iff.1 hb).le)).differentiableAt
  have hgd : DifferentiableOn ℂ g (ball 0 1) := fun x hx =>
    ((h.df.differentiableAt (isOpen_ball.mem_nhds (hin hx))).comp x
      (hdq x hx)).differentiableWithinAt
  have hgi : InjOn g (ball 0 1) := fun v hv w hw e =>
    quo_injOn hna hv hw (h.injf (hin hv) (hin hw) e)
  have himg : g '' ball 0 1 = V := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩; exact h.mf (hin hx)
    · intro v hv
      have hv1 : ‖φ v‖ < 1 := by simpa using h.mφ hv
      refine ⟨quo (φ y) (φ v), by simpa using quo_norm_lt ha hv1, ?_⟩
      simp only [hg]
      rw [quo_neg_quo ha hv1.le, h.right v hv]
  have hg0 : g 0 = y := by simp only [hg, quo_neg_zero, h.right y hy]
  have hdg : ‖deriv g 0‖ = cr φ y := by
    have e1 := hasDerivAt_quo (a := -φ y) (b := 0) (den_ne hna (by simp))
    have e2 : HasDerivAt f (deriv f (φ y)) (quo (-φ y) 0) := by
      rw [quo_neg_zero]
      exact (h.df.differentiableAt (isOpen_ball.mem_nhds hab)).hasDerivAt
    have e3 : deriv g 0 = _ := (e2.comp (0 : ℂ) e1).deriv
    have e4 := h.deriv_mul hab
    rw [h.right y hy] at e4
    have e5 : ‖deriv φ y‖ * ‖deriv f (φ y)‖ = 1 := by rw [← norm_mul, e4, norm_one]
    have e6 := norm_one_sub hna
    have e7 := h.deriv_pos hy
    rw [e3]
    simp only [norm_mul, norm_div, norm_pow, e6, mul_zero, sub_zero, norm_one, norm_neg, cr]
    rw [eq_div_iff e7.ne']
    linear_combination (1 - ‖φ y‖ ^ 2) * e5
  have k1 := QuantumZipper.CA.Koebe.infDist_le_mul_norm_deriv one_pos hgd hgi
  have k2 := QuantumZipper.CA.Koebe.koebeCovConst_mul_le_infDist one_pos hgd hgi
  rw [hg0, himg, hdg, one_mul] at k1
  rw [hg0, himg, hdg, mul_one, QuantumZipper.CA.Koebe.koebeCovConst] at k2
  exact ⟨k1, by linarith⟩

theorem image_ball (h : Cell V z φ f) {ρ : ℝ} (hρ : ρ ≤ 1) :
    f '' ball 0 ρ = V ∩ {y | ‖φ y‖ < ρ} := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx1 := ball_subset_ball hρ hx
    refine ⟨h.mf hx1, ?_⟩
    simpa [h.left x hx1] using hx
  · rintro ⟨hy, hy2⟩
    exact ⟨φ y, by simpa using hy2, h.right y hy⟩

/-- Change of variables to the cell. -/
theorem lintegral_dens (h : Cell V z φ f) {ρ : ℝ} (hρ : ρ ≤ 1) (Φ : ℂ → ℝ≥0∞) :
    ∫⁻ x in ball (0 : ℂ) ρ, ENNReal.ofReal (wt ‖x‖) * Φ (f x) = ∫⁻ y, dens V φ ρ y * Φ y := by
  have hsub : ball (0 : ℂ) ρ ⊆ ball 0 1 := ball_subset_ball hρ
  have hm : MeasurableSet (V ∩ {y | ‖φ y‖ < ρ}) := by
    rw [← h.image_ball hρ]
    exact (isOpen_image isOpen_ball (h.df.mono hsub) (h.injf.mono hsub)).measurableSet
  have e : ∀ y, dens V φ ρ y * Φ y = (V ∩ {y | ‖φ y‖ < ρ}).indicator
      (fun y => ENNReal.ofReal (‖deriv φ y‖ ^ 2 * wt ‖φ y‖) * Φ y) y := fun y => by
    by_cases hy : y ∈ V ∩ {y | ‖φ y‖ < ρ}
    · simp only [dens, indicator_of_mem hy]
    · simp only [dens, indicator_of_notMem hy, zero_mul]
  rw [lintegral_congr e, lintegral_indicator hm, ← h.image_ball hρ,
    lintegral_image isOpen_ball h.df h.injf measurableSet_ball hsub]
  refine setLIntegral_congr_fun measurableSet_ball fun x hx => ?_
  have hx1 := hsub hx
  have hd := h.deriv_mul hx1
  have hd2 : ‖deriv φ (f x)‖ * ‖deriv f x‖ = 1 := by rw [← norm_mul, hd, norm_one]
  rw [h.left x hx1, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  linear_combination -(‖deriv φ (f x)‖ * ‖deriv f x‖ + 1) * wt ‖x‖ * hd2

theorem lintegral_dens_one (h : Cell V z φ f) {ρ : ℝ} (hρ : ρ ≤ 1) :
    ∫⁻ y, dens V φ ρ y = mass (ball 0 ρ) := by
  have := h.lintegral_dens hρ fun _ => 1
  simpa [mass] using this.symm

/-- The transition map of two nested cells. -/
theorem trans_props (hO : Cell O z φ f) (hV : Cell V z φ' f') (hOV : O ⊆ V) :
    DifferentiableOn ℂ (fun x => φ' (f x)) (ball 0 1) ∧ InjOn (fun x => φ' (f x)) (ball 0 1) ∧
      MapsTo (fun x => φ' (f x)) (ball 0 1) (ball 0 1) ∧ φ' (f 0) = 0 ∧
      ∀ x ∈ ball (0 : ℂ) 1, hyp (fun x => φ' (f x)) x = cr φ (f x) / cr φ' (f x) := by
  refine ⟨hV.dφ.comp hO.df (fun x hx => hOV (hO.mf hx)),
    fun a ha b hb e => hO.injf ha hb (hV.injφ (hOV (hO.mf ha)) (hOV (hO.mf hb)) e),
    fun x hx => hV.mφ (hOV (hO.mf hx)), by rw [hO.zero, hV.φ_zero], fun x hx => ?_⟩
  have hfx := hO.mf hx
  have h1 := (hV.dφ.differentiableAt (hV.isOpen.mem_nhds (hOV hfx))).hasDerivAt
  have h2 := (hO.df.differentiableAt (isOpen_ball.mem_nhds hx)).hasDerivAt
  have h3 : deriv (fun x => φ' (f x)) x = deriv φ' (f x) * deriv f x := (h1.comp x h2).deriv
  have hd2 : ‖deriv φ (f x)‖ * ‖deriv f x‖ = 1 := by
    rw [← norm_mul, hO.deriv_mul hx, norm_one]
  have p1 := hO.deriv_pos hfx
  have p2 := hV.deriv_pos (hOV hfx)
  have p3 : 0 < 1 - ‖φ' (f x)‖ ^ 2 := by
    have : ‖φ' (f x)‖ < 1 := by simpa using hV.mφ (hOV hfx)
    nlinarith [norm_nonneg (φ' (f x))]
  rw [hyp, cr, cr, h3, hO.left x hx, norm_mul]
  field_simp
  linear_combination (1 - ‖x‖ ^ 2) * hd2

end Cell
end CriticalFK.P25
