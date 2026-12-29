import CriticalFK.P461Chart

/-! P461, part 2: a Jordan curve run by its Riemann map winds once around every inner point. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric IGBlueprint Complex
open scoped NNReal
namespace CriticalFK.P461
open S05 S44

theorem circleFrom_eq (x : ℂ) (t : ℝ) : S04.circleFrom x t = x * exp ((2 * Real.pi * t : ℝ) * I) := rfl

theorem norm_circleFrom {x : ℂ} (hx : ‖x‖ = 1) (t : ℝ) : ‖S04.circleFrom x t‖ = 1 := by
  rw [circleFrom_eq, norm_mul, hx, Complex.norm_exp_ofReal_mul_I, one_mul]

theorem continuous_circleFrom (x : ℂ) : Continuous (S04.circleFrom x) := by
  unfold S04.circleFrom; fun_prop

theorem Jor.exists_log {U : Set ℂ} {φ : ℂ → ℂ} (h : Jor U φ) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    ∃ L : ℂ → ℂ, ContinuousOn L (closedBall 0 1) ∧ ∀ ζ ∈ closedBall (0 : ℂ) 1, φ ζ - φ w = (ζ - w) * exp (L ζ) := by
  have hnhds : closedBall (0 : ℂ) 1 ∈ 𝓝 w := mem_of_superset (isOpen_ball.mem_nhds hw) ball_subset_closedBall
  have hdw : DifferentiableAt ℂ φ w := h.diff.differentiableAt (isOpen_ball.mem_nhds hw)
  have hc : ContinuousOn (dslope φ w) (closure IGBlueprint.D) := by
    change ContinuousOn (dslope φ w) (closure (ball 0 1))
    rw [closure_unit]
    exact (continuousOn_dslope hnhds).2 ⟨h.cont, hdw⟩
  have hn : ∀ z ∈ closure IGBlueprint.D, dslope φ w z ≠ 0 := by
    change ∀ z ∈ closure (ball 0 1), _
    rw [closure_unit]
    intro z hz
    rcases eq_or_ne z w with rfl | hne
    · rw [dslope_same]
      exact QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball h.diff (h.inj.mono ball_subset_closedBall) hw
    · rw [dslope_of_ne _ hne, slope_def_field]
      exact div_ne_zero (sub_ne_zero.2 fun he => hne (h.inj hz (ball_subset_closedBall hw) he)) (sub_ne_zero.2 hne)
  have h00 : (0 : ℂ) ∈ closure IGBlueprint.D := subset_closure (mem_ball_self one_pos)
  obtain ⟨L, hL, -, hLe⟩ := Lib.N23_1.exists_log_closedDisk hc hn (Complex.exp_log (hn 0 h00))
  have hcl : closure IGBlueprint.D = closedBall 0 1 := closure_unit
  rw [hcl] at hL hLe
  refine ⟨L, hL, fun ζ hζ => ?_⟩
  rw [hLe ζ hζ, ← smul_eq_mul, sub_smul_dslope]

theorem winds_circle {U : Set ℂ} {φ : ℂ → ℂ} (h : Jor U φ) {a : ℂ} (ha : ‖a‖ = 1) (k : ℤ) {z : ℂ} (hz : z ∈ U) :
    Winds (fun q : ℝ≥0 => φ (S04.circleFrom a (k * q))) 0 1 z k := by
  rw [← h.img] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  obtain ⟨L, hL, hLe⟩ := h.exists_log hw
  set ζ : ℝ≥0 → ℂ := fun q => S04.circleFrom a (k * q) with hζ
  have hn : ∀ q, ‖ζ q‖ = 1 := fun q => norm_circleFrom ha _
  have hcb : ∀ q, ζ q ∈ closedBall (0 : ℂ) 1 := fun q => mem_closedBall_zero_iff.2 (hn q).le
  have hcζ : Continuous ζ := (continuous_circleFrom a).comp (by fun_prop)
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
  set b : ℝ≥0 → ℂ := fun q => 1 - w / ζ q with hb
  have hζ0 : ∀ q, ζ q ≠ 0 := fun q h0 => by have := hn q; rw [h0, norm_zero] at this; exact zero_ne_one this
  have hbre : ∀ q, 0 < (b q).re := fun q => by
    have h1 : ‖w / ζ q‖ < 1 := by rw [norm_div, hn, div_one]; exact hw1
    have h2 := (Complex.re_le_norm (w / ζ q)).trans_lt h1
    simp only [hb, sub_re, one_re]; linarith
  have hcb' : Continuous b := continuous_const.sub (continuous_const.div hcζ hζ0)
  have harg : Continuous fun q => arg (b q) := continuous_iff_continuousAt.2 fun q =>
    (Complex.continuousAt_arg (Or.inl (hbre q))).comp hcb'.continuousAt
  have hcL : Continuous fun q => (L (ζ q)).im := Complex.continuous_im.comp
    (continuousOn_univ.1 (hL.comp hcζ.continuousOn fun q _ => hcb q))
  refine ⟨fun q => arg a + 2 * Real.pi * (k * q) + arg (b q) + (L (ζ q)).im, ?_, fun q _ => ⟨fun he => ?_, ?_⟩, ?_⟩
  · have : Continuous fun q : ℝ≥0 => arg a + 2 * Real.pi * (k * q) + arg (b q) + (L (ζ q)).im := by fun_prop
    exact this.continuousOn
  · have h1 := h.inj (hcb q) (ball_subset_closedBall hw) he
    have h2 := hn q
    rw [h1] at h2; exact hw1.ne h2
  · have e0 : φ (ζ q) - φ w = ζ q * b q * exp (L (ζ q)) := by
      rw [hLe _ (hcb q)]
      have : ζ q * b q = ζ q - w := by simp only [hb]; field_simp [hζ0 q]
      rw [this]
    have e1 : ζ q = exp (arg a * I) * exp ((2 * Real.pi * (k * q) : ℝ) * I) := by
      have : a = exp (arg a * I) := by
        conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I a, ha]
        simp
      rw [← this]; rfl
    have e2 : b q = ‖b q‖ * exp (arg (b q) * I) := (Complex.norm_mul_exp_arg_mul_I _).symm
    have e3 : exp (L (ζ q)) = Real.exp (L (ζ q)).re * exp ((L (ζ q)).im * I) := by
      conv_lhs => rw [← Complex.re_add_im (L (ζ q)), Complex.exp_add]
      simp
    have en : ‖φ (ζ q) - φ w‖ = ‖b q‖ * Real.exp (L (ζ q)).re := by
      rw [e0, norm_mul, norm_mul, hn, one_mul, Complex.norm_exp]
    show φ (ζ q) - φ w = ‖φ (ζ q) - φ w‖ * cis (arg a + 2 * Real.pi * (k * q) + arg (b q) + (L (ζ q)).im)
    rw [en, e0, e3]
    generalize L (ζ q) = l
    rw [e1]
    conv_lhs => rw [e2]
    unfold cis
    push_cast
    simp only [add_mul, Complex.exp_add]
    ring
  · have h1 : ζ 1 = ζ 0 := by
      simp only [hζ, circleFrom_eq]
      congr 1
      rw [Complex.exp_eq_exp_iff_exists_int]
      exact ⟨k, by push_cast; ring⟩
    have h2 : b 1 = b 0 := by simp only [hb, h1]
    simp only [h1, h2]; push_cast; ring

end CriticalFK.P461
