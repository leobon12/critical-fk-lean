import CriticalFK.P1194Modes
import IGBlueprint.Lib.N36_3Change

/-! P1194: the sleeve tests in the chart moved by a disc automorphism are ONE smooth
profile of the depth and the point, the same in every scale. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Topology Metric IGBlueprint
open scoped Real ContDiff
namespace CriticalFK.P1194
open S10 P205 IGBlueprint.Lib.N36_3

variable {a : ℂ}

def nu (a z : ℂ) : ℝ := ‖1 - (starRingEnd ℂ) a * z‖
def rho (a z : ℂ) : ℝ := ‖z - a‖

/-- The distance to the circle is multiplied by this function. -/
def gain (a z : ℂ) : ℝ := (1 - ‖a‖ ^ 2) / (nu a z * (nu a z + rho a z))

theorem nu_sq_sub (a z : ℂ) : nu a z ^ 2 - rho a z ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) := by
  unfold nu rho
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im]
  ring

theorem nu_pos {z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) : 0 < nu a z :=
  norm_pos_iff.2 (diskMob_den ha hz)

theorem norm_mob {l : ℂ} (hl : ‖l‖ = 1) (z : ℂ) : ‖l * diskMob a z‖ = rho a z / nu a z := by
  rw [norm_mul, hl, one_mul, diskMob, norm_div]; rfl

theorem one_sub_mob {l z : ℂ} (hl : ‖l‖ = 1) (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    1 - ‖l * diskMob a z‖ = (1 - ‖z‖ ^ 2) * gain a z := by
  have hn := nu_pos ha hz
  have hr : 0 ≤ rho a z := norm_nonneg _
  have h := nu_sq_sub a z
  rw [norm_mob hl, gain]
  have h2 : nu a z + rho a z ≠ 0 := by positivity
  field_simp
  linarith

theorem norm_deriv_mob {l z : ℂ} (hl : ‖l‖ = 1) (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    ‖deriv (fun y => l * diskMob a y) z‖ = (1 - ‖a‖ ^ 2) / nu a z ^ 2 := by
  have hd := diskMob_den ha hz
  have h1 : HasDerivAt (fun y : ℂ => y - a) 1 z := (hasDerivAt_id z).sub_const a
  have h2 : HasDerivAt (fun y : ℂ => 1 - (starRingEnd ℂ) a * y) (-((starRingEnd ℂ) a * 1)) z :=
    ((hasDerivAt_id z).const_mul _).const_sub 1
  have h3 := (h1.div h2 hd).const_mul l
  have h4 : deriv (fun y => l * diskMob a y) z =
      l * ((1 * (1 - (starRingEnd ℂ) a * z) - (z - a) * -((starRingEnd ℂ) a * 1)) /
        (1 - (starRingEnd ℂ) a * z) ^ 2) := h3.deriv
  have h5 : 1 * (1 - (starRingEnd ℂ) a * z) - (z - a) * -((starRingEnd ℂ) a * 1) =
      ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) := by
    have := Complex.mul_conj a
    rw [Complex.normSq_eq_norm_sq] at this
    push_cast at this ⊢
    linear_combination -this
  have h6 : 0 ≤ 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  rw [h4, h5, norm_mul, hl, one_mul, norm_div, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg h6]
  rfl

/-- Where the profile is smooth. -/
def good (a : ℂ) : Set ℂ := {z | 1 - (starRingEnd ℂ) a * z ≠ 0 ∧ z - a ≠ 0 ∧ ‖z‖ < 2}

theorem good_open (a : ℂ) : IsOpen (good a) := by
  have h1 : IsOpen {z : ℂ | 1 - (starRingEnd ℂ) a * z ≠ 0} :=
    isOpen_ne_fun (by fun_prop) continuous_const
  have h2 : IsOpen {z : ℂ | z - a ≠ 0} := isOpen_ne_fun (by fun_prop) continuous_const
  exact h1.inter (h2.inter (isOpen_lt continuous_norm continuous_const))

theorem nu_smooth {z : ℂ} (hz : z ∈ good a) : ContDiffAt ℝ ∞ (nu a) z :=
  (contDiffAt_norm ℝ hz.1).comp z (f := fun z : ℂ => 1 - (starRingEnd ℂ) a * z)
    (contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id))

theorem rho_smooth {z : ℂ} (hz : z ∈ good a) : ContDiffAt ℝ ∞ (rho a) z :=
  (contDiffAt_norm ℝ hz.2.1).comp z (f := fun z : ℂ => z - a) (contDiffAt_id.sub contDiffAt_const)

theorem gain_smooth {z : ℂ} (hz : z ∈ good a) : ContDiffAt ℝ ∞ (gain a) z := by
  have h1 : 0 < nu a z := norm_pos_iff.2 hz.1
  have h2 : 0 ≤ rho a z := norm_nonneg _
  exact contDiffAt_const.div ((nu_smooth hz).mul ((nu_smooth hz).add (rho_smooth hz)))
    (by positivity)

theorem gain_pos (ha : ‖a‖ < 1) {z : ℂ} (hz : z ∈ good a) : 0 < gain a z := by
  have h1 : 0 < nu a z := norm_pos_iff.2 hz.1
  have h2 : 0 ≤ rho a z := norm_nonneg _
  have h3 : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  unfold gain
  positivity

/-- The angular part of the profile. -/
def ang (l a : ℂ) (ψ : ℝ → ℝ) (z : ℂ) : ℝ :=
  ψ (l * diskMob a z).arg * ((1 - ‖a‖ ^ 2) / nu a z ^ 2) ^ 2 /
    (rho a z / nu a z * ∫ t, sleeveBump t)

theorem ang_smooth {l : ℂ} (hl : ‖l‖ = 1) {ψ : ℝ → ℝ} (hψ : AngularTest ψ) {z : ℂ}
    (hz : z ∈ good a) : ContDiffAt ℝ ∞ (ang l a ψ) z := by
  have h1 : 0 < nu a z := norm_pos_iff.2 hz.1
  have h2 : 0 < rho a z := norm_pos_iff.2 hz.2.1
  have hl0 : l ≠ 0 := norm_pos_iff.1 (by rw [hl]; exact one_pos)
  have hm : l * diskMob a z ≠ 0 := mul_ne_zero hl0 (div_ne_zero hz.2.1 hz.1)
  have hms : ContDiffAt ℝ ∞ (fun z => l * diskMob a z) z := by
    have e : (fun z => l * diskMob a z) =
        fun z : ℂ => l * ((z - a) * (1 - (starRingEnd ℂ) a * z)⁻¹) := by
      funext y
      rw [diskMob, div_eq_mul_inv]
    rw [e]
    exact contDiffAt_const.mul ((contDiffAt_id.sub contDiffAt_const).mul
      ((contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)).inv hz.1))
  have h3 : ContDiffAt ℝ ∞ (fun z => ψ (l * diskMob a z).arg) z :=
    ContDiffAt.comp z (g := fun w : ℂ => ψ w.arg) (arg_smooth hψ hm) hms
  exact (h3.mul ((contDiffAt_const.div ((nu_smooth hz).pow 2) (by positivity)).pow 2)).div
    (((rho_smooth hz).div (nu_smooth hz) h1.ne').mul contDiffAt_const)
    (mul_pos (div_pos h2 h1) bump_integral_pos).ne'

/-- The point of the plane which belongs to a point of the box. -/
def pt3 (L : ℕ) (x : Fin 3 → ℝ) : ℂ := ((side L * x 1 : ℝ) : ℂ) + ((side L * x 2 : ℝ) : ℂ) * Complex.I

theorem pt3_smooth (L : ℕ) : ContDiff ℝ ∞ (pt3 L) :=
  (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (contDiff_apply ℝ ℝ 1))).add
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (contDiff_apply ℝ ℝ 2))).mul contDiff_const)

theorem pt3_pos (L k : ℕ) (z : ℂ) : pt3 L (pos L k z) = z := by
  have hs := (side_pos L).ne'
  have h1 : side L * pos L k z 1 = z.re := mul_div_cancel₀ _ hs
  have h2 : side L * pos L k z 2 = z.im := mul_div_cancel₀ _ hs
  rw [pt3, h1, h2, Complex.re_add_im]

/-- **One profile for all scales.** -/
theorem exists_profile {l : ℂ} (hl : ‖l‖ = 1) (ha : ‖a‖ < 1) {ψ : ℝ → ℝ} (hψ : AngularTest ψ) :
    ∃ (L : ℕ) (H : (Fin 3 → ℝ) → ℝ), ContDiff ℝ ∞ H ∧ HasCompactSupport H ∧ tsupport H ⊆ box ∧
      (∀ x, H x ≠ 0 → side L * x 0 ∈ Icc (((L : ℝ) + 1)⁻¹) ((L : ℝ) + 1)) ∧
      ∀ (k : ℕ) (z : ℂ), ‖z‖ < 1 →
        sleeveDensity k ψ (l * diskMob a z) * ‖deriv (fun y => l * diskMob a y) z‖ ^ 2 =
          (sleeveWidth k)⁻¹ * H (pos L k z) := by
  let K : Set ℂ := {z | ‖z‖ ≤ 1 ∧ nu a z ≤ 2 * rho a z}
  have hcn : Continuous (nu a) := by unfold nu; fun_prop
  have hcr : Continuous (rho a) := by unfold rho; fun_prop
  have hK : IsClosed K := (isClosed_le continuous_norm continuous_const).inter
    (isClosed_le hcn (continuous_const.mul hcr))
  have hKg : K ⊆ good a := fun z hz => by
    have h1 := nu_pos ha hz.1
    refine ⟨norm_pos_iff.1 h1, norm_pos_iff.1 (show 0 < rho a z by linarith [hz.2]), ?_⟩
    linarith [hz.1]
  obtain ⟨η, h2, h3, h4⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := ⊤)
    (modelWithCornersSelf ℝ ℂ) (good_open a).isClosed_compl hK
    (disjoint_left.2 fun z hz hz' => hz (hKg hz'))
  have hη : ContDiff ℝ ∞ η := η.contMDiff.contDiff
  have hsup : tsupport η ⊆ good a := fun z hz => by
    by_contra hn
    exact notMem_tsupport_iff_eventuallyEq.2 (h2.filter_mono (nhds_le_nhdsSet hn)) hz
  have hcomp : IsCompact (tsupport η) := (isCompact_closedBall (0 : ℂ) 2).of_isClosed_subset
    (isClosed_tsupport _) fun z hz => mem_closedBall_zero_iff.2 (hsup hz).2.2.le
  have hgc : ContinuousOn (gain a) (tsupport η) := fun z hz =>
    (gain_smooth (hsup hz)).continuousAt.continuousWithinAt
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hgc
  obtain ⟨M', hM'⟩ := hcomp.exists_bound_of_continuousOn
    (hgc.inv₀ fun z hz => (gain_pos ha (hsup hz)).ne')
  obtain ⟨L, hL⟩ := exists_nat_ge (max M (2 * M'))
  have hLM : M ≤ L := (le_max_left _ _).trans hL
  have hLM' : 2 * M' ≤ L := (le_max_right _ _).trans hL
  have hL0 : (0 : ℝ) < (L : ℝ) + 1 := by positivity
  let H : (Fin 3 → ℝ) → ℝ := fun x =>
    sleeveBump (side L * x 0 * gain a (pt3 L x) - 1) * (η (pt3 L x) * ang l a ψ (pt3 L x))
  have hne (x) (hx : H x ≠ 0) : pt3 L x ∈ tsupport η ∧
      side L * x 0 ∈ Icc (((L : ℝ) + 1)⁻¹) ((L : ℝ) + 1) := by
    have e1 : pt3 L x ∈ tsupport η :=
      subset_tsupport _ fun h => hx (by simp only [H, h, zero_mul, mul_zero])
    have e2 : side L * x 0 * gain a (pt3 L x) - 1 ∈ Ioo (0 : ℝ) 1 := by
      by_contra h
      exact hx (by simp only [H, bump_zero h, zero_mul])
    have e3 := gain_pos ha (hsup e1)
    have e4 := hM _ e1
    have e5 := hM' _ e1
    rw [Real.norm_of_nonneg e3.le] at e4
    rw [Pi.inv_apply, Real.norm_of_nonneg (inv_pos.2 e3).le] at e5
    set γ := gain a (pt3 L x)
    set s := side L * x 0
    have hs : 0 < s := by
      by_contra h
      have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) e3.le
      linarith [e2.1]
    refine ⟨e1, ?_, ?_⟩
    · rw [inv_le_iff_one_le_mul₀ hL0]
      have : s * γ ≤ s * ((L : ℝ) + 1) := mul_le_mul_of_nonneg_left (by linarith) hs.le
      linarith [e2.1]
    · have h5 : s = s * γ * γ⁻¹ := by field_simp
      rw [h5]
      have h6 : s * γ * γ⁻¹ ≤ 2 * γ⁻¹ :=
        mul_le_mul_of_nonneg_right (by linarith [e2.2]) (inv_pos.2 e3).le
      linarith
  have hbd (x) (hx : H x ≠ 0) : x ∈ closedBall (0 : Fin 3 → ℝ) (1 / 4) := by
    obtain ⟨e1, e2⟩ := hne x hx
    have hS := side_pos L
    have hS8 := eight_le_side L
    have hn : ‖pt3 L x‖ ≤ 2 := (hsup e1).2.2.le
    have hre : (pt3 L x).re = side L * x 1 := by simp [pt3]
    have him : (pt3 L x).im = side L * x 2 := by simp [pt3]
    have key {y : ℝ} (hy : |side L * y| ≤ 2) : |y| ≤ 1 / 4 := by
      rw [abs_mul, abs_of_pos hS] at hy
      nlinarith [abs_nonneg y]
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    rw [Real.norm_eq_abs]
    fin_cases i
    · have h0 : 0 < side L * x 0 := lt_of_lt_of_le (by positivity) e2.1
      have h1 : |side L * x 0| ≤ (L : ℝ) + 1 := by rw [abs_of_pos h0]; exact e2.2
      rw [abs_mul, abs_of_pos hS] at h1
      have h7 : 8 * ((L : ℝ) + 1) * |x 0| ≤ (L : ℝ) + 1 := h1
      show |x 0| ≤ 1 / 4
      nlinarith [abs_nonneg (x 0)]
    · exact key (y := x 1) (by rw [← hre]; exact (Complex.abs_re_le_norm _).trans hn)
    · exact key (y := x 2) (by rw [← him]; exact (Complex.abs_im_le_norm _).trans hn)
  have hts : tsupport H ⊆ closedBall 0 (1 / 4) :=
    closure_minimal (fun x hx => hbd x hx) isClosed_closedBall
  refine ⟨L, H, contDiff_iff_contDiffAt.2 fun x => ?_,
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hts,
    hts.trans fun x hx i => ?_, fun x hx => (hne x hx).2, fun k z hz => ?_⟩
  · by_cases hx : pt3 L x ∈ tsupport η
    · have hg := hsup hx
      have hp := (pt3_smooth L).contDiffAt (x := x)
      have h0 : ContDiffAt ℝ ∞ (fun x : Fin 3 → ℝ => x 0) x := (contDiff_apply ℝ ℝ 0).contDiffAt
      exact (bump_smooth.contDiffAt.comp x (((contDiffAt_const.mul h0).mul
        ((gain_smooth hg).comp x hp)).sub contDiffAt_const)).mul
        ((hη.contDiffAt.comp x hp).mul ((ang_smooth hl hψ hg).comp x hp))
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(pt3_smooth L).continuous.continuousAt.preimage_mem_nhds
        ((isClosed_tsupport η).isOpen_compl.mem_nhds hx)] with y hy
      simp only [H, image_eq_zero_of_notMem_tsupport hy, zero_mul, mul_zero]
  · have h := (norm_le_pi_norm x i).trans (mem_closedBall_zero_iff.1 hx)
    rw [Real.norm_eq_abs] at h
    linarith
  · have hw := width_pos k
    have hx0 : side L * pos L k z 0 = depth k z := mul_div_cancel₀ _ (side_pos L).ne'
    have hsum : depth k z * gain a z = (1 - ‖l * diskMob a z‖) / sleeveWidth k := by
      rw [one_sub_mob hl ha hz.le, depth]; ring
    simp only [H, pt3_pos, hx0, hsum]
    rw [norm_deriv_mob hl ha hz.le, sleeveDensity]
    by_cases hb : sleeveBump ((1 - ‖l * diskMob a z‖) / sleeveWidth k - 1) = 0
    · rw [hb]; ring
    · have h5 : (1 - ‖l * diskMob a z‖) / sleeveWidth k - 1 < 1 := by
        by_contra h
        exact hb (bump_zero fun h' => h h'.2)
      have h6 : 1 - ‖l * diskMob a z‖ < 2 * sleeveWidth k := by
        rw [sub_lt_iff_lt_add, div_lt_iff₀ hw] at h5
        linarith
      have hn := nu_pos ha hz.le
      have h7 : 1 / 2 < rho a z / nu a z := by
        rw [← norm_mob hl]; linarith [width_le k]
      rw [lt_div_iff₀ hn] at h7
      have hzK : z ∈ K := ⟨hz.le, by linarith⟩
      have hr : 0 < rho a z := by linarith
      rw [h3.self_of_nhdsSet z hzK, one_mul, norm_mob hl, ang]
      have hI := bump_integral_pos.ne'
      field_simp

end CriticalFK.P1194
