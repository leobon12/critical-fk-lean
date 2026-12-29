import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Calculus.MeanValue

/-! P104: a conformal map `f` of the disk whose image contains the part of the disk near a point `q` of the
circle has an inverse `g` which is Lipschitz near `q`, with a constant that only depends on `|f 0|`.
So `q` has exactly one preimage, and the preimages converge when the maps converge. -/
noncomputable section
open Set Filter Topology Metric
namespace CriticalFK.P104

variable {f g : ℂ → ℂ} {q : ℂ} {ε : ℝ}

theorem mob_den {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ < 1) : 1 - (starRingEnd ℂ) a * w ≠ 0 := fun h => by
  have h1 : ‖(starRingEnd ℂ) a * w‖ = 1 := by rw [← sub_eq_zero.1 h, norm_one]
  rw [norm_mul, RCLike.norm_conj] at h1
  nlinarith [norm_nonneg a, norm_nonneg w]

theorem mob_key (a w : ℂ) : ‖1 - (starRingEnd ℂ) a * w‖ ^ 2 - ‖w - a‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖w‖ ^ 2) := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.one_re, Complex.one_im, Complex.conj_re, Complex.conj_im]; ring

/-- **Schwarz–Pick.** -/
theorem pick (hd : DifferentiableOn ℂ f (ball 0 1)) (hm : MapsTo f (ball 0 1) (ball 0 1)) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖f z - f 0‖ ≤ ‖z‖ * ‖1 - (starRingEnd ℂ) (f 0) * f z‖ := by
  have hb : ∀ w : ℂ, ‖w‖ < 1 → ‖f w‖ < 1 := fun w hw => by simpa using hm (show w ∈ ball (0 : ℂ) 1 by simpa using hw)
  have h0 : ‖f 0‖ < 1 := hb 0 (by simp)
  have hlt : ∀ w : ℂ, ‖w‖ < 1 → ‖(w - f 0) / (1 - (starRingEnd ℂ) (f 0) * w)‖ ≤ 1 := fun w hw => by
    rw [norm_div, div_le_one (norm_pos_iff.2 (mob_den h0 hw)), ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← sub_nonneg, mob_key]
    exact mul_nonneg (by nlinarith [norm_nonneg (f 0)]) (by nlinarith [norm_nonneg w])
  have hF : DifferentiableOn ℂ (fun w => (f w - f 0) / (1 - (starRingEnd ℂ) (f 0) * f w)) (ball 0 1) :=
    (hd.sub_const _).div ((hd.const_mul _).const_sub 1) fun w hw => mob_den h0 (hb w (by simpa using hw))
  have h3 := Complex.dist_le_div_mul_dist_of_mapsTo_ball (c := 0) (R₁ := 1) (R₂ := 1) (z := z) hF
    (fun w hw => by rw [mem_closedBall, sub_self, zero_div, dist_zero_right]; exact hlt _ (hb w (by simpa using hw))) (by simpa using hz)
  rw [sub_self, zero_div, dist_zero_right, dist_zero_right, div_one, one_mul, norm_div,
    div_le_iff₀ (norm_pos_iff.2 (mob_den h0 (hb z hz)))] at h3
  exact h3

/-- `1 - |f z| ≥ (1 - |f 0|) (1 - |z|) / 4`. -/
theorem one_sub_le (hd : DifferentiableOn ℂ f (ball 0 1)) (hm : MapsTo f (ball 0 1) (ball 0 1)) {z : ℂ} (hz : ‖z‖ < 1) :
    (1 - ‖f 0‖) * (1 - ‖z‖) ≤ 4 * (1 - ‖f z‖) := by
  have hb : ∀ w : ℂ, ‖w‖ < 1 → ‖f w‖ < 1 := fun w hw => by simpa using hm (show w ∈ ball (0 : ℂ) 1 by simpa using hw)
  have h0 : ‖f 0‖ < 1 := hb 0 (by simp)
  have hfz := hb z hz
  have h4 := pick hd hm hz
  have h5 := mob_key (f 0) (f z)
  have h6 : 1 - ‖f 0‖ ≤ ‖1 - (starRingEnd ℂ) (f 0) * f z‖ := by
    have h7 : ‖(starRingEnd ℂ) (f 0) * f z‖ ≤ ‖f 0‖ := by
      rw [norm_mul, RCLike.norm_conj]; nlinarith [norm_nonneg (f 0), norm_nonneg (f z)]
    have := norm_sub_norm_le (1 : ℂ) ((starRingEnd ℂ) (f 0) * f z)
    rw [norm_one] at this; linarith
  set D := ‖1 - (starRingEnd ℂ) (f 0) * f z‖
  set a := ‖f 0‖
  set b := ‖f z‖
  set c := ‖z‖
  have h8 : ‖f z - f 0‖ ^ 2 ≤ c ^ 2 * D ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h4 2
  have hz0 : 0 ≤ c := norm_nonneg z
  have ha0 : 0 ≤ a := norm_nonneg _
  have hf0 : 0 ≤ b := norm_nonneg _
  have h10 : (1 - a) ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (by linarith) h6 2
  have hpos : 0 < 1 - a := by linarith
  have h11 : (1 - c) * (1 - a) ^ 2 ≤ (1 - c ^ 2) * D ^ 2 := mul_le_mul (by nlinarith) h10 (sq_nonneg _) (by nlinarith)
  have h12 : (1 - a) * ((1 - c) * (1 - a)) ≤ (1 - a) * ((1 + a) * (1 - b ^ 2)) := by nlinarith
  have h13 := le_of_mul_le_mul_left h12 hpos
  have h14 : (1 + a) * (1 - b ^ 2) ≤ 4 * (1 - b) := by
    have : (1 + a) * (1 + b) ≤ 4 := by nlinarith
    nlinarith
  linarith

theorem osc (hd : DifferentiableOn ℂ f (ball 0 1)) (hm : MapsTo f (ball 0 1) (ball 0 1)) {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖f z - f 0‖ ≤ 2 * (1 - ‖f 0‖) := by
  have h0 : ‖f 0‖ < 1 := by simpa using hm (mem_ball_self one_pos)
  have h1 := pick hd hm (z := z) (by linarith)
  have h2 : ‖1 - (starRingEnd ℂ) (f 0) * f z‖ ≤ (1 - ‖f 0‖ ^ 2) + ‖f 0‖ * ‖f z - f 0‖ := by
    have e : 1 - (starRingEnd ℂ) (f 0) * f z = ((1 - ‖f 0‖ ^ 2 : ℝ) : ℂ) - (starRingEnd ℂ) (f 0) * (f z - f 0) := by
      push_cast; rw [← Complex.conj_mul']; ring
    rw [e]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [Complex.norm_real, Real.norm_of_nonneg]; nlinarith [norm_nonneg (f 0)]
    · rw [norm_mul, RCLike.norm_conj]
  have h3 := norm_nonneg (f z - f 0)
  have h4 := norm_nonneg (f 0)
  have h5 : ‖f z - f 0‖ ≤ 1 / 2 * ((1 - ‖f 0‖ ^ 2) + ‖f 0‖ * ‖f z - f 0‖) :=
    h1.trans (mul_le_mul hz h2 (norm_nonneg _) (by norm_num))
  nlinarith

/-- Schwarz–Pick for the derivative at the centre of a ball. -/
theorem deriv_bd {p : ℂ} {r : ℝ} (hr : 0 < r) (hd : DifferentiableOn ℂ g (ball p r)) (hm : MapsTo g (ball p r) (ball 0 1)) :
    ‖deriv g p‖ ≤ 4 * (1 - ‖g p‖) / r := by
  let G : ℂ → ℂ := fun z => g (p + r * z)
  have hmap : MapsTo (fun z : ℂ => p + r * z) (ball 0 1) (ball p r) := fun z hz => by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    have : ‖z‖ < 1 := by simpa using hz
    nlinarith
  have hG : DifferentiableOn ℂ G (ball 0 1) := hd.comp (by fun_prop) hmap
  have hGm : MapsTo G (ball 0 1) (ball 0 1) := hm.comp hmap
  have hG0 : G 0 = g p := by simp [G]
  have h1 : ∀ w ∈ ball p (r / 2), dist (g w) (g p) ≤ 2 * (1 - ‖g p‖) := fun w hw => by
    have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
    have hz : ‖(w - p) / r‖ ≤ 1 / 2 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, div_le_iff₀ hr, ← dist_eq_norm]
      linarith [mem_ball.1 hw]
    have h := osc hG hGm hz
    have e : G ((w - p) / r) = g w := by simp only [G]; congr 1; field_simp; ring
    rwa [e, hG0, ← dist_eq_norm] at h
  have h2 := Complex.norm_deriv_le_div_of_mapsTo_ball (f := g) (c := p) (R₁ := r / 2) (R₂ := 2 * (1 - ‖g p‖))
    (hd.mono (ball_subset_ball (by linarith))) (fun w hw => mem_closedBall.2 (h1 w hw)) (by linarith)
  refine h2.trans (le_of_eq ?_); field_simp; ring

/-- The part of the disk near `q`. -/
def cap (q : ℂ) (ε : ℝ) : Set ℂ := ball 0 1 ∩ ball q ε

/-- The data: a conformal map onto an open set which contains a cap, with its inverse on the cap. -/
structure CapMap (f g : ℂ → ℂ) (q : ℂ) (ε : ℝ) : Prop where
  pos : 0 < ε
  unit : ‖q‖ = 1
  diff : DifferentiableOn ℂ f (ball 0 1)
  maps : MapsTo f (ball 0 1) (ball 0 1)
  gdiff : DifferentiableOn ℂ g (cap q ε)
  gmaps : MapsTo g (cap q ε) (ball 0 1)
  right : ∀ p ∈ cap q ε, f (g p) = p
  left : ∀ z ∈ ball (0 : ℂ) 1, f z ∈ cap q ε → g (f z) = z

def lipC (r : ℝ) : ℝ := 16 / (1 - r)

theorem cap_mono {δ : ℝ} (h : δ ≤ ε) : cap q δ ⊆ cap q ε := inter_subset_inter_right _ (ball_subset_ball h)

theorem CapMap.deriv_le (H : CapMap f g q ε) {p : ℂ} (hp : p ∈ cap q (ε / 2)) : ‖deriv g p‖ ≤ lipC ‖f 0‖ := by
  have hp1 : ‖p‖ < 1 := by simpa using hp.1
  have hr : 0 < 1 - ‖p‖ := by linarith
  have h1 : 1 - ‖p‖ ≤ dist p q := by rw [dist_comm, dist_eq_norm, ← H.unit]; exact norm_sub_norm_le _ _
  have hsub : ball p (1 - ‖p‖) ⊆ cap q ε := fun w hw => by
    have hw' := mem_ball.1 hw
    refine ⟨?_, ?_⟩
    · rw [mem_ball, dist_zero_right]
      have := norm_le_norm_add_norm_sub' w p
      rw [← dist_eq_norm] at this; linarith
    · have := mem_ball.1 hp.2
      exact mem_ball.2 ((dist_triangle w p q).trans_lt (by linarith))
  have h2 := deriv_bd hr (H.gdiff.mono hsub) (H.gmaps.mono_left hsub)
  have hpc : p ∈ cap q ε := cap_mono (by linarith [H.pos]) hp
  have hg : ‖g p‖ < 1 := by simpa using H.gmaps hpc
  have h3 := one_sub_le H.diff H.maps hg
  rw [H.right p hpc] at h3
  have h0 : 0 < 1 - ‖f 0‖ := by have : ‖f 0‖ < 1 := by simpa using H.maps (mem_ball_self one_pos)
                                linarith
  refine h2.trans ?_
  unfold lipC
  rw [div_le_div_iff₀ hr h0]; nlinarith

theorem cap_convex (q : ℂ) (ε : ℝ) : Convex ℝ (cap q ε) := (convex_ball _ _).inter (convex_ball _ _)
theorem cap_open (q : ℂ) (ε : ℝ) : IsOpen (cap q ε) := isOpen_ball.inter isOpen_ball

theorem CapMap.lip (H : CapMap f g q ε) {p p' : ℂ} (hp : p ∈ cap q (ε / 2)) (hp' : p' ∈ cap q (ε / 2)) :
    ‖g p' - g p‖ ≤ lipC ‖f 0‖ * ‖p' - p‖ :=
  (cap_convex q (ε / 2)).norm_image_sub_le_of_norm_deriv_le
    (fun _ hx => (H.gdiff.mono (cap_mono (by linarith [H.pos]))).differentiableAt ((cap_open _ _).mem_nhds hx)) (fun _ hx => H.deriv_le hx) hp hp'

end CriticalFK.P104
