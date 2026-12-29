import CriticalFK.P25JoMb
import CriticalFK.P431Geom

/-! P25, Jordan cells: the probability to touch an arc is monotone in the angle under which one sees
the arc. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open IGBlueprint.Lib
open IGBlueprint.Lib.N16_1Fin (Mob mob_translate translate_pt translate_pole translate_cancel)
open SupercriticalConformalCovariance (IsConformalBijection)
open scoped ENNReal Classical
namespace CriticalFK.P25
open S10

/-- The part of the boundary on the side `s` from the distance `t` on, with the point infinity. -/
def bh (s : Side) (t : ℝ) : Set Sph := insert pole (realPt '' {x | t ≤ s.sign * x})

theorem bh_right : bh .right 1 = P431.behindR := by
  unfold bh P431.behindR
  congr 2; ext x
  show (1 : ℝ) ≤ 1 * x ↔ 1 ≤ x
  rw [one_mul]

theorem bh_left : bh .left 1 = P431.behindL := by
  unfold bh P431.behindL
  congr 2; ext x
  show (1 : ℝ) ≤ -1 * x ↔ x ≤ -1
  constructor <;> intro h <;> linarith

theorem bh_closed (s : Side) (t : ℝ) : IsClosed (bh s t) :=
  P431.isClosed_ray (isClosed_le continuous_const (continuous_const.mul continuous_id))

theorem bh_anti {s : Side} {t t' : ℝ} (h : t ≤ t') : bh s t' ⊆ bh s t :=
  insert_subset_insert (image_mono fun _ hx => h.trans hx)

theorem mem_bh {s : Side} {t x : ℝ} : realPt x ∈ bh s t ↔ t ≤ s.sign * x := by
  constructor
  · rintro (h | ⟨y, hy, h⟩)
    · exact absurd h (P431.realPt_ne_pole x)
    · rw [← P431.realPt_inj h]; exact hy
  · exact fun h => mem_insert_of_mem _ ⟨x, h, rfl⟩

theorem pole_bh (s : Side) (t : ℝ) : pole ∈ bh s t := mem_insert _ _

theorem sign_sq (s : Side) : s.sign * s.sign = 1 := by cases s <;> simp [Side.sign]

theorem trans_real (a x : ℝ) : IGBlueprint.translate a (realPt x) = realPt (x + a) := by
  show IGBlueprint.translate a (IGBlueprint.pt x) = _
  rw [translate_pt, realPt]; push_cast; rfl

theorem trans_bh (s : Side) (t d : ℝ) : IGBlueprint.translate ((-(s.sign * d) : ℝ) : ℂ) '' bh s (t + d) = bh s t := by
  have hq := sign_sq s
  unfold bh
  rw [image_insert_eq, image_image, translate_pole]
  congr 1
  ext q
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx : t + d ≤ s.sign * x := hx
    exact ⟨x + -(s.sign * d), by
      show t ≤ s.sign * (x + -(s.sign * d))
      have : s.sign * (x + -(s.sign * d)) = s.sign * x - d := by linear_combination (-d) * hq
      linarith, (trans_real _ _).symm⟩
  · rintro ⟨x, hx, rfl⟩
    have hx : t ≤ s.sign * x := hx
    refine ⟨x + s.sign * d, by
      show t + d ≤ s.sign * (x + s.sign * d)
      have : s.sign * (x + s.sign * d) = s.sign * x + d := by linear_combination d * hq
      linarith, ?_⟩
    show IGBlueprint.translate _ (realPt _) = _
    rw [trans_real]; congr 1; ring

theorem dil_real (r : ℝ) (z : ℂ) : dilation r (IGBlueprint.pt z) = IGBlueprint.pt (r * z) := N16_1Fin.dilation_pt' r z

theorem dil_half {r : ℝ} (hr : 0 < r) : MapsTo (dilation r) half half := by
  rintro _ ⟨z, hz, rfl⟩
  have hz' : 0 < z.im := hz
  rw [dil_real]
  refine ⟨_, ?_, rfl⟩
  show 0 < ((r : ℂ) * z).im
  rw [Complex.im_ofReal_mul]; positivity

theorem mob_dil {r : ℝ} (hr : 0 < r) : Mob (dilation r) := by
  have e1 := fun x => N16_1Fin.dilation_cancel hr.ne' x
  have e2 : ∀ x, dilation r⁻¹ (dilation r x) = x := fun x => by
    have := N16_1Fin.dilation_cancel (inv_ne_zero hr.ne') x
    rwa [inv_inv] at this
  have hinj : Function.Injective (dilation r) := fun x y h => by rw [← e2 x, ← e2 y, h]
  refine ⟨N17_2Rev.continuous_dilation hr, ⟨hinj, fun x => ⟨_, e1 x⟩⟩,
    ⟨dil_half hr, hinj.injOn, fun y hy => ⟨_, dil_half (inv_pos.2 hr) hy, e1 y⟩⟩, fun z hz => ?_⟩
  exact (differentiableAt_id.const_mul (r : ℂ)).congr_of_eventuallyEq (Eventually.of_forall fun w => rfl)

theorem dil_bh {s : Side} {r : ℝ} (hr : 0 < r) : dilation r '' bh s 0 = bh s 0 := by
  unfold bh
  rw [image_insert_eq, image_image]
  congr 1
  ext q
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx : 0 ≤ s.sign * x := hx
    refine ⟨r * x, by show 0 ≤ s.sign * (r * x); have := mul_nonneg hr.le hx; linarith [mul_left_comm r s.sign x], ?_⟩
    show IGBlueprint.pt _ = dilation r (IGBlueprint.pt _)
    rw [N16_1Fin.dilation_pt']; push_cast; rfl
  · rintro ⟨x, hx, rfl⟩
    have hx : 0 ≤ s.sign * x := hx
    refine ⟨r⁻¹ * x, by
      show 0 ≤ s.sign * (r⁻¹ * x)
      have := mul_nonneg (inv_pos.2 hr).le hx
      linarith [mul_left_comm r⁻¹ s.sign x], ?_⟩
    show dilation r (IGBlueprint.pt _) = IGBlueprint.pt _
    rw [N16_1Fin.dilation_pt']
    congr 1; push_cast
    have : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    field_simp

/-- Points of the same height: the larger angle is more to the left. -/
theorem re_of_arg {a b : ℂ} (ha : a ∈ H) (hb : b ∈ H) (him : a.im = b.im) (h : a.arg ≤ b.arg) : b.re ≤ a.re := by
  have ha' : 0 < a.im := ha
  have hb' : 0 < b.im := hb
  have a1 := Complex.norm_mul_cos_arg a
  have a2 := Complex.norm_mul_sin_arg a
  have b1 := Complex.norm_mul_cos_arg b
  have b2 := Complex.norm_mul_sin_arg b
  have h1 : 0 ≤ Real.sin (b.arg - a.arg) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
    (by linarith [Complex.arg_le_pi b, Complex.arg_nonneg_iff.2 ha'.le])
  have h2 : 0 ≤ ‖a‖ * ‖b‖ * Real.sin (b.arg - a.arg) := by positivity
  rw [Real.sin_sub] at h2
  have h3 : ‖a‖ * ‖b‖ * (Real.sin b.arg * Real.cos a.arg - Real.cos b.arg * Real.sin a.arg) =
      b.im * a.re - b.re * a.im := by rw [← a1, ← a2, ← b1, ← b2]; ring
  rw [h3, him] at h2
  have h4 : 0 ≤ b.im * (a.re - b.re) := by linarith
  nlinarith [nonneg_of_mul_nonneg_right h4 hb']

section
variable {φ : ℂ → ℂ} {U : Window} (hφ : IsConformalBijection φ (points hWin) (points U))
  {p : Pm} (h0 : p.ht 0 = 0) (hU : BoundedDisk U)
include hφ h0 hU

theorem uT_shift (s : Side) (t : ℝ) {w : ℂ} (hw : w ∈ H) :
    uT p (bh s 0) (w - ((s.sign * t : ℝ) : ℂ)) = uT p (bh s t) w := by
  have h := uT_mob hφ h0 hU (mob_translate (-(s.sign * t))) (bh_closed s t) hw
  have e := trans_bh s 0 t
  rw [zero_add] at e
  rw [e] at h
  rw [← h]; congr 1
  show w - _ = w + _
  push_cast; ring

theorem uT_dil {s : Side} {r : ℝ} (hr : 0 < r) {w : ℂ} (hw : w ∈ H) :
    uT p (bh s 0) (r * w) = uT p (bh s 0) w := by
  have h := uT_mob hφ h0 hU (mob_dil hr) (bh_closed s 0) hw
  rw [dil_bh hr] at h; exact h

/-- **Monotonicity in the angle**, for the arc from zero to infinity. -/
theorem uT_arg {s : Side} {a b : ℂ} (ha : a ∈ H) (hb : b ∈ H)
    (h : (s = .left → a.arg ≤ b.arg) ∧ (s = .right → b.arg ≤ a.arg)) :
    uT p (bh s 0) a ≤ uT p (bh s 0) b := by
  have ha' : 0 < a.im := ha
  have hb' : 0 < b.im := hb
  set r := b.im / a.im with hr
  have hr0 : 0 < r := div_pos hb' ha'
  have hc : (r : ℂ) * a ∈ H := by
    show 0 < ((r : ℂ) * a).im
    rw [Complex.im_ofReal_mul]; positivity
  have him : ((r : ℂ) * a).im = b.im := by
    rw [Complex.im_ofReal_mul, hr]; field_simp
  have harg : ((r : ℂ) * a).arg = a.arg := Complex.arg_real_mul a hr0
  rw [← uT_dil hφ h0 hU hr0 ha]
  set d : ℝ := s.sign * (((r : ℂ) * a).re - b.re) * -1 with hd
  have hd0 : 0 ≤ d := by
    rcases s with _ | _
    · have := re_of_arg hc hb him (by rw [harg]; exact h.1 rfl)
      simp only [Side.sign] at hd; linarith
    · have := re_of_arg hb hc him.symm (by rw [harg]; exact h.2 rfl)
      simp only [Side.sign] at hd; linarith
  have e : (r : ℂ) * a = b - ((s.sign * d : ℝ) : ℂ) := by
    have hq := sign_sq s
    have e1 : s.sign * d = -(((r : ℂ) * a).re - b.re) := by
      rw [hd]; linear_combination (-(((r : ℂ) * a).re - b.re)) * hq
    rw [e1]
    apply Complex.ext
    · simp
    · simp [him]
  rw [e, uT_shift hφ h0 hU s d hb]
  exact uT_mono p (bh_anti hd0) _

/-- **Monotonicity in the angle.** -/
theorem uT_le {s : Side} {t t' : ℝ} {a b : ℂ} (ha : a ∈ H) (hb : b ∈ H)
    (h : (s = .left → (a - ((s.sign * t : ℝ) : ℂ)).arg ≤ (b - ((s.sign * t' : ℝ) : ℂ)).arg) ∧
      (s = .right → (b - ((s.sign * t' : ℝ) : ℂ)).arg ≤ (a - ((s.sign * t : ℝ) : ℂ)).arg)) :
    uT p (bh s t) a ≤ uT p (bh s t') b := by
  have hsub : ∀ {z : ℂ} (x : ℝ), z ∈ H → z - (x : ℂ) ∈ H := fun {z} x hz => by
    have hz' : 0 < z.im := hz
    show 0 < (z - (x : ℂ)).im
    simpa using hz'
  rw [← uT_shift hφ h0 hU s t ha, ← uT_shift hφ h0 hU s t' hb]
  exact uT_arg hφ h0 hU (hsub _ ha) (hsub _ hb) h

end
end CriticalFK.P25
