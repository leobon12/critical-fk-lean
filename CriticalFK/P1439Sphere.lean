import CriticalFK.P10Mobius
import CriticalFK.ST1LoopSpace

/-! P1439: a rotation of the sphere which takes a given point to zero; spherical balls
smaller than a half turn become Euclidean disks around zero. -/
noncomputable section
open Set Topology
namespace CriticalFK.P1439
open ST1

/-- Every point is turned to zero by a homeomorphism which keeps the distance to it. -/
theorem exists_turn (z : Sphere) : ∃ T : Sphere ≃ₜ Sphere,
    ∀ y, rho z y = rho sphereZero (T y) := by
  have key : ∀ (a b c d : ℂ), a * d - b * c ≠ 0 →
      (∀ y, rho z y = rho sphereZero (P10.frac a b c d y)) →
      ∃ T : Sphere ≃ₜ Sphere, ∀ y, rho z y = rho sphereZero (T y) := by
    intro a b c d hd h
    obtain ⟨T, hT⟩ := P10.exists_frac a b c d hd
    exact ⟨T, fun y => by rw [h y, hT y]⟩
  induction z using OnePoint.rec with
  | infty =>
    refine key 0 1 1 0 (by norm_num) fun y => ?_
    induction y using OnePoint.rec with
    | infty => simp [rho, P10.frac, sphereZero, IGBlueprint.pt]
    | coe w =>
      by_cases hw : w = 0
      · subst hw
        simp [rho, P10.frac, sphereZero, IGBlueprint.pole]
      · have h1 : P10.frac 0 1 1 0 (OnePoint.some w) = (OnePoint.some (1 / w) : Sphere) := by
          simp [P10.frac, hw, IGBlueprint.pt]
        have h2 : 0 < ‖w‖ := norm_pos_iff.2 hw
        change _ = rho _ (P10.frac 0 1 1 0 (OnePoint.some w))
        rw [h1]
        simp only [rho, sphereZero, OnePoint.elim_infty, OnePoint.elim_some]
        congr 2
        have h3 : Real.sqrt (1 + ‖1 / w‖ ^ 2) = Real.sqrt (1 + ‖w‖ ^ 2) / ‖w‖ := by
          rw [← Real.sqrt_sq h2.le, ← Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq h2.le]
          congr 1
          rw [norm_div, norm_one]; field_simp; ring
        rw [h3]
        have h4 : 0 < Real.sqrt (1 + ‖w‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
        simp
        field_simp
  | coe a =>
    have hd : (1 : ℂ) * 1 - (-a) * star a ≠ 0 := by
      have : (1 : ℂ) * 1 - (-a) * star a = ((1 + ‖a‖ ^ 2 : ℝ) : ℂ) := by
        have := Complex.mul_conj' a
        simp only [Complex.star_def]
        push_cast; rw [← this]; ring
      rw [this]
      exact_mod_cast (by positivity : (0 : ℝ) < 1 + ‖a‖ ^ 2).ne'
    refine key 1 (-a) (star a) 1 hd fun y => ?_
    have ga : 0 < Real.sqrt (1 + ‖a‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
    induction y using OnePoint.rec with
    | infty =>
      by_cases ha : a = 0
      · subst ha
        simp [rho, P10.frac, sphereZero, IGBlueprint.pole]
      · have h1 : P10.frac 1 (-a) (star a) 1 OnePoint.infty = (OnePoint.some (1 / star a) : Sphere) := by
          simp [P10.frac, ha, IGBlueprint.pt]
        have h2 : 0 < ‖a‖ := norm_pos_iff.2 ha
        change _ = rho _ (P10.frac 1 (-a) (star a) 1 OnePoint.infty)
        rw [h1]
        simp only [rho, sphereZero, OnePoint.elim_infty, OnePoint.elim_some]
        congr 2
        have h3 : Real.sqrt (1 + ‖1 / star a‖ ^ 2) = Real.sqrt (1 + ‖a‖ ^ 2) / ‖a‖ := by
          rw [← Real.sqrt_sq h2.le, ← Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq h2.le]
          congr 1
          rw [norm_div, norm_one, norm_star]; field_simp; ring
        rw [h3]
        simp
        field_simp
    | coe w =>
      have hid : ‖star a * w + 1‖ ^ 2 + ‖w - a‖ ^ 2 = (1 + ‖a‖ ^ 2) * (1 + ‖w‖ ^ 2) := by
        simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.star_def,
          Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.sub_re,
          Complex.sub_im, Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im]
        ring
      by_cases hw : star a * w + 1 = 0
      · have h1 : P10.frac 1 (-a) (star a) 1 (OnePoint.some w) = (OnePoint.infty : Sphere) := by
          simp only [P10.frac, OnePoint.elim_some, hw, ite_true]; rfl
        change _ = rho _ (P10.frac 1 (-a) (star a) 1 (OnePoint.some w))
        rw [h1]
        simp only [rho, sphereZero, OnePoint.elim_infty, OnePoint.elim_some]
        congr 2
        rw [hw] at hid
        have : ‖a - w‖ = Real.sqrt (1 + ‖a‖ ^ 2) * Real.sqrt (1 + ‖w‖ ^ 2) := by
          rw [← Real.sqrt_mul (by positivity), ← hid, norm_sub_rev]
          simp
        rw [this, div_self (by positivity)]
        simp
      · have h1 : P10.frac 1 (-a) (star a) 1 (OnePoint.some w) =
            (OnePoint.some ((w - a) / (star a * w + 1)) : Sphere) := by
          simp only [P10.frac, OnePoint.elim_some, hw, ite_false, one_mul, ← sub_eq_add_neg]; rfl
        change _ = rho _ (P10.frac 1 (-a) (star a) 1 (OnePoint.some w))
        rw [h1]
        have h2 : 0 < ‖star a * w + 1‖ := norm_pos_iff.2 hw
        simp only [rho, sphereZero, OnePoint.elim_some]
        congr 2
        have h3 : Real.sqrt (1 + ‖(w - a) / (star a * w + 1)‖ ^ 2) =
            Real.sqrt (1 + ‖a‖ ^ 2) * Real.sqrt (1 + ‖w‖ ^ 2) / ‖star a * w + 1‖ := by
          rw [← Real.sqrt_mul (by positivity), ← hid, norm_div]
          rw [← Real.sqrt_sq h2.le, ← Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq h2.le]
          congr 1
          generalize ‖star a * w + 1‖ = m at h2 ⊢
          field_simp
        have h4 : 0 < Real.sqrt (1 + ‖w‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
        rw [h3, zero_sub, norm_neg, norm_div, norm_sub_rev]
        have h5 : Real.sqrt (1 + ‖(0 : ℂ)‖ ^ 2) = 1 := by simp
        rw [h5]
        generalize ‖star a * w + 1‖ = m at h2 ⊢
        field_simp

theorem rho_zero_pt (w : ℂ) : rho sphereZero (OnePoint.some w) = 2 * Real.arctan ‖w‖ := by
  rw [Real.arctan_eq_arcsin]
  simp [rho, sphereZero]

theorem rho_zero_infty : rho sphereZero OnePoint.infty = Real.pi := by
  simp [rho, sphereZero]
  ring

/-- Spherical balls around zero are Euclidean disks. -/
theorem ball_zero {R : ℝ} (hR : 0 < R) (hR1 : R < Real.pi) (y : Sphere) :
    rho sphereZero y < R ↔ y ∈ (OnePoint.some : ℂ → Sphere) '' Metric.ball 0 (Real.tan (R / 2)) := by
  induction y using OnePoint.rec with
  | infty =>
    rw [rho_zero_infty]
    constructor
    · intro h; linarith
    · rintro ⟨w, -, hw⟩; exact (OnePoint.coe_ne_infty w hw).elim
  | coe w =>
    rw [rho_zero_pt]
    have h1 : ((OnePoint.some w : Sphere) ∈ (OnePoint.some : ℂ → Sphere) '' Metric.ball 0 (Real.tan (R / 2)))
        ↔ ‖w‖ < Real.tan (R / 2) := by
      rw [OnePoint.coe_injective.mem_set_image, mem_ball_zero_iff]
    refine Iff.trans ?_ h1.symm
    have h2 : Real.arctan (Real.tan (R / 2)) = R / 2 :=
      Real.arctan_tan (by linarith) (by linarith)
    rw [← Real.arctan_strictMono.lt_iff_lt (b := Real.tan (R / 2)), h2]
    constructor <;> intro h <;> linarith

theorem tan_pos' {R : ℝ} (hR : 0 < R) (hR1 : R < Real.pi) : 0 < Real.tan (R / 2) :=
  Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)

end CriticalFK.P1439
