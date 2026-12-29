import CriticalFK.ST2Sobolev
import IGBlueprint.Lib.SphereRiemann

noncomputable section
open Set Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P10
open ST2 IGBlueprint.Lib.SphereTopology IGBlueprint.Lib.SphereRiemann

def frac (a b c d : ℂ) (p : Sphere) : Sphere :=
  p.elim (if c = 0 then pole else pt (a / c))
    (fun z => if c * z + d = 0 then pole else pt ((a * z + b) / (c * z + d)))

@[simp] theorem frac_pt (a b c d z : ℂ) :
    frac a b c d (pt z) =
      if c * z + d = 0 then pole else pt ((a * z + b) / (c * z + d)) := rfl

@[simp] theorem frac_pole (a b c d : ℂ) :
    frac a b c d pole = if c = 0 then pole else pt (a / c) := rfl

theorem exists_frac (a b c d : ℂ) (hd : a * d - b * c ≠ 0) :
    ∃ f : Sphere ≃ₜ Sphere, ∀ p, f p = frac a b c d p := by
  by_cases hc : c = 0
  · subst c
    have ha : a ≠ 0 := by intro h; simp [h] at hd
    have hdd : d ≠ 0 := by intro h; simp [h] at hd
    let f : Sphere ≃ₜ Sphere := ((Homeomorph.mulLeft₀ (a / d) (div_ne_zero ha hdd)).onePointCongr).trans
      (shiftH (b / d))
    refine ⟨f, ?_⟩
    intro p
    induction p using OnePoint.rec with
    | infty => simp [f, frac, shiftH, pole]
    | coe z =>
      change pt (a / d * z + b / d) = frac a b 0 d (pt z)
      rw [frac_pt]
      simp only [zero_mul, zero_add, ite_eq_right hdd]
      congr 1
      field_simp
  · have hk : -(a * d - b * c) / c ^ 2 ≠ 0 :=
      div_ne_zero (neg_ne_zero.mpr hd) (pow_ne_zero _ hc)
    let f : Sphere ≃ₜ Sphere := (toPole (-(d / c))).trans
      (((Homeomorph.mulLeft₀ _ hk).onePointCongr).trans (shiftH (a / c)))
    refine ⟨f, ?_⟩
    intro p
    induction p using OnePoint.rec with
    | infty =>
      change shiftH (a / c) ((Homeomorph.mulLeft₀ _ hk).onePointCongr
        (toPole (-(d / c)) pole)) = _
      rw [toPole_pole]
      change pt (_ * 0 + _) = _
      simp [frac, pole, hc]
    | coe z =>
      change shiftH (a / c) ((Homeomorph.mulLeft₀ _ hk).onePointCongr
        (toPole (-(d / c)) (pt z))) = _
      by_cases hz : c * z + d = 0
      · have he : z = -(d / c) := by apply (eq_neg_iff_add_eq_zero).mpr; field_simp; linear_combination hz
        subst z
        rw [toPole_self]
        change pole = frac a b c d (pt (-(d / c)))
        rw [frac_pt, ite_eq_left hz]
      · have hz' : z - -(d / c) ≠ 0 := by
          intro h
          apply hz
          have he : z = -(d / c) := sub_eq_zero.mp h
          rw [he]
          field_simp
          ring
        rw [toPole_apply_pt, invert_pt_of_ne hz']
        change pt (-(a * d - b * c) / c ^ 2 * (z - -(d / c))⁻¹ + a / c) = frac a b c d (pt z)
        rw [frac_pt, ite_eq_right hz]
        congr 1
        have he : z - -(d / c) = (c * z + d) / c := by field_simp; ring
        rw [he, inv_div]
        field_simp
        ring

theorem triple_coefficients (x y z : Sphere) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∃ a b c d : ℂ, a * d - b * c ≠ 0 ∧
      frac a b c d (pt 0) = x ∧ frac a b c d (pt 1) = y ∧ frac a b c d pole = z := by
  induction x using OnePoint.rec with
  | infty =>
    induction y using OnePoint.rec with
    | infty => exact (hxy rfl).elim
    | coe y =>
      induction z using OnePoint.rec with
      | infty => exact (hxz rfl).elim
      | coe z =>
        have hyz' : y ≠ z := fun h => hyz (congrArg pt h)
        refine ⟨z, y - z, 1, 0, ?_, ?_, ?_, ?_⟩
        · simpa using sub_ne_zero.mpr hyz'.symm
        · simp [pt, pole, frac]
        · simp [pt, pole, frac, add_sub_cancel]
        · simp [pt, pole, frac]
  | coe x =>
    induction y using OnePoint.rec with
    | infty =>
      induction z using OnePoint.rec with
      | infty => exact (hyz rfl).elim
      | coe z =>
        have hxz' : x ≠ z := fun h => hxz (congrArg pt h)
        refine ⟨z, -x, 1, -1, ?_, ?_, ?_, ?_⟩
        · simpa [sub_eq_add_neg, add_comm] using sub_ne_zero.mpr hxz'
        · simp [pt, pole, frac]
        · simp [pt, pole, frac]
        · simp [pt, pole, frac]
    | coe y =>
      have hxy' : x ≠ y := fun h => hxy (congrArg pt h)
      induction z using OnePoint.rec with
      | infty =>
        refine ⟨y - x, x, 0, 1, ?_, ?_, ?_, ?_⟩
        · simpa using sub_ne_zero.mpr hxy'.symm
        · simp [pt, pole, frac]
        · simp [pt, pole, frac]
        · simp [pt, pole, frac]
      | coe z =>
        have hxz' : x ≠ z := fun h => hxz (congrArg pt h)
        have hyz' : y ≠ z := fun h => hyz (congrArg pt h)
        have hyx : y - x ≠ 0 := sub_ne_zero.mpr hxy'.symm
        have hzy : z - y ≠ 0 := sub_ne_zero.mpr hyz'.symm
        have hzx : z - x ≠ 0 := sub_ne_zero.mpr hxz'.symm
        refine ⟨z * (y - x), x * (z - y), y - x, z - y, ?_, ?_, ?_, ?_⟩
        · have he : z * (y - x) * (z - y) - x * (z - y) * (y - x) =
              (y - x) * (z - y) * (z - x) := by ring
          rw [he]
          exact mul_ne_zero (mul_ne_zero hyx hzy) hzx
        · simp [frac, pt, pole, hzy]
        · have he : y - x + (z - y) = z - x := by ring
          simp only [frac_pt, mul_one, he, ite_eq_right hzx]
          congr 1
          apply (div_eq_iff hzx).mpr
          ring
        · simp [frac, pt, pole, hyx]

def homogeneous (u v : ℂ) : Sphere := if v = 0 then pole else pt (u / v)

theorem homogeneous_eq_iff {u v u' v' : ℂ} (h : u ≠ 0 ∨ v ≠ 0)
    (h' : u' ≠ 0 ∨ v' ≠ 0) : homogeneous u v = homogeneous u' v' ↔ u * v' = u' * v := by
  by_cases hv : v = 0 <;> by_cases hv' : v' = 0
  · simp [homogeneous, hv, hv']
  · have hu : u ≠ 0 := h.resolve_right (not_not.mpr hv)
    simp [homogeneous, hv, hv', hu, pt, pole]
  · have hu' : u' ≠ 0 := h'.resolve_right (not_not.mpr hv')
    simp [homogeneous, hv, hv', hu', pt, pole]
  · simp [homogeneous, hv, hv', pt, div_eq_div_iff hv hv']

theorem det_pair (a b c d : ℂ) (h : a * d - b * c ≠ 0) (z : ℂ) :
    a * z + b ≠ 0 ∨ c * z + d ≠ 0 := by
  by_contra he
  push Not at he
  apply h
  linear_combination a * he.2 - c * he.1

theorem det_column (a b c d : ℂ) (h : a * d - b * c ≠ 0) : a ≠ 0 ∨ c ≠ 0 := by
  by_contra he
  push Not at he
  simp [he.1, he.2] at h

theorem frac_ext {a b c d a' b' c' d' : ℂ}
    (hd : a * d - b * c ≠ 0) (hd' : a' * d' - b' * c' ≠ 0)
    (h0 : frac a b c d (pt 0) = frac a' b' c' d' (pt 0))
    (h1 : frac a b c d (pt 1) = frac a' b' c' d' (pt 1))
    (hi : frac a b c d pole = frac a' b' c' d' pole) :
    frac a b c d = frac a' b' c' d' := by
  have hInf : a * c' = a' * c :=
    (homogeneous_eq_iff (det_column a b c d hd) (det_column a' b' c' d' hd')).mp hi
  have hz : b * d' = b' * d := by
    have hh := (homogeneous_eq_iff (det_pair a b c d hd 0) (det_pair a' b' c' d' hd' 0)).mp h0
    simpa using hh
  have ho : (a + b) * (c' + d') = (a' + b') * (c + d) := by
    have hh := (homogeneous_eq_iff (det_pair a b c d hd 1) (det_pair a' b' c' d' hd' 1)).mp h1
    simpa using hh
  funext p
  induction p using OnePoint.rec with
  | infty => exact hi
  | coe z =>
    apply (homogeneous_eq_iff (det_pair a b c d hd z) (det_pair a' b' c' d' hd' z)).mpr
    linear_combination (z ^ 2 - z) * hInf + z * ho + (1 - z) * hz

end CriticalFK.P10
