import CriticalFK.P481Core
import CriticalFK.P495MobiusOrientation
import CriticalFK.P1387Circle

/-! P1729: a homeomorphism of the sphere which carries a curve in the unit circle to another curve with the same turn, and keeps a point inside and
a point outside, is homotopic to the identity. -/
noncomputable section
open Set Topology Metric Filter
open scoped Classical unitInterval
namespace CriticalFK.P1729
open P481 P192

theorem logOn_slit {f : ℂ → ℂ} {S : Set ℂ} (hf : ContinuousOn f S) (h : ∀ z ∈ S, ‖f z - 1‖ < 1) : LogOn f S := by
  have hs : ∀ z ∈ S, f z ∈ Complex.slitPlane := fun z hz => by
    have : f z = 1 + (f z - 1) := by ring
    rw [this]; exact Complex.mem_slitPlane_of_norm_lt_one (h z hz)
  exact ⟨fun z => Complex.log (f z), hf.clog hs, fun z hz => Complex.exp_log (Complex.slitPlane_ne_zero (hs z hz))⟩

/-- A Möbius map with a given zero inside and a given pole outside of the unit disc. -/
theorem exists_mobius {a : ℂ} (ha : ‖a‖ < 1) {b : Sph} (hb : b ∉ disc) : ∃ (T : Sph ≃ₜ Sph) (β : ℂ), ‖β‖ < 1 ∧
    P495.PositiveSphere T ∧ T (OnePoint.some a) = OnePoint.some 0 ∧ T b = OnePoint.infty ∧
    ∀ u : ℂ, ‖u‖ = 1 → T (OnePoint.some u) = OnePoint.some ((u - a) / (1 - β * u)) := by
  obtain ⟨β, hβ, hb'⟩ : ∃ β : ℂ, ‖β‖ < 1 ∧ ((β = 0 ∧ b = OnePoint.infty) ∨ (β ≠ 0 ∧ b = OnePoint.some β⁻¹)) := by
    induction b using OnePoint.rec with
    | infty => exact ⟨0, by simp, Or.inl ⟨rfl, rfl⟩⟩
    | coe w =>
      rw [some_disc, not_le] at hb
      have h0 : w ≠ 0 := fun h => by rw [h, norm_zero] at hb; linarith
      exact ⟨w⁻¹, by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hb, Or.inr ⟨inv_ne_zero h0, by rw [inv_inv]⟩⟩
  have hne : ∀ u : ℂ, ‖u‖ ≤ 1 → 1 - β * u ≠ 0 := fun u hu h => by
    have h1 : ‖β * u‖ = 1 := by rw [← sub_eq_zero.1 h, norm_one]
    rw [norm_mul] at h1
    nlinarith [norm_nonneg β, norm_nonneg u]
  have hdet : (1 : ℂ) * 1 - (-a) * (-β) ≠ 0 := by
    have := hne a ha.le
    intro h; apply this; rw [← h]; ring
  let M : ST3.Mobius := ⟨1, -a, -β, 1, hdet⟩
  have hs := P38.mobiusHomeomorph_spec M
  have hu : ∀ u : ℂ, ‖u‖ ≤ 1 → P38.mobiusHomeomorph M (OnePoint.some u) = OnePoint.some ((u - a) / (1 - β * u)) := fun u hu => by
    rw [hs]
    have h1 : -β * u + 1 ≠ 0 := by have := hne u hu; intro h; apply this; rw [← h]; ring
    change (if -β * u + 1 = 0 then OnePoint.infty else OnePoint.some ((1 * u + -a) / (-β * u + 1))) = _
    rw [ite_eq_right h1]; congr 2
    · ring
    · ring
  refine ⟨P38.mobiusHomeomorph M, β, hβ, P495.mobius_positive ⟨1, -a, -β, 1, hdet, hs⟩, ?_, ?_, fun u h => hu u h.le⟩
  · rw [hu a ha.le, sub_self, zero_div]
  · rw [hs]
    rcases hb' with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
    · change (if -β = 0 then OnePoint.infty else OnePoint.some (1 / -β)) = _
      rw [ite_eq_left (by rw [h1, neg_zero])]
    · change (if -β * β⁻¹ + 1 = 0 then OnePoint.infty else OnePoint.some _) = _
      rw [ite_eq_left (by field_simp; ring)]

/-- **The criterion.** `R` runs in the unit circle and turns once (clockwise), and so does its image `V` around 0. -/
theorem positive_of_turn (K : Sph ≃ₜ Sph) {a : ℂ} (ha : ‖a‖ < 1) {b : Sph} (hb : b ∉ disc) (h0 : K (OnePoint.some a) = OnePoint.some 0)
    (h1 : K b = OnePoint.infty) {R V : ℂ → ℂ} (hR : ContinuousOn R (sphere (0:ℂ) 1)) (hRn : ∀ z ∈ sphere (0:ℂ) 1, ‖R z‖ = 1)
    (hV : ∀ z ∈ sphere (0:ℂ) 1, K (OnePoint.some (R z)) = OnePoint.some (V z))
    (lR : LogOn (fun z => R z * z) (sphere (0:ℂ) 1)) (lV : LogOn (fun z => V z * z) (sphere (0:ℂ) 1)) : P495.PositiveSphere K := by
  obtain ⟨T, β, hβ, hT, Ta, Tb, Tu⟩ := exists_mobius ha hb
  refine ContinuousMap.Homotopic.trans hT ?_
  have hne : ∀ z ∈ sphere (0:ℂ) 1, 1 - β * R z ≠ 0 ∧ R z - a ≠ 0 ∧ R z ≠ 0 := fun z hz => by
    have h2 := hRn z hz
    refine ⟨fun h => ?_, fun h => ?_, fun h => by rw [h, norm_zero] at h2; exact zero_ne_one h2⟩
    · have h1 : ‖β * R z‖ = 1 := by rw [← sub_eq_zero.1 h, norm_one]
      rw [norm_mul, h2, mul_one] at h1; linarith
    · rw [sub_eq_zero.1 h] at h2; linarith
  let F : ℂ → ℂ := fun z => (R z - a) / (1 - β * R z)
  have hFc : ContinuousOn F (sphere (0:ℂ) 1) :=
    (hR.sub continuousOn_const).div (continuousOn_const.sub (continuousOn_const.mul hR)) fun z hz => (hne z hz).1
  have hF0 : ∀ z ∈ sphere (0:ℂ) 1, F z ≠ 0 := fun z hz => div_ne_zero (hne z hz).2.1 (hne z hz).1
  -- F turns like R
  have l1 : LogOn (fun z => 1 - a / R z) (sphere (0:ℂ) 1) :=
    logOn_slit (continuousOn_const.sub (continuousOn_const.div hR fun z hz => (hne z hz).2.2)) fun z hz => by
      rw [sub_sub_cancel_left, norm_neg, norm_div, hRn z hz, div_one]; exact ha
  have l2 : LogOn (fun z => 1 - β * R z) (sphere (0:ℂ) 1) :=
    logOn_slit (continuousOn_const.sub (continuousOn_const.mul hR)) fun z hz => by
      rw [sub_sub_cancel_left, norm_neg, norm_mul, hRn z hz, mul_one]; exact hβ
  have lF : LogOn (fun z => F z * z) (sphere (0:ℂ) 1) := ((lR.mul l1).mul l2.inv).congr fun z hz => by
    obtain ⟨-, -, h3⟩ := hne z hz
    simp only [F]; field_simp
  -- the quotient
  let q : ℂ → ℂ := fun w => planeValue (K (T.symm (OnePoint.some w))) / w
  have q1 : ∀ w : ℂ, K (T.symm (OnePoint.some w)) ≠ OnePoint.infty := fun w e => by
    have h2 := K.injective (e.trans h1.symm)
    rw [Homeomorph.symm_apply_eq, Tb] at h2
    exact OnePoint.coe_ne_infty w h2
  have q2 : ∀ w ≠ 0, q w ≠ 0 := fun w hw e => by
    rcases div_eq_zero_iff.1 e with e | e
    · have h2 := coe_planeValue (q1 w)
      rw [e, ← h0] at h2
      have h3 := K.injective h2.symm
      rw [Homeomorph.symm_apply_eq, Ta] at h3
      exact hw (OnePoint.coe_injective h3)
    · exact hw e
  have q3 : ContinuousOn q {0}ᶜ := fun w hw => by
    refine (ContinuousAt.div ?_ continuousAt_id hw).continuousWithinAt
    exact ContinuousAt.comp (f := fun w : ℂ => K (T.symm (OnePoint.some w))) (planeValue_continuousAt (q1 w))
      (K.continuous.comp (T.symm.continuous.comp OnePoint.continuous_coe)).continuousAt
  obtain ⟨m, L, hL, hLq⟩ := punctured q3 q2
  have hD : LogOn (fun z => q (F z) * F z ^ m) (sphere (0:ℂ) 1) :=
    ⟨fun z => L (F z), hL.comp hFc fun z hz => hF0 z hz, fun z hz => hLq _ (hF0 z hz)⟩
  have hE := ((hD.mul (lV.mul lF.inv).inv).mul (lF.zpow m).inv).congr (g := fun z => z ^ (-m)) fun z hz => by
    have hz0 : z ≠ 0 := fun h => by simp [h] at hz
    have e1 := hF0 z hz
    have e3 : q (F z) = V z / F z := by
      simp only [q]
      have : T.symm (OnePoint.some (F z)) = OnePoint.some (R z) := by rw [Homeomorph.symm_apply_eq, Tu _ (hRn z hz)]
      rw [this, hV z hz]; rfl
    have e4 : V z ≠ 0 := fun h => q2 _ e1 (by rw [e3, h, zero_div])
    rw [e3, zpow_neg, mul_zpow]
    have := zpow_ne_zero m e1
    have := zpow_ne_zero m hz0
    field_simp
  have hm : m = 0 := neg_eq_zero.1 (exponent_zero hE)
  refine homotopic_of_log T K Tb h1 Ta h0 hL fun z hz => ?_
  have h2 : Complex.exp (L z) = q z * z ^ m := hLq z hz
  rw [hm, zpow_zero, mul_one] at h2
  rw [h2, mul_div_cancel₀ _ hz, coe_planeValue (q1 z)]

/-- A continuous injection of the unit circle into itself turns once, in one of the two directions. -/
theorem circle_turn {R : ℂ → ℂ} (hR : ContinuousOn R (sphere (0:ℂ) 1)) (hRn : ∀ z ∈ sphere (0:ℂ) 1, ‖R z‖ = 1)
    (hi : InjOn R (sphere (0:ℂ) 1)) : LogOn (fun z => R z * z) (sphere (0:ℂ) 1) ∨
      LogOn (fun z => (starRingEnd ℂ) (R z) * z) (sphere (0:ℂ) 1) := by
  have hs : ∀ u : Circle, (u : ℂ) ∈ sphere (0:ℂ) 1 := fun u => by simp
  let c : ℝ → Circle := fun x => ⟨R (Circle.exp x), mem_sphere_zero_iff_norm.2 (hRn _ (hs _))⟩
  have hc : Continuous c := by
    refine Continuous.subtype_mk ?_ _
    exact hR.comp_continuous (continuous_subtype_val.comp Circle.exp.continuous) fun x => hs _
  obtain ⟨l, s1, s2, s3⟩ := P1387.exists_lift hc fun x y => by
    constructor
    · intro h; exact Subtype.ext (hi (hs _) (hs _) (congrArg Subtype.val h))
    · intro h; exact Subtype.ext (congrArg (fun u : Circle => R u) h)
  have s4 : ∀ x, R (Circle.exp x) = Complex.exp ((l x : ℂ) * Complex.I) := fun x => by
    have := congrArg Subtype.val (s2 x)
    rw [← Circle.coe_exp]; exact this.symm
  have key : ∀ τ : ℝ, ((1:ℂ) * Complex.exp (-(2 * Real.pi * τ : ℝ) * Complex.I)) = Circle.exp (-(2 * Real.pi * τ)) := fun τ => by
    rw [one_mul, Circle.coe_exp]; push_cast; rfl
  have hp : ∀ x, l (x - 2 * Real.pi) + 2 * Real.pi = l x ∨ l (x - 2 * Real.pi) - 2 * Real.pi = l x := fun x => by
    rcases s3 with ⟨-, h⟩ | ⟨-, h⟩
    · left; rw [← h, sub_add_cancel]
    · right; rw [← h, sub_add_cancel]
  rcases s3 with ⟨-, h⟩ | ⟨-, h⟩
  · right
    refine logOn_circle norm_one (u := fun τ => (-(l (-(2 * Real.pi * τ)) : ℂ) + (-(2 * Real.pi * τ) : ℝ)) * Complex.I) ?_ ?_ fun τ _ => ?_
    · exact Continuous.continuousOn (by fun_prop)
    · have := h (-(2 * Real.pi * 1))
      rw [show -(2 * Real.pi * 1) + 2 * Real.pi = -(2 * Real.pi * 0) by ring] at this
      simp only [this]; push_cast; ring
    · rw [key, s4, add_mul, Complex.exp_add, Circle.coe_exp, ← Complex.exp_conj]
      simp [Complex.conj_ofReal]
  · left
    refine logOn_circle norm_one (u := fun τ => ((l (-(2 * Real.pi * τ)) : ℂ) + (-(2 * Real.pi * τ) : ℝ)) * Complex.I) ?_ ?_ fun τ _ => ?_
    · exact Continuous.continuousOn (by fun_prop)
    · have := h (-(2 * Real.pi * 1))
      rw [show -(2 * Real.pi * 1) + 2 * Real.pi = -(2 * Real.pi * 0) by ring] at this
      simp only [this]; push_cast; ring
    · rw [key, s4, add_mul, Complex.exp_add, Circle.coe_exp]

end CriticalFK.P1729
#print axioms CriticalFK.P1729.positive_of_turn
#print axioms CriticalFK.P1729.circle_turn
