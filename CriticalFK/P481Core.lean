import CriticalFK.P481Lift
import CriticalFK.P481Local
import CriticalFK.P481Homotopy
import CriticalFK.P481Label
import CriticalFK.S09DefsPlacements

/-! P481: a placement whose seam turns once clockwise along the clock of the ring is positive. -/
noncomputable section
open Set Topology Metric Filter
open scoped Classical unitInterval
namespace CriticalFK.P481
open ST1 S03 P84 P192

theorem coordinate_continuousAt {z : ST1.Sphere} (hz : z ≠ sphereZero) : ContinuousAt (sphereCoordinate true) z := by
  cases z using OnePoint.rec with
  | infty =>
    rw [Metric.continuousAt_iff']
    intro ε hε
    filter_upwards [large_nhds ε⁻¹] with p hp
    cases p using OnePoint.rec with
    | infty => rw [dist_self]; exact hε
    | coe w =>
      have h1 := hp w rfl
      have h2 : 0 < ‖w‖ := (inv_pos.2 hε).trans h1
      change dist (w⁻¹) 0 < ε
      rw [dist_zero_right, norm_inv]
      exact inv_lt_of_inv_lt₀ hε h1
  | coe w =>
    have hw : w ≠ 0 := fun h => hz (by rw [h]; rfl)
    exact OnePoint.continuousAt_coe.mpr (continuousAt_inv₀ hw)

theorem coordinate_ne {z : ST1.Sphere} (hz : z ≠ OnePoint.infty) (h0 : z ≠ sphereZero) :
    sphereCoordinate true z ≠ 0 ∧ z = OnePoint.some (sphereCoordinate true z)⁻¹ := by
  cases z using OnePoint.rec with
  | infty => exact (hz rfl).elim
  | coe w =>
    have hw : w ≠ 0 := fun h => h0 (by rw [h]; rfl)
    refine ⟨inv_ne_zero hw, ?_⟩
    change (OnePoint.some w : ST1.Sphere) = OnePoint.some (w⁻¹)⁻¹
    rw [inv_inv]

theorem LogOn.zpow {X : Type*} [TopologicalSpace X] {f : X → ℂ} {S : Set X} (hf : LogOn f S) (m : ℤ) :
    LogOn (fun x => f x ^ m) S := by
  obtain ⟨L, h1, h2⟩ := hf
  exact ⟨fun x => m * L x, continuousOn_const.mul h1, fun x hx => by rw [Complex.exp_int_mul, h2 x hx]⟩

/-- A function on the circle which follows labels turning once counterclockwise, read along a clockwise clock. -/
theorem logOn_labels {x c : ℂ} (hx : ‖x‖ = 1) (hc : ‖c‖ = 1) {l : ℝ → ℝ} (hl : Continuous l) (l0 : l 0 = 0) (l1 : l 1 = 1)
    {V : ℂ → ℂ} (hV : ContinuousOn V (sphere (0:ℂ) 1)) (h : ∀ τ ∈ Icc (0:ℝ) 1,
      ‖V (c * Complex.exp (-(2 * Real.pi * τ : ℝ) * Complex.I)) - S04.circleFrom x (l τ)‖ < 1) :
    LogOn (fun z => V z * z) (sphere (0:ℂ) 1) := by
  have hx0 : x ≠ 0 := fun h => by simp [h] at hx
  have hc0 : c ≠ 0 := fun h => by simp [h] at hc
  let w : ℝ → ℂ := fun τ => c * Complex.exp (-(2 * Real.pi * τ : ℝ) * Complex.I)
  let e : ℝ → ℂ := fun τ => x * Complex.exp ((2 * Real.pi * l τ : ℝ) * Complex.I)
  have he : ∀ τ, S04.circleFrom x (l τ) = e τ := fun τ => rfl
  have hen : ∀ τ, ‖e τ‖ = 1 := fun τ => by simp only [e]; rw [norm_mul, hx, Complex.norm_exp_ofReal_mul_I, one_mul]
  have he0 : ∀ τ, e τ ≠ 0 := fun τ => mul_ne_zero hx0 (Complex.exp_ne_zero _)
  have hec : Continuous e := by simp only [e]; fun_prop
  have hwc : Continuous w := by simp only [w]; fun_prop
  have hw : ∀ τ, w τ ∈ sphere (0:ℂ) 1 := fun τ => by
    rw [mem_sphere_zero_iff_norm]; simp only [w]
    rw [norm_mul, hc, one_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
  have hs : ∀ τ ∈ Icc (0:ℝ) 1, V (w τ) / e τ ∈ Complex.slitPlane := fun τ hτ => by
    have e1 : V (w τ) / e τ = 1 + (V (w τ) - e τ) / e τ := by field_simp [he0 τ]; ring
    rw [e1]
    apply Complex.mem_slitPlane_of_norm_lt_one
    rw [norm_div, hen, div_one]; exact h τ hτ
  have w01 : w 0 = w 1 := by
    simp only [w]; congr 1
    rw [show (-((2 * Real.pi * (1:ℝ) : ℝ) : ℂ) * Complex.I) = -(2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_neg, Complex.exp_two_pi_mul_I]
    simp
  have e01 : e 0 = e 1 := by
    simp only [e, l0, l1]; congr 1
    rw [show (((2 * Real.pi * (1:ℝ) : ℝ) : ℂ) * Complex.I) = 2 * Real.pi * Complex.I by push_cast; ring,
      Complex.exp_two_pi_mul_I]
    simp
  refine logOn_circle hc (u := fun τ => Complex.log x + (2 * Real.pi * l τ : ℝ) * Complex.I + Complex.log c +
    (-(2 * Real.pi * τ : ℝ) * Complex.I) + Complex.log (V (w τ) / e τ)) ?_ ?_ fun τ hτ => ?_
  · refine ContinuousOn.add (Continuous.continuousOn (by fun_prop)) (ContinuousOn.clog ?_ hs)
    exact (hV.comp hwc.continuousOn fun τ _ => hw τ).div hec.continuousOn fun τ _ => he0 τ
  · simp only [l0, l1, w01, e01]; push_cast; ring
  · simp only [Complex.exp_add, Complex.exp_log hx0, Complex.exp_log hc0]
    rw [Complex.exp_log (Complex.slitPlane_ne_zero (hs τ hτ))]
    change e τ * c * _ * (V (w τ) / e τ) = V (w τ) * w τ
    simp only [w]
    field_simp [he0 τ]

/-- **Core.** -/
theorem positive_core {n : ℕ+} {M : Decorated n} {k : ℕ} {D : Disk k} {g : TutteSide M ≃ RingDart D pointDisk}
    (h : IsCap M D g) {i₀ : Fin (k+0)} (hb : (tf h i₀ true).2 = false) (hk : 0 < k)
    (P : FlagSphere M.1.val ≃ₜ Sph)
    (hP : P (flagInclusion M.1.val (tf h i₀ true) (triangleCorner 2)) = OnePoint.infty)
    (hT : P '' interfaceTrace M.1.val M.2 (comp M (tf h i₀ true)) = circ)
    {ρ : ℂ → FlagSphere M.1.val} (r0 : ContinuousOn ρ (closedBall 0 1))
    (r1 : ρ 0 = flagInclusion M.1.val (tf h i₀ true) (triangleCorner 2))
    (r2 : ∀ z, ‖z‖ = 1 → ρ z ∈ interfaceTrace M.1.val M.2 (comp M (tf h i₀ true)))
    (r3 : ∀ z, ‖z‖ < 1 → ρ z ∉ interfaceTrace M.1.val M.2 (comp M (tf h i₀ true)))
    (r4 : ∀ z, ‖z‖ ≤ 1 → z ≠ 1/2 → ρ z ≠ ρ (1/2))
    (r5 : ∃ r > 0, ∀ z : ℂ, ‖z - 1/2‖ < r → ∃ p, (∀ i, 0 < barycentric p i) ∧
      triangleCoordinate p = posn (k / Real.pi) z ∧ ρ z = flagInclusion M.1.val (tf h i₀ true) p)
    (hB : LogOn (fun z => planeValue (P (ρ z)) * z) (sphere (0:ℂ) 1)) :
    ∃ f : FlagSphere M.1.val ≃ₜ ST3.Sphere, ST1.IsConformalUniformization M.1.val f ∧
      ContinuousMap.Homotopic ⟨f, f.continuous⟩ ⟨P, P.continuous⟩ := by
  set red := flagInclusion M.1.val (tf h i₀ true) (triangleCorner 2) with hred
  set T := interfaceTrace M.1.val M.2 (comp M (tf h i₀ true)) with hTdef
  let v := P.symm (OnePoint.some 0)
  have hv : P v = OnePoint.some 0 := P.apply_symm_apply _
  have hvr : v ≠ red := fun e => by rw [e, hP] at hv; exact OnePoint.infty_ne_coe 0 hv
  obtain ⟨f, hf, fv, fr⟩ := exists_uniformizing M.1 hvr
  refine ⟨f, hf, ?_⟩
  -- the disc avoids the centre of the seam
  have hρv : ∀ z, ‖z‖ ≤ 1 → ρ z ≠ v := by
    intro z hz e
    rcases hz.eq_or_lt with hz | hz
    · have h1 : P (ρ z) ∈ circ := hT ▸ mem_image_of_mem P (r2 z hz)
      rw [e, hv, some_circ] at h1; simp at h1
    · have h1 : IsPreconnected (ρ '' ball 0 1) :=
        (convex_ball (0:ℂ) 1).isPreconnected.image _ (r0.mono ball_subset_closedBall)
      have h2 : ρ '' ball 0 1 ⊆ Tᶜ := by rintro _ ⟨w, hw, rfl⟩; exact r3 w (mem_ball_zero_iff.1 hw)
      have h3 := h1.subset_connectedComponentIn (x := red) ⟨0, by simp, r1⟩ h2
      have h4 := (component_iff P hT hP _).1 (h3 (mem_image_of_mem ρ (mem_ball_zero_iff.2 hz)))
      rw [e, hv, some_disc] at h4; simp at h4
  have hfv : ∀ z, ‖z‖ ≤ 1 → f (ρ z) ≠ sphereZero := fun z hz e => hρv z hz (f.injective (e.trans fv.symm))
  let F : ℂ → ℂ := fun z => sphereCoordinate true (f (ρ z))
  have hFinj : ∀ z w, ‖z‖ ≤ 1 → ‖w‖ ≤ 1 → F z = F w → ρ z = ρ w := fun z w hz hw e =>
    f.injective (coordinate_inj (hfv z hz) (hfv w hw) e)
  have hFc : ContinuousOn F (closedBall 0 1) := fun z hz =>
    ContinuousAt.comp_continuousWithinAt (f := fun z => f (ρ z))
      (coordinate_continuousAt (hfv z (mem_closedBall_zero_iff.1 hz))) (f.continuous.comp_continuousOn r0 z hz)
  have hF0 : F 0 = 0 := by simp only [F]; rw [r1, fr]; rfl
  have hh : ‖(1/2 : ℂ)‖ < 1 := by rw [norm_div, norm_one, Complex.norm_ofNat]; norm_num
  obtain ⟨r, hr, r5⟩ := r5
  obtain ⟨p₀, b0, b1, b2⟩ := r5 (1/2) (by simpa using hr)
  obtain ⟨d, hd, φ, hφ, hφ2⟩ := flag_holomorphic M.1 f hf hb b0 (by rw [← b2]; exact hfv _ hh.le)
  rw [b1] at hφ
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  obtain ⟨c, hc, r', hr', hhalf⟩ := half_plane (div_pos hk' Real.pi_pos) hd hφ
  have hFφ : ∀ z : ℂ, ‖z - 1/2‖ < r → F z = φ (posn (k / Real.pi) z) := fun z hz => by
    obtain ⟨p, c0, c1, c2⟩ := r5 z hz
    simp only [F]; rw [c2, ← c1, hφ2 p c0]
  have hA : LogOn (fun z => F z / z) (sphere (0:ℂ) 1) := by
    refine logOn_disc hFc hF0 hh (fun z hz τ hτ e => ?_) (fun z hz hzn e => ?_) hc (lt_min hr hr') fun z hz1 hz2 => ?_
    · have h1 : ‖(τ:ℂ) * (1/2)‖ < 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ.1]
        nlinarith [hτ.2, norm_nonneg (1/2:ℂ)]
      exact r3 _ h1 (hFinj z _ hz.le h1.le e ▸ r2 z hz)
    · have hz := mem_closedBall_zero_iff.1 hz
      exact r4 z hz hzn (hFinj z _ hz hh.le e)
    · rw [hFφ z (hz2.trans_le (min_le_left _ _)), hFφ (1/2) (by simpa using hr)]
      exact hhalf z hz1 (hz2.trans_le (min_le_right _ _))
  -- the quotient of the two placements
  let q : ℂ → ℂ := fun w => planeValue (P (f.symm (OnePoint.some w))) / w
  have q1 : ∀ w : ℂ, P (f.symm (OnePoint.some w)) ≠ OnePoint.infty := fun w e => by
    have h1 := P.injective (e.trans hP.symm)
    rw [Homeomorph.symm_apply_eq, fr] at h1
    exact OnePoint.coe_ne_infty w h1
  have q2 : ∀ w ≠ 0, q w ≠ 0 := fun w hw e => by
    rcases div_eq_zero_iff.1 e with e | e
    · have h1 := coe_planeValue (q1 w)
      rw [e, ← hv] at h1
      have h2 := P.injective h1.symm
      rw [Homeomorph.symm_apply_eq, fv] at h2
      exact hw (OnePoint.coe_injective h2)
    · exact hw e
  have q3 : ContinuousOn q {0}ᶜ := fun w hw => by
    refine (ContinuousAt.div ?_ continuousAt_id hw).continuousWithinAt
    exact ContinuousAt.comp (f := fun w : ℂ => P (f.symm (OnePoint.some w))) (planeValue_continuousAt (q1 w))
      (P.continuous.comp (f.symm.continuous.comp OnePoint.continuous_coe)).continuousAt
  obtain ⟨m, L, hL, hLq⟩ := punctured q3 q2
  have hsph : ∀ z ∈ sphere (0:ℂ) 1, F z ≠ 0 ∧ f (ρ z) = OnePoint.some (F z)⁻¹ := fun z hz => by
    have hz := mem_sphere_zero_iff_norm.1 hz
    refine coordinate_ne (fun e => ?_) (hfv z hz.le)
    have h1 := f.injective (e.trans fr.symm)
    rw [← r1] at h1
    exact r3 0 (by simp) (h1 ▸ r2 z hz)
  have hD : LogOn (fun z => q (F z)⁻¹ * (F z)⁻¹ ^ m) (sphere (0:ℂ) 1) :=
    ⟨fun z => L (F z)⁻¹, hL.comp ((hFc.mono sphere_subset_closedBall).inv₀ fun z hz => (hsph z hz).1)
      fun z hz => inv_ne_zero (hsph z hz).1, fun z hz => hLq _ (inv_ne_zero (hsph z hz).1)⟩
  have hE := ((hD.mul (hB.mul hA).inv).mul (hA.zpow m)).congr (g := fun z => z ^ (-m)) fun z hz => by
    obtain ⟨e1, e2⟩ := hsph z hz
    have hz0 : z ≠ 0 := fun h => by simp [h] at hz
    have e3 : q (F z)⁻¹ = planeValue (P (ρ z)) * F z := by
      simp only [q]; rw [← e2, f.symm_apply_apply, div_inv_eq_mul]
    have e4 : planeValue (P (ρ z)) ≠ 0 := fun h => q2 _ (inv_ne_zero e1) (by rw [e3, h, zero_mul])
    rw [e3, zpow_neg, div_zpow, inv_zpow]
    have := zpow_ne_zero m e1
    have := zpow_ne_zero m hz0
    field_simp
  have hm : m = 0 := neg_eq_zero.1 (exponent_zero hE)
  refine homotopic_of_log f P fr hP fv hv hL fun z hz => ?_
  have h1 : Complex.exp (L z) = q z * z ^ m := hLq z hz
  rw [hm, zpow_zero, mul_one] at h1
  rw [h1, mul_div_cancel₀ _ hz, coe_planeValue (q1 z)]

#print axioms positive_core
end CriticalFK.P481
