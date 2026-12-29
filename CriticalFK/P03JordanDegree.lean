import CriticalFK.P03JordanParam
import IGBlueprint.Lib.N27_3_Flat

/-! A simple essential planar loop has index plus or minus one. -/
noncomputable section
open Set Filter Topology unitInterval
open scoped Real Classical
open QuantumZipper.CA.Topo
namespace CriticalFK.P03

theorem norm_circleLoop_one (t : I) : ‖circleLoop 1 t‖ = 1 := by
  simp [circleLoop, circleMap, Complex.norm_exp]

theorem circleLoop_one_closed : circleLoop 1 0 = circleLoop 1 1 := by
  simp [circleLoop, circleMap, Complex.exp_two_pi_mul_I]

theorem loopDeg_homeomorph_center (G : ℂ ≃ₜ ℂ)
    (c : C(I, ℂ)) (he : ∀ t, c t = G (circleLoop 1 t) - G 0)
    (hc0 : ∀ t, c t ≠ 0) : loopDeg c hc0 = 1 ∨ loopDeg c hc0 = -1 := by
  obtain ⟨F, hF, n, hn, hp⟩ := IGBlueprint.Lib.N27_3.winding_unit G
  have hc : c 0 = c 1 := by rw [he, he, circleLoop_one_closed]
  have hdeg : loopDeg c hc0 = n := by
    apply loopDeg_unique c hc0 hc
      (L := fun t => F ((2 * Real.pi * (t : ℝ) : ℝ) * Complex.I)) (by fun_prop)
    · intro t
      rw [hF, he]
      congr 2
      simp [circleLoop, circleMap]
    · have hh := hp 0
      simp only [zero_add] at hh
      simp only [Icc.coe_one, Icc.coe_zero, mul_one, mul_zero,
        Complex.ofReal_zero, Complex.ofReal_mul, Complex.ofReal_ofNat, zero_mul]
      linear_combination hh
  exact hdeg ▸ hn

theorem loopDeg_homeomorph_circle (G : ℂ ≃ₜ ℂ) (z : ℂ)
    (c : C(I, ℂ)) (he : ∀ t, c t = G (circleLoop 1 t) - z)
    (hc0 : ∀ t, c t ≠ 0) (hcdeg : loopDeg c hc0 ≠ 0) :
    loopDeg c hc0 = 1 ∨ loopDeg c hc0 = -1 := by
  let a := G.symm z
  have hGa : G a = z := G.apply_symm_apply z
  have hnorm : ‖a‖ ≠ 1 := by
    intro ha
    have ha' : a ∈ Metric.sphere (0 : ℂ) 1 := by simpa using ha
    obtain ⟨t, ht⟩ := (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).surjective
      ⟨a, ha'⟩
    let s := AddCircle.equivIco (1 : ℝ) 0 t
    have hs : (s : ℝ) ∈ Ico (0 : ℝ) 1 := by simpa using s.2
    have hs' : ((s : ℝ) : AddCircle (1 : ℝ)) = t := AddCircle.coe_equivIco
    have he' : circleLoop 1 (⟨s, hs.1, hs.2.le⟩ : I) = a := by
      have hh := congrArg Subtype.val ht
      rw [← hs'] at hh
      simpa [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk,
        Circle.coe_exp, circleLoop, circleMap] using hh
    exact hc0 ⟨s, hs.1, hs.2.le⟩ (by rw [he, he', hGa, sub_self])
  have hinside : ‖a‖ < 1 := by
    by_contra hn
    have hout : 1 < ‖a‖ := lt_of_le_of_ne (le_of_not_gt hn) hnorm.symm
    let H : C(I × I, ℂ) := ⟨fun p =>
      G (((1 - (p.2 : ℝ) : ℝ) : ℂ) * circleLoop 1 p.1) - z, by fun_prop⟩
    have hH : ∀ p, H p ≠ 0 := by
      intro p hp
      have heq : ((1 - (p.2 : ℝ) : ℝ) : ℂ) * circleLoop 1 p.1 = a :=
        G.injective ((sub_eq_zero.mp hp).trans hGa.symm)
      have hnle : ‖((1 - (p.2 : ℝ) : ℝ) : ℂ) * circleLoop 1 p.1‖ ≤ 1 := by
        rw [norm_mul, norm_circleLoop_one, mul_one, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr p.2.2.2)]
        linarith [p.2.2.1]
      rw [heq] at hnle
      exact not_le_of_gt hout hnle
    have hclosed : ∀ s, H (0, s) = H (1, s) := by
      intro s
      change G (_ * circleLoop 1 0) - z = G (_ * circleLoop 1 1) - z
      rw [circleLoop_one_closed]
    have h0 : slice H 0 = c := by ext t; simp [slice, H, he]
    have h1 : slice H 1 = ContinuousMap.const I (G 0 - z) := by ext t; simp [slice, H]
    have hn0 : G 0 - z ≠ 0 := by simpa [H] using hH (0, 1)
    have hd := loopDeg_homotopy H hH hclosed
    have hd0 := loopDeg_congr_map (fun t => hH (t, 0)) hc0 h0
    have hd1 := loopDeg_congr_map (fun t => hH (t, 1)) (fun _ => hn0) h1
    exact hcdeg (hd0.symm.trans (hd.trans (hd1.trans (loopDeg_const _ hn0))))
  let H : C(I × I, ℂ) := ⟨fun p =>
    G (circleLoop 1 p.1) - G (((1 - (p.2 : ℝ) : ℝ) : ℂ) * a), by fun_prop⟩
  have hH : ∀ p, H p ≠ 0 := by
    intro p hp
    have heq : circleLoop 1 p.1 = ((1 - (p.2 : ℝ) : ℝ) : ℂ) * a :=
      G.injective (sub_eq_zero.mp hp)
    have hnlt : ‖((1 - (p.2 : ℝ) : ℝ) : ℂ) * a‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr p.2.2.2)]
      nlinarith [p.2.2.1, norm_nonneg a]
    rw [← heq, norm_circleLoop_one] at hnlt
    exact lt_irrefl _ hnlt
  have hclosed : ∀ s, H (0, s) = H (1, s) := by
    intro s
    change G (circleLoop 1 0) - _ = G (circleLoop 1 1) - _
    rw [circleLoop_one_closed]
  have h0 : slice H 0 = c := by ext t; simp [slice, H, he, hGa]
  have hd := loopDeg_homotopy H hH hclosed
  have hd0 := loopDeg_congr_map (fun t => hH (t, 0)) hc0 h0
  have hunit := loopDeg_homeomorph_center G (slice H 1)
    (fun t => by simp [slice, H]) (fun t => hH (t, 1))
  rwa [← hd, hd0] at hunit

theorem simple_essential_loop_degree (c : C(I, ℂ)) (z : ℂ)
    (hc : c 0 = c 1) (hi : InjOn c (Iio (1 : I)))
    (q : C(I, ℂ)) (hq : ∀ t, q t = c t - z)
    (hq0 : ∀ t, q t ≠ 0) (hdeg : loopDeg q hq0 ≠ 0) :
    loopDeg q hq0 = 1 ∨ loopDeg q hq0 = -1 := by
  obtain ⟨G, hG⟩ := simple_loop_schoenflies c hc hi
  exact loopDeg_homeomorph_circle G z q (fun t => (hq t).trans (by rw [hG])) hq0 hdeg

end CriticalFK.P03
