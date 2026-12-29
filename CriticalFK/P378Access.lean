import CriticalFK.P378Arcs
import CriticalFK.P378Plateaux
import CriticalFK.S18StatementsModification

/-! P378: U9.4c (pp. 164, 165), without hypotheses. The two arcs: a spiral near
the outer circle, two parallel segments on the far side of the hole, a spiral
near the inner circle. -/

noncomputable section
open Set Topology
open scoped unitInterval
namespace CriticalFK.P378

/-- Two parallel segments from the circle `‖w‖ = r₁` to the circle `‖w - z‖ = R₁`,
on the side of `z` which looks away from 0. -/
lemma segments (z : ℂ) (hz : z ≠ 0) (R₁ r₁ : ℝ) (hR : 0 < R₁) (h : ‖z‖ + R₁ < r₁) :
    ∃ (P Q : Fin 2 → ℂ) (G : ∀ j, Path (P j) (Q j)), JointInj G ∧
      (∀ j, ‖P j - 0‖ = r₁) ∧ (∀ j, ‖Q j - z‖ = R₁) ∧
      ∀ j t, ‖G j t‖ ≤ r₁ ∧ ‖z‖ ≤ ‖G j t‖ ∧ R₁ ≤ ‖G j t - z‖ ∧
        (t < 1 → R₁ < ‖G j t - z‖) := by
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hzc : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hz0.ne'
  set e : ℂ := z / ‖z‖ with he
  have he1 : ‖e‖ = 1 := by
    rw [he, norm_div, Complex.norm_real, norm_norm, div_self hz0.ne']
  have he0 : e ≠ 0 := norm_ne_zero_iff.1 (by rw [he1]; exact one_ne_zero)
  have hze : z = e * ((‖z‖ : ℝ) : ℂ) := by rw [he, div_mul_cancel₀ _ hzc]
  have hr₁ : 0 < r₁ := by linarith
  have hsq : R₁ ^ 2 ≤ r₁ ^ 2 := by nlinarith
  set S : ℝ := √(r₁ ^ 2 - R₁ ^ 2) with hS
  have hS2 : S ^ 2 = r₁ ^ 2 - R₁ ^ 2 := Real.sq_sqrt (by linarith)
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hSz : ‖z‖ < S := by
    by_contra hc
    push Not at hc
    nlinarith [mul_pos hz0 hR]
  let k : Fin 2 → ℝ := ![R₁, -R₁]
  have hk : ∀ j, k j ^ 2 = R₁ ^ 2 := by intro j; fin_cases j <;> simp [k]
  let g : Fin 2 → I → ℂ := fun j t =>
    e * (((S + (t : ℝ) * (‖z‖ - S) : ℝ) : ℂ) + ((k j : ℝ) : ℂ) * Complex.I)
  have hnorm : ∀ j t, ‖g j t‖ = √((S + (t : ℝ) * (‖z‖ - S)) ^ 2 + R₁ ^ 2) := by
    intro j t
    change ‖e * _‖ = _
    rw [norm_mul, he1, one_mul, Complex.norm_add_mul_I, hk]
  have hdist : ∀ j t, ‖g j t - z‖ = √(((1 - (t : ℝ)) * (S - ‖z‖)) ^ 2 + R₁ ^ 2) := by
    intro j t
    have : g j t - z = e * ((((1 - (t : ℝ)) * (S - ‖z‖) : ℝ) : ℂ) +
        ((k j : ℝ) : ℂ) * Complex.I) := by
      conv_lhs => rw [hze]
      change e * _ - _ = _
      rw [← mul_sub]
      congr 1
      push_cast
      ring
    rw [this, norm_mul, he1, one_mul, Complex.norm_add_mul_I, hk]
  have hinj : ∀ i j s t, g i s = g j t → i = j ∧ s = t := by
    intro i j s t hg
    have h1 := mul_left_cancel₀ he0 hg
    have hre := congrArg Complex.re h1
    have him := congrArg Complex.im h1
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.I_re, Complex.I_im, mul_zero,
      mul_one, add_zero, zero_add] at hre him
    refine ⟨?_, Subtype.ext (mul_right_cancel₀ (sub_ne_zero.2 hSz.ne) (add_left_cancel hre))⟩
    fin_cases i <;> fin_cases j <;> simp [k] at him ⊢ <;> linarith
  let G : ∀ j, Path (g j 0) (g j 1) := fun j =>
    { toFun := g j
      continuous_toFun := by
        change Continuous fun t : I =>
          e * (((S + (t : ℝ) * (‖z‖ - S) : ℝ) : ℂ) + ((k j : ℝ) : ℂ) * Complex.I)
        fun_prop
      source' := rfl
      target' := rfl }
  refine ⟨fun j => g j 0, fun j => g j 1, G, hinj, fun j => ?_, fun j => ?_, fun j t => ?_⟩
  · rw [sub_zero, hnorm]
    simp only [Set.Icc.coe_zero, zero_mul, add_zero]
    rw [hS2, sub_add_cancel, Real.sqrt_sq hr₁.le]
  · rw [hdist]
    simp [Real.sqrt_sq hR.le]
  · change ‖g j t‖ ≤ r₁ ∧ ‖z‖ ≤ ‖g j t‖ ∧ R₁ ≤ ‖g j t - z‖ ∧ (t < 1 → R₁ < ‖g j t - z‖)
    have t0 := t.2.1
    have t1 := t.2.2
    have u1 : ‖z‖ ≤ S + (t : ℝ) * (‖z‖ - S) := by nlinarith
    have u2 : S + (t : ℝ) * (‖z‖ - S) ≤ S := by nlinarith
    rw [hnorm, hdist]
    refine ⟨Real.sqrt_le_iff.2 ⟨hr₁.le, by nlinarith⟩, Real.le_sqrt_of_sq_le (by nlinarith),
      Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ((1 - (t : ℝ)) * (S - ‖z‖))]), fun ht => ?_⟩
    have ht' : (t : ℝ) < 1 := ht
    have := mul_pos (sub_pos.2 ht') (sub_pos.2 hSz)
    exact Real.lt_sqrt_of_sq_lt (by nlinarith [pow_pos this 2])

lemma affine_between {ρ τ t : ℝ} (h : τ < ρ) (h0 : 0 < t) (h1 : t < 1) :
    τ < ρ + t * (τ - ρ) ∧ ρ + t * (τ - ρ) < ρ := by
  constructor <;> nlinarith [mul_pos h0 (sub_pos.2 h), mul_pos (sub_pos.2 h1) (sub_pos.2 h)]

/-- Two disjoint access arcs in the disk of radius 2 minus two disjoint closed disks. -/
theorem access_arcs (r R : ℝ) (z : ℂ) (x q : Fin 2 → ℂ) (hr : 0 < r) (hR : 0 < R)
    (hsub : Metric.closedBall z R ⊆ Metric.ball (0 : ℂ) 2)
    (hdis : Disjoint (Metric.closedBall z R) (Metric.closedBall (0 : ℂ) r))
    (hxq : ∀ j, ‖x j‖ = 2 ∧ dist (q j) z = R) (hx : x 0 ≠ x 1) (hq : q 0 ≠ q 1) :
    ∃ H : ∀ j, Path (x j) (q j), JointInj H ∧ ∀ j t, 0 < t → t < 1 →
      H j t ∈ Metric.ball (0 : ℂ) 2 \ (Metric.closedBall (0 : ℂ) r ∪ Metric.closedBall z R) := by
  have h1 : R + r < ‖z‖ := by
    have := (disjoint_closedBall_closedBall_iff hR.le hr.le).1 hdis
    rwa [dist_zero_right] at this
  have hzp : 0 < ‖z‖ := by linarith
  have hz : z ≠ 0 := norm_pos_iff.1 hzp
  have h2 : ‖z‖ + R < 2 := by
    have hm : z + ((R / ‖z‖ : ℝ) : ℂ) * z ∈ Metric.closedBall z R := by
      rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hzp.ne']
    have := hsub hm
    rw [mem_ball_zero_iff] at this
    have e1 : z + ((R / ‖z‖ : ℝ) : ℂ) * z = ((1 + R / ‖z‖ : ℝ) : ℂ) * z := by push_cast; ring
    rw [e1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), add_mul, one_mul,
      div_mul_cancel₀ _ hzp.ne'] at this
    exact this
  obtain ⟨R₁, hR1, hR1'⟩ := exists_between
    (lt_min (by linarith : R < ‖z‖ - r) (by linarith : R < 2 - ‖z‖))
  have k1 : R₁ < ‖z‖ - r := hR1'.trans_le (min_le_left _ _)
  have k2 : R₁ < 2 - ‖z‖ := hR1'.trans_le (min_le_right _ _)
  obtain ⟨r₁, hr1, hr2⟩ := exists_between (by linarith : ‖z‖ + R₁ < 2)
  obtain ⟨P, Q, G, hG, hP, hQ, hGn⟩ := segments z hz R₁ r₁ (hR.trans hR1) hr1
  have hPne : P 0 ≠ P 1 := fun h => by
    have := (hG 0 1 0 0 (by rw [(G 0).source, (G 1).source, h])).1
    exact absurd this (by decide)
  have hQne : Q 0 ≠ Q 1 := fun h => by
    have := (hG 0 1 1 1 (by rw [(G 0).target, (G 1).target, h])).1
    exact absurd this (by decide)
  obtain ⟨F, hF, hFn⟩ := spirals 0 2 r₁ two_pos (by linarith) hr2.ne' x P
    (fun j => by rw [sub_zero]; exact (hxq j).1) hP hx hPne
  obtain ⟨E, hE, hEn⟩ := spirals z R₁ R (hR.trans hR1) hR hR1.ne' Q q hQ
    (fun j => by rw [← dist_eq_norm]; exact (hxq j).2) hQne hq
  have hmem : ∀ w : ℂ, ‖w‖ < 2 → r < ‖w‖ → R < ‖w - z‖ →
      w ∈ Metric.ball (0 : ℂ) 2 \ (Metric.closedBall (0 : ℂ) r ∪ Metric.closedBall z R) := by
    intro w a b c
    refine ⟨mem_ball_zero_iff.2 a, ?_⟩
    rintro (h | h)
    · exact absurd (mem_closedBall_zero_iff.1 h) (not_le.2 b)
    · exact absurd (mem_closedBall_iff_norm.1 h) (not_le.2 c)
  have hGm : ∀ j t, G j t ∈
      Metric.ball (0 : ℂ) 2 \ (Metric.closedBall (0 : ℂ) r ∪ Metric.closedBall z R) := by
    intro j t
    obtain ⟨a, b, c, -⟩ := hGn j t
    exact hmem _ (by linarith) (by linarith) (by linarith)
  have hFz : ∀ j t, r₁ ≤ ‖F j t‖ := by
    intro j t
    have := hFn j t
    rw [sub_zero] at this
    rw [this]
    nlinarith [t.2.1, t.2.2]
  have hFd : ∀ j t, R₁ < ‖F j t - z‖ := by
    intro j t
    have := norm_sub_norm_le (F j t) z
    linarith [hFz j t]
  -- the outer spirals with the segments
  have i1 : JointInj fun j => (F j).trans (G j) := by
    refine glue_inj F G hF hG {w | r₁ < ‖w‖} (fun j t ht => ?_)
      (fun j t => not_lt.2 (hGn j t).1)
    have := hFn j t
    rw [sub_zero] at this
    have ht' : (t : ℝ) < 1 := ht
    change r₁ < ‖F j t‖
    rw [this]
    nlinarith
  have m1 : ∀ j t, 0 < t → t < 1 → (F j).trans (G j) t ∈
      Metric.ball (0 : ℂ) 2 \ (Metric.closedBall (0 : ℂ) r ∪ Metric.closedBall z R) := by
    intro j
    refine glue_mem _ _ _ ((G j).source ▸ hGm j 0) (fun t t0 t1 => ?_) (fun t _ _ => hGm j t)
    have := hFn j t
    rw [sub_zero] at this
    have hb := affine_between hr2 (show (0 : ℝ) < t from t0) (show (t : ℝ) < 1 from t1)
    exact hmem _ (by rw [this]; exact hb.2) (by linarith [hFz j t]) (hR1.trans (hFd j t))
  -- with the inner spirals
  refine ⟨fun j => ((F j).trans (G j)).trans (E j),
    glue_inj _ E i1 hE {w | R₁ < ‖w - z‖} (fun j t ht => ?_) (fun j t => ?_), fun j =>
    glue_mem _ _ _ ((G j).target ▸ hGm j 1) (m1 j) (fun t t0 t1 => ?_)⟩
  · have ht' : (t : ℝ) < 1 := ht
    rcases trans_cases (F j) (G j) t with ⟨s, -, h⟩ | ⟨s, hs, -, h⟩
    · change R₁ < ‖(F j).trans (G j) t - z‖
      rw [h]; exact hFd j s
    · change R₁ < ‖(F j).trans (G j) t - z‖
      rw [h]
      refine (hGn j s).2.2.2 ?_
      rw [← Subtype.coe_lt_coe, hs]
      change 2 * (t : ℝ) - 1 < 1
      linarith
  · change ¬ (R₁ < ‖E j t - z‖)
    rw [not_lt, hEn]; nlinarith [t.2.1]
  · have hb := affine_between hR1 (show (0 : ℝ) < t from t0) (show (t : ℝ) < 1 from t1)
    rw [← hEn j t] at hb
    have a1 := norm_sub_norm_le z (E j t)
    have a2 := norm_sub_norm_le (E j t) z
    rw [norm_sub_rev] at a1
    exact hmem _ (by linarith) (by linarith) hb.1

/-- U9.4c, pp. 164, 165. -/
theorem U9_4c_of : CriticalFK.S18.U9_4c := by
  refine ⟨fun r R z x q hr hR hsub hdis hxq hx hq => ?_, plateaux⟩
  obtain ⟨H, hH, hm⟩ := access_arcs r R z x q hr hR hsub hdis hxq hx hq
  refine ⟨fun j => (H j).toContinuousMap, fun j => ⟨(H j).source, (H j).target,
    fun s t h => (hH _ _ _ _ h).2, hm j⟩, disjoint_left.2 ?_⟩
  rintro w ⟨s, hs⟩ ⟨t, ht⟩
  exact absurd (hH 0 1 s t (hs.trans ht.symm)).1 (by decide)

end CriticalFK.P378
