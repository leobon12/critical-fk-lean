import CriticalFK.P227Signs
import IGBlueprint.Lib.N11_4RbaTop
import IGBlueprint.Lib.N78_MemberStraight
import Mathlib.Analysis.Normed.Module.Connected

/-! Two disjoint connected sets of the closed disk do not join interlaced pairs
of circle points; hence the side of a contact is the same for two targets which
are joined off the way from the source to the contact. -/
noncomputable section
open Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped Classical ComplexConjugate
namespace CriticalFK.P227

/-- The side of u from the line through y₁ and y₂. -/
def arcSide (y₁ y₂ u : ℂ) : ℝ := ((u - y₁) * conj (y₂ - y₁)).im

theorem arcSide_ne {y₁ y₂ u : ℂ} (h1 : ‖y₁‖ = 1) (h2 : ‖y₂‖ = 1) (hu : ‖u‖ = 1)
    (hy : y₁ ≠ y₂) (hu1 : u ≠ y₁) (hu2 : u ≠ y₂) : arcSide y₁ y₂ u ≠ 0 := by
  intro h0
  have hd : 0 < Complex.normSq (y₂ - y₁) := Complex.normSq_pos.2 (sub_ne_zero.2 hy.symm)
  have hsq : ∀ {w : ℂ}, ‖w‖ = 1 → w.re * w.re + w.im * w.im = 1 := fun {w} hw => by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hw]; norm_num
  have e1 := hsq h1
  have e2 := hsq h2
  have e3 := hsq hu
  set N := Complex.normSq (y₂ - y₁) with hN
  set t := ((u - y₁) * conj (y₂ - y₁)).re / N with ht
  have hm : (u - y₁) * (N : ℂ) = ((t * N : ℝ) : ℂ) * (y₂ - y₁) := by
    have h3 : (u - y₁) * conj (y₂ - y₁) = ((t * N : ℝ) : ℂ) := by
      rw [ht, div_mul_cancel₀ _ hd.ne']
      exact Complex.ext rfl (by rw [Complex.ofReal_im]; exact h0)
    rw [← h3, hN, ← Complex.mul_conj]; ring
  have hN' : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hd.ne'
  have he : u - y₁ = (t : ℂ) * (y₂ - y₁) := by
    apply mul_right_cancel₀ hN'
    rw [hm]; push_cast; ring
  have hr := congrArg Complex.re he
  have hi := congrArg Complex.im he
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.sub_re, Complex.sub_im, zero_mul, sub_zero, add_zero] at hr hi
  have hN2 : N = (y₂.re - y₁.re) * (y₂.re - y₁.re) + (y₂.im - y₁.im) * (y₂.im - y₁.im) := by
    rw [hN, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  have hq : t * (t - 1) * N = 0 := by
    have hre : u.re = y₁.re + t * (y₂.re - y₁.re) := by linarith
    have him : u.im = y₁.im + t * (y₂.im - y₁.im) := by linarith
    rw [hre, him] at e3
    rw [hN2]
    linear_combination e3 - (1 - t) * e1 - t * e2
  rcases mul_eq_zero.1 hq with h | h
  · rcases mul_eq_zero.1 h with h | h
    · rw [h, Complex.ofReal_zero, zero_mul] at he
      exact hu1 (sub_eq_zero.1 he)
    · rw [sub_eq_zero.1 h, Complex.ofReal_one, one_mul] at he
      exact hu2 (sub_left_injective he)
  · exact hd.ne' h

theorem pt_cdisc {w : ℂ} : pt w ∈ closure (disc : Set Sph) ↔ ‖w‖ ≤ 1 := by
  rw [N78Ray.closure_disc]
  constructor
  · rintro ⟨v, hv, he⟩
    rw [← OnePoint.coe_injective he]; exact mem_closedBall_zero_iff.1 hv
  · exact fun h => ⟨w, mem_closedBall_zero_iff.2 h, rfl⟩

/-- The radial segment from a circle point u to c u. -/
def radial (c : ℝ) (u : ℂ) : Set Sph := pt '' ((fun r : ℝ => (r : ℂ) * u) '' Icc 1 c)

theorem radial_compact (c : ℝ) (u : ℂ) : IsCompact (radial c u) :=
  (isCompact_Icc.image (by fun_prop)).image OnePoint.continuous_coe

theorem radial_conn (c : ℝ) (u : ℂ) : IsPreconnected (radial c u) :=
  (isPreconnected_Icc.image _ (by fun_prop)).image _ OnePoint.continuous_coe.continuousOn

theorem radial_disc {c : ℝ} {u : ℂ} (hu : ‖u‖ = 1) {q : Sph} (hq : q ∈ radial c u)
    (hd : q ∈ closure (disc : Set Sph)) : q = pt u := by
  obtain ⟨_, ⟨r, hr, rfl⟩, rfl⟩ := hq
  have h1 := pt_cdisc.1 hd
  simp only [norm_mul, hu, mul_one, Complex.norm_real, Real.norm_eq_abs] at h1
  have : r = 1 := le_antisymm ((le_abs_self r).trans h1) hr.1
  simp [this]

theorem radial_inj {c e : ℝ} {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) {q : Sph}
    (h1 : q ∈ radial c u) (h2 : q ∈ radial e v) : u = v := by
  obtain ⟨_, ⟨r, hr, rfl⟩, rfl⟩ := h1
  obtain ⟨_, ⟨s, hs, rfl⟩, he⟩ := h2
  have he' : (s : ℂ) * v = r * u := OnePoint.coe_injective he
  have h3 := congrArg norm he'
  simp only [norm_mul, hu, hv, mul_one, Complex.norm_real, Real.norm_eq_abs] at h3
  rw [abs_of_nonneg (zero_le_one.trans hs.1), abs_of_nonneg (zero_le_one.trans hr.1)] at h3
  rw [h3] at he'
  exact (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (by linarith [hr.1])) he').symm

/-- **Disjoint connected sets of the disk do not join interlaced pairs.** -/
theorem not_interlaced {C T : Set Sph} (hC : IsPreconnected C) (hT : IsPreconnected T)
    (hTc : IsClosed T) (hCd : C ⊆ closure disc) (hTd : T ⊆ closure disc) (hCT : Disjoint C T)
    {x z y₁ y₂ : ℂ} (hx : ‖x‖ = 1) (hz : ‖z‖ = 1) (h1 : ‖y₁‖ = 1) (h2 : ‖y₂‖ = 1)
    (hxC : pt x ∈ C) (hzC : pt z ∈ C) (h1T : pt y₁ ∈ T) (h2T : pt y₂ ∈ T) (hy : y₁ ≠ y₂) :
    0 < arcSide y₁ y₂ x * arcSide y₁ y₂ z := by
  let O : Set Sph := pt '' Metric.ball 0 3
  have hO : IsOpen O := OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball
  let A : Set Sph := T ∪ radial 3 y₁ ∪ radial 3 y₂ ∪ Oᶜ
  have hA : IsClosed A := ((hTc.union (radial_compact 3 y₁).isClosed).union
    (radial_compact 3 y₂).isClosed).union hO.isClosed_compl
  have hdO : closure (disc : Set Sph) ⊆ O := by
    rw [N78Ray.closure_disc]
    exact image_mono (Metric.closedBall_subset_ball (by norm_num))
  have hAB : A ∩ closure disc = T := by
    ext q
    constructor
    · rintro ⟨((hq | hq) | hq) | hq, hd⟩
      · exact hq
      · exact radial_disc h1 hq hd ▸ h1T
      · exact radial_disc h2 hq hd ▸ h2T
      · exact absurd (hdO hd) hq
    · exact fun hq => ⟨Or.inl (Or.inl (Or.inl hq)), hTd hq⟩
  have one_mem : ∀ u : ℂ, pt u ∈ radial 2 u := fun u =>
    ⟨u, ⟨1, ⟨le_rfl, by norm_num⟩, by simp⟩, rfl⟩
  have two_mem : ∀ u : ℂ, pt (2 * u) ∈ radial 2 u := fun u =>
    ⟨2 * u, ⟨2, ⟨by norm_num, le_rfl⟩, by simp⟩, rfl⟩
  let P : Set Sph := C ∪ radial 2 x ∪ radial 2 z
  have hP : IsPreconnected P :=
    (hC.union _ hxC (one_mem x) (radial_conn 2 x)).union _ (Or.inl hzC) (one_mem z)
      (radial_conn 2 z)
  have hne : ∀ {u y : ℂ}, pt u ∈ C → pt y ∈ T → u ≠ y := fun hu hy' he =>
    disjoint_left.1 hCT hu (he ▸ hy')
  have hrad : ∀ u : ℂ, ‖u‖ = 1 → pt u ∈ C → ∀ q ∈ radial 2 u, q ∉ A := by
    rintro u hu huC q hq (((hqA | hqA) | hqA) | hqA)
    · exact disjoint_left.1 hCT huC (radial_disc hu hq (hTd hqA) ▸ hqA)
    · exact hne huC h1T (radial_inj hu h1 hq hqA)
    · exact hne huC h2T (radial_inj hu h2 hq hqA)
    · apply hqA
      obtain ⟨_, ⟨r, hr, rfl⟩, rfl⟩ := hq
      refine ⟨_, mem_ball_zero_iff.2 ?_, rfl⟩
      simp only [norm_mul, hu, mul_one, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_nonneg (zero_le_one.trans hr.1)]; linarith [hr.2]
  have hPA : Disjoint P A := by
    rw [disjoint_left]
    rintro q ((hq | hq) | hq) hqA
    · exact disjoint_left.1 hCT hq (hAB ▸ ⟨hqA, hCd hq⟩)
    · exact hrad x hx hxC q hq hqA
    · exact hrad z hz hzC q hq hqA
  let Q : Set Sph := pt '' Metric.sphere 0 2
  have hQ : IsPreconnected Q := (isPreconnected_sphere
    (by rw [Complex.rank_real_complex]; exact_mod_cast Nat.one_lt_two) 0 2).image _
      OnePoint.continuous_coe.continuousOn
  have hQB : Disjoint Q (closure disc) := by
    rw [disjoint_left]
    rintro _ ⟨w, hw, rfl⟩ hd
    have := pt_cdisc.1 hd
    rw [mem_sphere_zero_iff_norm.1 hw] at this
    norm_num at this
  have hQm : ∀ u : ℂ, ‖u‖ = 1 → pt (2 * u) ∈ Q := fun u hu =>
    ⟨2 * u, mem_sphere_zero_iff_norm.2 (by simp [hu]), rfl⟩
  obtain ⟨E, hE, hxE, hzE, hEd⟩ := N11_4Rba.jan_join hA isClosed_closure (hAB ▸ hT) hP hQ hPA hQB
    (Or.inl (Or.inr (two_mem x))) (Or.inr (two_mem z)) (hQm x hx) (hQm z hz)
  have hEO : E ⊆ range pt := fun q hq => by
    by_contra hn
    exact disjoint_left.1 hEd hq (Or.inl (Or.inr fun ⟨w, _, hw⟩ => hn ⟨w, hw⟩))
  let E' : Set ℂ := pt ⁻¹' E
  have hE' : IsPreconnected E' := by
    rw [← OnePoint.isOpenEmbedding_coe.isInducing.isPreconnected_image]
    rwa [show ((↑) : ℂ → Sph) '' E' = E from image_preimage_eq_of_subset hEO]
  have hout : ∀ w ∈ E', 1 < ‖w‖ ∧ ‖w‖ < 3 := by
    intro w hw
    refine ⟨not_le.1 fun h => disjoint_left.1 hEd hw (Or.inr (pt_cdisc.2 h)),
      not_le.1 fun h => disjoint_left.1 hEd hw (Or.inl (Or.inr ?_))⟩
    rintro ⟨v, hv, he⟩
    rw [OnePoint.coe_injective he] at hv
    exact absurd (mem_ball_zero_iff.1 hv) (not_lt.2 h)
  let g : ℂ → ℝ := fun w => arcSide y₁ y₂ (w / (‖w‖ : ℂ))
  have hg : ContinuousOn g E' := by
    have : ContinuousOn (fun w : ℂ => w / (‖w‖ : ℂ)) E' :=
      continuousOn_id.div (Complex.continuous_ofReal.comp continuous_norm).continuousOn
        fun w hw => Complex.ofReal_ne_zero.2 (by linarith [(hout w hw).1])
    exact Complex.continuous_im.comp_continuousOn
      ((this.sub continuousOn_const).mul continuousOn_const)
  have hg0 : ∀ w ∈ E', g w ≠ 0 := by
    intro w hw
    obtain ⟨hw1, hw3⟩ := hout w hw
    have hw0 : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
    have hrad' : ∀ y : ℂ, w / (‖w‖ : ℂ) = y → pt w ∈ radial 3 y := fun y hy' =>
      ⟨w, ⟨‖w‖, ⟨hw1.le, hw3.le⟩, by
        show (‖w‖ : ℂ) * y = w
        rw [← hy', mul_div_cancel₀ _ hw0]⟩, rfl⟩
    refine arcSide_ne h1 h2 ?_ hy (fun h => ?_) (fun h => ?_)
    · rw [norm_div, Complex.norm_real, norm_norm, div_self (by linarith)]
    · exact disjoint_left.1 hEd hw (Or.inl (Or.inl (Or.inl (Or.inr (hrad' _ h)))))
    · exact disjoint_left.1 hEd hw (Or.inl (Or.inl (Or.inr (hrad' _ h))))
  have hval : ∀ u : ℂ, ‖u‖ = 1 → g (2 * u) = arcSide y₁ y₂ u := by
    intro u hu
    show arcSide y₁ y₂ (2 * u / (‖2 * u‖ : ℂ)) = _
    congr 1
    rw [norm_mul, hu]; norm_num
  have hxE' : 2 * x ∈ E' := hxE
  have hzE' : 2 * z ∈ E' := hzE
  rw [← hval x hx, ← hval z hz]
  have hI := (hE'.image g hg).ordConnected
  have m1 := mem_image_of_mem g hxE'
  have m2 := mem_image_of_mem g hzE'
  have h0 : (0 : ℝ) ∉ g '' E' := fun ⟨w, hw, h⟩ => hg0 w hw h
  rcases lt_or_gt_of_ne (hg0 _ hxE') with a | a <;> rcases lt_or_gt_of_ne (hg0 _ hzE') with b | b
  · exact mul_pos_of_neg_of_neg a b
  · exact absurd (hI.out m1 m2 ⟨a.le, b.le⟩) h0
  · exact absurd (hI.out m2 m1 ⟨b.le, a.le⟩) h0
  · exact mul_pos a b

/-- Two targets on one side of the pair source, contact read the same side. -/
theorem side_of_arcSide {x y₁ y₂ z : ℂ} (hx : ‖x‖ = 1) (hz : ‖z‖ = 1) (h1 : ‖y₁‖ = 1)
    (h2 : ‖y₂‖ = 1) (hx1 : x ≠ y₁) (hx2 : x ≠ y₂) (hz1 : z ≠ y₁) (hz2 : z ≠ y₂)
    (h : 0 < arcSide y₁ y₂ x * arcSide y₁ y₂ z) :
    0 < (chordCoord x y₁ z).re ↔ 0 < (chordCoord x y₂ z).re := by
  by_cases hxz : x = z
  · subst hxz; simp [chordCoord]
  have i1 := chordCoord_im hx h1 hx1 hz1 hz
  have i2 := chordCoord_im hx h2 hx2 hz2 hz
  have unit : ∀ {w : ℂ}, ‖w‖ = 1 → w * conj w = 1 := fun {w} hw => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]; norm_num
  have im_P : ∀ {u : ℂ}, ‖u‖ = 1 → ((u - y₁) * conj (u - y₂)).im = - arcSide y₁ y₂ u := by
    intro u hu
    have e1 := congrArg Complex.im (unit hu)
    have e2 := congrArg Complex.im (unit h1)
    unfold arcSide
    simp only [map_sub, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.conj_re,
      Complex.conj_im, Complex.one_im] at *
    ring
  have key : chordCoord x y₁ z * conj (chordCoord x y₂ z) * ((z - y₁) * conj (z - y₂)) =
      (Complex.normSq (x - z) : ℂ) * ((x - y₁) * conj (x - y₂)) := by
    have n1 : z - y₁ ≠ 0 := sub_ne_zero.2 hz1
    have n2 : conj (z - y₂) ≠ 0 := (map_ne_zero _).2 (sub_ne_zero.2 hz2)
    have ex := unit hx
    have a1 : chordCoord x y₁ z * (z - y₁) = chordShift x y₁ * (x - z) := by
      unfold chordCoord; rw [div_mul_cancel₀ _ n1]
    have a2 : conj (chordCoord x y₂ z) * conj (z - y₂) =
        conj (chordShift x y₂) * conj (x - z) := by
      rw [← map_mul, ← map_mul]; congr 1
      unfold chordCoord; rw [div_mul_cancel₀ _ (sub_ne_zero.2 hz2)]
    have a3 : chordShift x y₁ * conj (chordShift x y₂) = (x - y₁) * conj (x - y₂) := by
      unfold chordShift
      simp only [map_mul, map_sub, map_one, Complex.conj_I, Complex.conj_conj]
      linear_combination (-(1 - y₁ * conj x) * (1 - conj y₂ * x)) * Complex.I_mul_I +
        (y₁ * conj y₂ - 1) * ex
    rw [← Complex.mul_conj]
    calc _ = (chordCoord x y₁ z * (z - y₁)) * (conj (chordCoord x y₂ z) * conj (z - y₂)) := by ring
      _ = (chordShift x y₁ * conj (chordShift x y₂)) * ((x - z) * conj (x - z)) := by
          rw [a1, a2]; ring
      _ = _ := by rw [a3]; ring
  have hreal : chordCoord x y₁ z * conj (chordCoord x y₂ z) =
      (((chordCoord x y₁ z).re * (chordCoord x y₂ z).re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [i1, i2]
  rw [hreal] at key
  have hk := congrArg Complex.im key
  rw [Complex.im_ofReal_mul, Complex.im_ofReal_mul, im_P hz, im_P hx] at hk
  have hn : 0 < Complex.normSq (x - z) := Complex.normSq_pos.2 (sub_ne_zero.2 hxz)
  have hpos : 0 < (chordCoord x y₁ z).re * (chordCoord x y₂ z).re := by
    set r := (chordCoord x y₁ z).re * (chordCoord x y₂ z).re
    set a := arcSide y₁ y₂ x
    set b := arcSide y₁ y₂ z
    have hb : b ≠ 0 := fun hb => by rw [hb, mul_zero] at h; exact lt_irrefl _ h
    have h3 : r * (b * b) = Complex.normSq (x - z) * (a * b) := by linear_combination (-b) * hk
    have h4 : 0 < r * (b * b) := h3 ▸ mul_pos hn h
    exact pos_of_mul_pos_left h4 (mul_self_nonneg b)
  constructor
  · exact fun h => (pos_iff_pos_of_mul_pos hpos).1 h
  · exact fun h => (pos_iff_pos_of_mul_pos hpos).2 h

end CriticalFK.P227
#print axioms CriticalFK.P227.not_interlaced
#print axioms CriticalFK.P227.side_of_arcSide
