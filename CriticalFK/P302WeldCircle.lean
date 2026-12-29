import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Analysis.Complex.RealDeriv
import IGBlueprint.Lib.N11_4TfrDom

/-!
# P302, welding without H1, part 1: the image of a circle

`ediam_ball_le`: for a homeomorphism the image of a disk is not larger than the image of its circle.
`circle_le`: the diameter of the image of a circle is at most the length of the image of the part off `c` plus the sum of the
diameters of the images of sets which cover the rest. (Projection to a line; no order of the pieces is used.)
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal

namespace CriticalFK.P302

/-- A ray from a point of a bounded set meets its frontier. -/
theorem exists_ray_frontier {A : Set ℂ} (hA : Bornology.IsBounded A) {x v : ℂ} (hx : x ∈ A) (hv : v ≠ 0) :
    ∃ s : ℝ, 0 ≤ s ∧ x + s * v ∈ frontier A := by
  have hc : IsPreconnected ((fun s : ℝ => x + s * v) '' Ici 0) :=
    isPreconnected_Ici.image _ (by fun_prop)
  have h1 : ((fun s : ℝ => x + s * v) '' Ici 0 ∩ A).Nonempty := ⟨x, ⟨0, by simp, by simp⟩, hx⟩
  have h2 : ((fun s : ℝ => x + s * v) '' Ici 0 ∩ Aᶜ).Nonempty := by
    obtain ⟨R, hR⟩ := hA.subset_ball x
    have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
    refine ⟨x + ((|R| / ‖v‖ : ℝ) : ℂ) * v, ⟨|R| / ‖v‖, by simp only [mem_Ici]; positivity, rfl⟩, fun h => ?_⟩
    have h3 := mem_ball.1 (hR h)
    rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      div_mul_cancel₀ _ hv'.ne'] at h3
    exact absurd (le_abs_self R) (not_le.2 h3)
  by_contra hno
  push Not at hno
  have h3 : (fun s : ℝ => x + s * v) '' Ici 0 ⊆ interior A ∪ (closure A)ᶜ := by
    rintro _ ⟨s, hs, rfl⟩
    by_cases h : x + s * v ∈ closure A
    · exact Or.inl (by_contra fun h' => hno s hs ⟨h, h'⟩)
    · exact Or.inr h
  have h4 : ((fun s : ℝ => x + s * v) '' Ici 0 ∩ interior A).Nonempty := by
    obtain ⟨w, hw, hwA⟩ := h1
    exact ⟨w, hw, (h3 hw).resolve_right fun h => h (subset_closure hwA)⟩
  have h5 : ((fun s : ℝ => x + s * v) '' Ici 0 ∩ (closure A)ᶜ).Nonempty := by
    obtain ⟨w, hw, hwA⟩ := h2
    exact ⟨w, hw, (h3 hw).resolve_left fun h => hwA (interior_subset h)⟩
  obtain ⟨w, -, hw1, hw2⟩ := hc _ _ isOpen_interior isClosed_closure.isOpen_compl h3 h4 h5
  exact hw2 (subset_closure (interior_subset hw1))

/-- A bounded set is not larger than its frontier. -/
theorem ediam_le_frontier {A : Set ℂ} (hA : Bornology.IsBounded A) : ediam A ≤ ediam (frontier A) := by
  refine ediam_le fun x hx y hy => ?_
  rcases eq_or_ne x y with rfl | hxy
  · simp
  have hv : y - x ≠ 0 := sub_ne_zero.2 hxy.symm
  obtain ⟨s, hs, h1⟩ := exists_ray_frontier hA hy hv
  obtain ⟨t, ht, h2⟩ := exists_ray_frontier hA hx (neg_ne_zero.2 hv)
  refine le_trans ?_ (edist_le_ediam_of_mem h2 h1)
  rw [edist_dist, edist_dist]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : (x + t * -(y - x)) - (y + s * (y - x)) = ((1 + s + t : ℝ) : ℂ) * (x - y) := by push_cast; ring
  rw [dist_eq_norm, dist_eq_norm, e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  nlinarith [norm_nonneg (x - y), mul_nonneg hs (norm_nonneg (x - y)), mul_nonneg ht (norm_nonneg (x - y))]

/-- The image of a disk under a homeomorphism is not larger than the image of its circle. -/
theorem ediam_ball_le {Ω : Set ℂ} {S : ℂ → ℂ} (hS : ContinuousOn S Ω) (hi : InjOn S Ω) {z : ℂ} {t : ℝ}
    (hB : closedBall z t ⊆ Ω) : ediam (S '' ball z t) ≤ ediam (S '' sphere z t) := by
  have hb : ball z t ⊆ Ω := ball_subset_closedBall.trans hB
  have ho : IsOpen (S '' ball z t) := IGBlueprint.Lib.N11_4Tfr.isOpen_image isOpen_ball (hS.mono hb) (hi.mono hb)
  have hK : IsCompact (S '' closedBall z t) := (isCompact_closedBall z t).image_of_continuousOn (hS.mono hB)
  refine (ediam_le_frontier (hK.isBounded.subset (image_mono ball_subset_closedBall))).trans (ediam_mono ?_)
  rw [ho.frontier_eq]
  rintro _ ⟨h1, h2⟩
  obtain ⟨w, hw, rfl⟩ := closure_minimal (image_mono ball_subset_closedBall) hK.isClosed h1
  refine mem_image_of_mem S (mem_sphere.2 (le_antisymm hw (not_lt.1 fun h => h2 (mem_image_of_mem S (mem_ball.2 h)))))

/-- The projection of the plane to the line in direction `u`. -/
def proj (u w : ℂ) : ℝ := (starRingEnd ℂ u * w).re

theorem lip_proj {u : ℂ} (hu : ‖u‖ = 1) : LipschitzWith 1 (proj u) := by
  refine LipschitzWith.of_dist_le_mul fun a b => ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, proj, proj, ← Complex.sub_re, ← mul_sub]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, RCLike.norm_conj, hu, one_mul]

/-- **The image of a circle.** -/
theorem circle_le {G c : Set ℂ} {S : ℂ → ℂ} (hG : IsOpen (G \ c)) (hd : DifferentiableOn ℂ S (G \ c)) {z : ℂ} {t : ℝ}
    (ht : 0 < t) (hs : sphere z t ⊆ G) (hS : ContinuousOn S (sphere z t)) {ι : Type*} (s : Finset ι) (e : ι → Set ℂ)
    (he : c ∩ sphere z t ⊆ ⋃ i ∈ s, e i) :
    ediam (S '' sphere z t) ≤
      (∫⁻ θ in Ioo (-Real.pi) Real.pi, (G \ c).indicator (fun w => ‖deriv S w‖ₑ) (circleMap z t θ) * ENNReal.ofReal t) +
        ∑ i ∈ s, ediam (S '' e i) := by
  refine ediam_le ?_
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
  rcases eq_or_ne (S p) (S q) with h | hpq
  · rw [h, edist_self]; exact zero_le
  have hn : 0 < ‖S q - S p‖ := norm_pos_iff.2 (sub_ne_zero.2 hpq.symm)
  set u : ℂ := (S q - S p) / ‖S q - S p‖ with hu
  have hu1 : ‖u‖ = 1 := by
    rw [hu, norm_div, Complex.norm_real, norm_norm, div_self hn.ne']
  set γ : ℝ → ℂ := circleMap z t with hγ
  have hγs : ∀ θ, γ θ ∈ sphere z t := fun θ => circleMap_mem_sphere z ht.le θ
  set φ : ℝ → ℝ := fun θ => proj u (S (γ θ)) with hφ
  have hφc : Continuous φ := (lip_proj hu1).continuous.comp (hS.comp_continuous (continuous_circleMap z t) hγs)
  have hdist : proj u (S q) - proj u (S p) = ‖S q - S p‖ := by
    rw [proj, proj, ← Complex.sub_re, ← mul_sub, hu, map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div,
      ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, ← Complex.ofReal_div, Complex.ofReal_re, pow_two,
      mul_div_assoc, div_self hn.ne', mul_one]
  -- the arc
  set I := Ioo (-Real.pi) Real.pi with hI
  have hsurj : ∀ w ∈ sphere z t, ∃ θ ∈ Icc (-Real.pi) Real.pi, γ θ = w := by
    intro w hw
    have h1 : w ∈ range (circleMap z t) := by rw [range_circleMap, abs_of_pos ht]; exact hw
    obtain ⟨θ, hθ⟩ := h1
    have hper : Function.Periodic (circleMap z t) (2 * Real.pi) := periodic_circleMap z t
    obtain ⟨θ', hθ', h2⟩ := hper.exists_mem_Ico Real.two_pi_pos θ (-Real.pi)
    refine ⟨θ', ⟨hθ'.1, by linarith [hθ'.2]⟩, ?_⟩
    rw [hγ, ← h2, hθ]
  obtain ⟨a, ha, hap⟩ := hsurj p hp
  obtain ⟨b, hb, hbq⟩ := hsurj q hq
  have hsub : Icc (φ a) (φ b) ⊆ φ '' I ∪ {φ (-Real.pi), φ Real.pi} := by
    have h1 := (isPreconnected_Icc.image φ hφc.continuousOn).ordConnected.out (mem_image_of_mem φ ha) (mem_image_of_mem φ hb)
    refine h1.trans ?_
    rintro _ ⟨θ, hθ, rfl⟩
    rcases eq_or_lt_of_le hθ.1 with h | h
    · right; left; rw [← h]
    rcases eq_or_lt_of_le hθ.2 with h' | h'
    · right; right; rw [h']; rfl
    · exact Or.inl ⟨θ, ⟨h, h'⟩, rfl⟩
  have hvol : edist (S p) (S q) ≤ volume (φ '' I) := by
    have h1 : edist (S p) (S q) = volume (Icc (φ a) (φ b)) := by
      rw [Real.volume_Icc, edist_dist, dist_comm, dist_eq_norm, ← hdist]
      simp only [hφ, hap, hbq]
    rw [h1]
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    rw [(Set.toFinite {φ (-Real.pi), φ Real.pi}).measure_zero, add_zero]
  set V : Set ℝ := γ ⁻¹' (G \ c) with hV
  have hVo : IsOpen V := hG.preimage (continuous_circleMap z t)
  have hcov : φ '' I ⊆ φ '' (I ∩ V) ∪ ⋃ i ∈ s, proj u '' (S '' e i) := by
    rintro _ ⟨θ, hθ, rfl⟩
    by_cases h : θ ∈ V
    · exact Or.inl ⟨θ, ⟨hθ, h⟩, rfl⟩
    · right
      have h1 : γ θ ∈ c := by
        by_contra h2
        exact h ⟨hs (hγs θ), h2⟩
      obtain ⟨i, hi, h2⟩ := mem_iUnion₂.1 (he ⟨h1, hγs θ⟩)
      exact mem_iUnion₂.2 ⟨i, hi, S (γ θ), ⟨γ θ, h2, rfl⟩, rfl⟩
  refine hvol.trans ((measure_mono hcov).trans ((measure_union_le _ _).trans (add_le_add ?_ ?_)))
  · -- the length
    have hder : ∀ θ ∈ I ∩ V, HasDerivWithinAt φ ((starRingEnd ℂ u * (deriv S (γ θ) * (circleMap 0 t θ * Complex.I))).re) (I ∩ V) θ := by
      intro θ hθ
      have h1 : HasDerivAt S (deriv S (γ θ)) (γ θ) := (hd.differentiableAt (hG.mem_nhds hθ.2)).hasDerivAt
      have h2 : HasDerivAt (fun θ => S (γ θ)) (deriv S (γ θ) * (circleMap 0 t θ * Complex.I)) θ :=
        HasDerivAt.comp_of_eq θ h1 (hasDerivAt_circleMap z t θ) rfl
      have h3 := (h2.const_mul (starRingEnd ℂ u))
      have h4 : HasDerivAt (fun θ => (starRingEnd ℂ u * S (γ θ)).re)
          ((starRingEnd ℂ u * (deriv S (γ θ) * (circleMap 0 t θ * Complex.I))).re) θ := by
        have := (Complex.reCLM.hasFDerivAt (x := starRingEnd ℂ u * S (γ θ))).comp_hasDerivAt θ h3
        exact this
      exact h4.hasDerivWithinAt
    have hm : MeasurableSet (I ∩ V) := measurableSet_Ioo.inter hVo.measurableSet
    have h5 := addHaar_image_le_lintegral_abs_det_fderiv volume hm (fun θ hθ => (hder θ hθ).hasFDerivWithinAt)
    refine h5.trans ?_
    rw [← lintegral_indicator hm, ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_mono fun θ => ?_
    by_cases hθ : θ ∈ I ∩ V
    · rw [indicator_of_mem hθ, indicator_of_mem hθ.1, indicator_of_mem (show circleMap z t θ ∈ G \ c from hθ.2)]
      rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [ContinuousLinearMap.det_toSpanSingleton]
      refine (Complex.abs_re_le_norm _).trans (le_of_eq ?_)
      rw [norm_mul, norm_mul, norm_mul, RCLike.norm_conj, hu1, Complex.norm_I, norm_circleMap_zero, abs_of_pos ht]
      ring
    · rw [indicator_of_notMem hθ]; exact zero_le
  · refine (measure_biUnion_finset_le s _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (Real.volume_le_diam _).trans ?_
    simpa using (lip_proj hu1).ediam_image_le (S '' e i)

end CriticalFK.P302
