import CriticalFK.P60PullLimit
import CriticalFK.P60Circle

noncomputable section
open MeasureTheory Set Filter Topology Metric LQGMetric
open scoped ENNReal NNReal Classical Distributions
namespace CriticalFK.P60
open IGBlueprint IGBlueprint.Lib N76_1Fin SmallGammaGeodesics.MeasPair

theorem ae_affine_gap (a b : ℂ) (hab : a ≠ 0 ∨ b ≠ 0) (r : ℝ) :
    ∀ᵐ z ∂(volume : Measure ℂ), ‖a * z + b‖ ≠ ‖a‖ * r := by
  by_cases ha : a = 0
  · subst a
    exact ae_of_all _ fun z => by simpa using hab.resolve_left (not_ne_iff.mpr rfl)
  · have hs : ∀ᵐ z ∂(volume : Measure ℂ), z ∉ sphere (-b / a) r :=
      ae_iff.mpr (by simpa only [not_not, ofPred_mem_eq] using
        (volume : Measure ℂ).addHaar_sphere (-b / a) r)
    filter_upwards [hs] with z hz
    have he : a * z + b = a * (z - (-b / a)) := by field_simp; ring
    rw [he, norm_mul]
    intro heq
    exact hz ((mem_sphere).2 (by
      rw [dist_eq_norm]
      exact mul_left_cancel₀ (norm_ne_zero_iff.2 ha) heq))

theorem affine_ne_on_circle {a b z : ℂ} {r : ℝ}
    (hgap : ‖a * z + b‖ ≠ ‖a‖ * r) :
    ∀ w ∈ sphere z r, a * w + b ≠ 0 := by
  intro w hw he
  apply hgap
  have he' : a * z + b = a * (z - w) := by linear_combination he
  rw [he', norm_mul, ← dist_eq_norm, dist_comm, mem_sphere.1 hw]

theorem mobius_reading {q : ℝ} {f : ST3.Sphere ≃ₜ ST3.Sphere}
    {H h : PlaneField} (hH : SphereChart H) (hf : ST2.IsMobius f)
    (hh : ST2.FieldTransform q f h H) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ z ∂(volume : Measure ℂ), Tendsto (fun n => CircleAvg.mollAvg h n z r) atTop
      (𝓝 (circleAvg h r z)) := by
  obtain ⟨a, b, c, d, hd, hf⟩ := hf
  have hab : a ≠ 0 ∨ b ≠ 0 := by by_contra he; simp only [not_or, not_ne_iff] at he; simp [he.1, he.2] at hd
  have hcd : c ≠ 0 ∨ d ≠ 0 := by by_contra he; simp only [not_or, not_ne_iff] at he; simp [he.1, he.2] at hd
  filter_upwards [ae_affine_gap a b hab r, ae_affine_gap c d hcd r] with z hnum hden
  let F := P10.mobiusLocal a b c d
  let W : Window := ⟨{w : ℂ | c * w + d ≠ 0 ∧ a * w + b ≠ 0},
    (isOpen_ne.preimage (by fun_prop)).inter (isOpen_ne.preimage (by fun_prop))⟩
  have hW : points W ⊆ points (P10.mobiusWindow c d) := fun w hw => hw.1
  have hconf := P10.mobiusLocal_conf a b c d hd
  have hF : DifferentiableOn ℂ F (points W) := hconf.diff.mono hW
  have hi : InjOn F (points W) := hconf.inj.mono hW
  have hcircle : sphere z r ⊆ points W := fun w hw =>
    ⟨affine_ne_on_circle hden w hw, affine_ne_on_circle hnum w hw⟩
  obtain ⟨δ, hδ, hK⟩ := (isCompact_sphere z r).exists_cthickening_subset_open W.isOpen hcircle
  have hcK : IsCompact (F '' cthickening δ (sphere z r)) :=
    (isCompact_sphere z r).cthickening.image_of_continuousOn (hF.continuousOn.mono hK)
  obtain ⟨C, hC⟩ := hcK.isBounded.subset_closedBall (0 : ℂ)
  obtain ⟨N, hN⟩ := exists_nat_gt C
  have hmK : MapsTo F (cthickening δ (sphere z r)) (points (chartBall N)) := by
    intro w hw
    change dist (F w) 0 < (N : ℝ) + 1
    have hb := hC (mem_image_of_mem F hw)
    exact lt_of_le_of_lt hb (by linarith)
  let V : Window := ⟨thickening δ (sphere z r), isOpen_thickening⟩
  have hVK : points V ⊆ cthickening δ (sphere z r) := thickening_subset_cthickening _ _
  have hVW : points V ⊆ points W := hVK.trans hK
  have hFV := hF.mono hVW
  have hiV := hi.mono hVW
  have hmV := hmK.mono_left hVK
  obtain ⟨A⟩ := mobius_analytic_circles a b c d z hr hden
  let t := min (δ / 2) A.delta
  have ht : 0 < t := lt_min (half_pos hδ) A.delta_pos
  have htδ : t ≤ A.delta := min_le_right _ _
  have hKV : cthickening t (sphere z r) ⊆ points V :=
    cthickening_subset_thickening' hδ ((min_le_left _ _).trans_lt (half_lt_self hδ)) _
  obtain ⟨g, e, hg, he, hec, hpatch⟩ := sphereChart_patch hH N
  have heF : ContinuousOn (fun w => e (F w)) (points V) :=
    hec.comp hFV.continuousOn (fun w hw => ⟨hmV hw, by
      change F w ≠ 0
      exact div_ne_zero (hVW hw).2 (hVW hw).1⟩)
  have hb : ContinuousOn (fun w => q * Real.log ‖deriv F w‖) (points V) :=
    continuousOn_const.mul ((hFV.deriv V.isOpen).continuousOn.norm.log
      (fun w hw => norm_ne_zero_iff.2
        (QuantumZipper.CA.deriv_ne_zero_of_injOn V.isOpen hFV hiV hw)))
  have htrans := hh (chartBall N) V F ⟨hFV, hiV, hmV⟩ (fun w hw => by
    rw [hf]
    change (if c * w + d = 0 then pole else pt (F w)) = pt (F w)
    rw [if_neg (hVW hw).1])
  obtain ⟨R, hR⟩ := (GaussianLQG.isRegular_circleMeasure z hr).2.1
  obtain ⟨L, hL⟩ := pull_limit hg he heF hb hpatch htrans hFV hiV hmV A ht htδ hr hKV hR
  have hcv : sphere z r ⊆ points V := self_subset_thickening hδ _
  have hEq : ∀ᶠ n in atTop, restrictField V h (localTest V
      (bumpMeas n (GaussianLQG.circleMeasure z r) R)) = CircleAvg.mollAvg h n z r := by
    filter_upwards [circle_test_eventually hr hcv hR] with n hn
    rw [MoT.S03F1.restrict_eval le_top]
    have heq : asTest ⊤ (localTest V (bumpMeas n (GaussianLQG.circleMeasure z r) R)) =
        bumpMeas n (GaussianLQG.circleMeasure z r) R := by
      ext w
      rw [MoT.S03F1.asTest_apply le_top]
      exact congrArg (fun φ : PlaneTest => φ w) hn
    rw [heq, pairing_bumpMeas n hR]
    exact GaussianLQG.integral_circleMeasure z r
      (((map_continuous h).comp (continuous_bumpTest n)).aestronglyMeasurable)
  have hlim := hL.congr' hEq
  rwa [CircleAvg.circleAvg_eq_of_tendsto hlim]

end CriticalFK.P60
