import CriticalFK.P1188Read
import CriticalFK.P1188Det
import CriticalFK.P1152Sleeve

/-! P1188, deterministic: the countable readings of a mean which is bounded
and harmonic in `Q ⊓ E` give its open-arc trace in EVERY extended chart. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory Metric InnerProductSpace IGBlueprint
open scoped Classical
namespace CriticalFK.P1188
open S10 P205 P801 MoT.S05M2 IGBlueprint.Lib.N79_1Cmn

theorem mem_onSphere {X : Window} {z : ℂ} : pt z ∈ onSphere X ↔ z ∈ points X :=
  OnePoint.coe_injective.mem_set_image

/-- The mean minus the height, read in the disk through `T`. -/
def disked (O : Set ℂ) (v : ℂ → ℝ) (e : ℝ) (T : ℂ → ℂ) : ℂ → ℝ :=
  (ball (0:ℂ) 1).indicator fun w => O.indicator v (T w) - e

variable {O : Set ℂ} {v : ℂ → ℝ} {e K : ℝ} {T : ℂ → ℂ}

theorem disked_measurable (hO : IsOpen O) (hv : HarmonicOnNhd v O)
    (hT : ContinuousOn T (ball 0 1)) : Measurable (disked O v e T) := by
  have hum : Measurable (O.indicator v) :=
    (show ContinuousOn v O from fun y hy => (hv y hy).1.continuousAt.continuousWithinAt)
      |>.measurable_piecewise continuousOn_const hO.measurableSet
  have h1 : Measurable ((ball (0:ℂ) 1).indicator T) :=
    hT.measurable_piecewise continuousOn_const measurableSet_ball
  have h2 : disked O v e T = (ball (0:ℂ) 1).indicator
      fun w => O.indicator v ((ball (0:ℂ) 1).indicator T w) - e := by
    funext w
    by_cases hw : w ∈ ball (0:ℂ) 1
    · simp only [disked, indicator_of_mem hw]
    · simp only [disked, indicator_of_notMem hw]
  rw [h2]
  exact ((hum.comp h1).sub_const e).indicator measurableSet_ball

theorem disked_bound (hK : ∀ z ∈ O, |v z| ≤ K) (w : ℂ) : |disked O v e T w| ≤ |K| + |e| := by
  by_cases hw : w ∈ ball (0:ℂ) 1
  · rw [disked, indicator_of_mem hw]
    refine (abs_sub _ _).trans (add_le_add_left ?_ _)
    by_cases hy : T w ∈ O
    · rw [indicator_of_mem hy]; exact (hK _ hy).trans (le_abs_self K)
    · rw [indicator_of_notMem hy, abs_zero]; exact abs_nonneg K
  · rw [disked, indicator_of_notMem hw, abs_zero]; positivity

theorem disked_integral (hO : IsOpen O) (hv : HarmonicOnNhd v O)
    (hT : ContinuousOn T (ball 0 1)) (hK : ∀ z ∈ O, |v z| ≤ K)
    (n : ℕ) {ψ : ℝ → ℝ} (hψ : AngularTest ψ) :
    ∫ w, sleeveDensity n ψ w * disked O v e T w =
      (∫ w, sleeveDensity n ψ w * O.indicator v (T w)) - e * ∫ t, ψ t := by
  have hdi : Integrable (sleeveDensity n ψ) :=
    (density_smooth n hψ).continuous.integrable_of_hasCompactSupport
      ((sleeve_compact n).of_isClosed_subset (isClosed_tsupport _) (density_tsupport n ψ))
  have hsplit : ∀ w, sleeveDensity n ψ w * disked O v e T w =
      sleeveDensity n ψ w * O.indicator v (T w) - sleeveDensity n ψ w * e := fun w => by
    by_cases hw : w ∈ ball (0:ℂ) 1
    · rw [disked, indicator_of_mem hw]; ring
    · rw [density_off fun h => hw (sleeve_sub n h)]; ring
  have hi1 : Integrable fun w => sleeveDensity n ψ w * disked O v e T w :=
    hdi.mul_bdd (c := |K| + |e|) (disked_measurable hO hv hT).aestronglyMeasurable
      (Eventually.of_forall (disked_bound hK))
  have hi2 : Integrable fun w => sleeveDensity n ψ w * O.indicator v (T w) := by
    refine (hi1.add (hdi.mul_const e)).congr (Eventually.of_forall fun w => ?_)
    simp only [Pi.add_apply, hsplit]; ring
  rw [← P1133.sleeve_const n hψ e]
  simp only [hsplit]
  exact integral_sub hi2 (hdi.mul_const e)

theorem integral_indicator_test {U : Window} (φ : Test U) (h : tsupport φ ⊆ O) :
    ∫ y, v y * φ y = ∫ y, O.indicator v y * φ y := by
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ O
  · simp only [indicator_of_mem hy]
  · simp only [image_eq_zero_of_notMem_tsupport fun h' => hy (h h'), mul_zero]

/-- In the normalized chart the bounded mean tends to the height at every
boundary point, except at the branch point, near which the chart is in `Q`. -/
theorem chart_point {U E Q : Window} (hEU : E ≤ U) (hE : S43.BoundedDisk E)
    {g : Fld U} (hv : Harmonic (points (Q ⊓ E)) v) (hK : ∀ z ∈ points (Q ⊓ E), |v z| ≤ K)
    (hg : ∀ φ : Test U, tsupport φ ⊆ points (Q ⊓ E) → g φ = ∫ z, v z * φ z)
    (hr : Reads E e g) {m : ℕ} (hz : rationalPoint m ∈ points E)
    {θ R : ℝ} (hθ : θ ∈ Ioo (-Real.pi) Real.pi) (hR : 0 < R)
    (hQ : ∀ w ∈ ball (0:ℂ) 1, ‖w - cis θ‖ < R → rmap E (rationalPoint m) w ∈ points Q) :
    Tendsto (disked (points (Q ⊓ E)) v e (rmap E (rationalPoint m))) (𝓝[ball 0 1] (cis θ))
      (𝓝 0) := by
  set z := rationalPoint m with hzdef
  set O := points (Q ⊓ E) with hOdef
  have hO : IsOpen O := (Q ⊓ E).isOpen
  have hd := P38.boundedDisk_disky hE hz
  have hf := (rmap_norm hd).1
  rw [P38.boundedDisk_component hE hz] at hf
  have hT : ContinuousOn (rmap E z) (ball 0 1) := hf.1.continuousOn
  have hTO : ∀ w ∈ ball (0:ℂ) 1, ‖w - cis θ‖ < R → rmap E z w ∈ O := fun w hw hw' =>
    ⟨hQ w hw hw', hf.2.mapsTo hw⟩
  -- a rational arc
  obtain ⟨δ, hδ, hδR⟩ := Metric.continuousAt_iff.1 (cis_continuous.continuousAt (x := θ)) (R / 2)
    (by linarith)
  obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (show max (-Real.pi) (θ - δ) < θ from
    max_lt hθ.1 (by linarith))
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show θ < min Real.pi (θ + δ) from
    lt_min hθ.2 (by linarith))
  have harc : ∀ t ∈ Icc (p:ℝ) q, ‖cis t - cis θ‖ < R / 2 := fun t ht => by
    rw [← dist_eq_norm]
    refine hδR ?_
    rw [Real.dist_eq, abs_lt]
    constructor
    · linarith [ht.1, (le_max_right _ _).trans_lt hp1]
    · linarith [ht.2, hq2.trans_le (min_le_right _ _)]
  have hFm := disked_measurable (e := e) hO hv hT
  have hFK := disked_bound (e := e) (T := rmap E z) hK
  refine point_limit hFm hFK ((le_max_left _ _).trans_lt hp1) hp2 hq1
    (hq2.trans_le (min_le_left _ _)) hR (fun w hw => ?_) ?_
  · have h1 : HarmonicAt (fun w => v (rmap E z w) - e) w :=
      (Lib.N80GreenDisk.harmonicAt_comp (u := v) (T := rmap E z)
        (hv _ (hTO w hw.1 (mem_ball_iff_norm.1 hw.2)))
        (hf.1.analyticAt (isOpen_ball.mem_nhds hw.1))).sub (harmonicAt_const e)
    refine (harmonicAt_congr_nhds ?_).1 h1
    filter_upwards [(isOpen_ball.inter isOpen_ball).mem_nhds hw] with y hy
    rw [disked, indicator_of_mem hy.1,
      indicator_of_mem (hTO y hy.1 (mem_ball_iff_norm.1 hy.2))]
  -- the countable tests
  have hcount : ∀ χ ∈ tests, tsupport χ ⊆ Icc (p:ℝ) q →
      Tendsto (fun n => ∫ w, sleeveDensity n χ w * disked O v e (rmap E z) w) atTop (𝓝 0) := by
    intro χ hχ hχs
    have ha := tests_angular χ hχ
    have h1 := (hr m hd χ hχ).sub_const (e * ∫ t, χ t)
    rw [sub_self] at h1
    refine h1.congr' ?_
    filter_upwards [width_eventually (show 1 - R / 2 < 1 by linarith)] with n hn
    obtain ⟨e1, e2, -⟩ := chartField_sleeve hEU hE hz ha n g
    have hch := rinv_chart hE hz
    have hpatch : ∀ w ∈ P1133.patch n χ 0, w ∈ ball (0:ℂ) 1 ∧ rmap E z w ∈ O := by
      rintro _ ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩
      have hs1 := hs.1
      have hs2 := hs.2
      simp only at hs1 hs2 ht ⊢
      have hw := width_pos n
      have hw' := width_le n
      have hs0 : 0 ≤ s := by linarith
      have hsn : ‖(s : ℂ)‖ = s := by rw [Complex.norm_real, Real.norm_of_nonneg hs0]
      rw [show cis 0 = 1 by simp [cis], one_mul]
      have hb : ((s : ℂ) * cis t) ∈ ball (0:ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, hsn, cis_norm]; linarith
      refine ⟨hb, hTO _ hb ?_⟩
      have h3 : (s : ℂ) * cis t - cis θ = ((s - 1 : ℝ) : ℂ) * cis t + (cis t - cis θ) := by
        push_cast; ring
      rw [h3]
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_mul, cis_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
      linarith [harc t (hχs ht)]
    have hS : P1133.patch n χ 0 ⊆ rinv E z '' points E := fun w hw =>
      ⟨rmap E z w, (hpatch w hw).2.2, (rinv_props hd).2.1 w (hpatch w hw).1⟩
    obtain ⟨-, -, h3⟩ := pull_test hch.diff hch.inj (density_smooth n ha)
      (P1133.patch_compact n ha 0) (fun w hw => by
        simpa [cis] using P1133.density_patch n χ 0 hw) hS
    have hsup : tsupport (pull E (rinv E z) (sleeveDensity n χ)) ⊆ O := by
      refine h3.trans ?_
      rintro _ ⟨w, hw, rfl⟩
      have h4 : back E (rinv E z) w = rmap E z w := by
        conv_lhs => rw [← (rinv_props hd).2.1 w (hpatch w hw).1]
        exact back_chart hch.inj (hpatch w hw).2.2
      rw [h4]
      exact (hpatch w hw).2
    obtain ⟨P, -, hP, hi, -⟩ := chartField_rule hEU hd
    have h5 : tsupport (asTest U (pull E (rinv E z) (sleeveDensity n χ))) ⊆ O := by
      rw [e2]; exact hsup
    have h6 : ∫ y, O.indicator v y * asTest U (pull E (rinv E z) (sleeveDensity n χ)) y =
        ∫ w, O.indicator v (rmap E z w) * sleeveTest n χ w := by
      rw [e2, integral_pull hch.diff hch.inj _ _ fun w hw => ?_]
      · refine integral_congr_ae (Eventually.of_forall fun w => ?_)
        simp only [sleeveTest_apply n χ ha]
        by_cases hw : w ∈ sleeve n
        · have hwb : w ∈ ball (0:ℂ) 1 := sleeve_sub n hw
          have h4 : back E (rinv E z) w = rmap E z w := by
            conv_lhs => rw [← (rinv_props hd).2.1 w hwb]
            exact back_chart hch.inj (hf.2.mapsTo hwb)
          rw [h4]
        · rw [density_off hw, mul_zero, mul_zero]
      · refine density_off fun h => hw ?_
        exact ⟨rmap E z w, hf.2.mapsTo (sleeve_sub n h), (rinv_props hd).2.1 w (sleeve_sub n h)⟩
    rw [disked_integral hO hv hT hK n ha, e1, hg _ h5, integral_indicator_test _ h5, h6]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only [sleeveTest_apply n χ ha, mul_comm]
  -- density
  intro ψ hψ hs
  rw [Metric.tendsto_atTop]
  intro ε hε
  set L := volume.real (Icc (p:ℝ) q) * (|K| + |e|) with hL
  have hL0 : 0 ≤ L := by positivity
  obtain ⟨χ, hχ, hχs, hnear⟩ := tests_dense p q ψ hψ hs (ε / (2 * (L + 1))) (by positivity)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (hcount χ hχ hχs) (ε / 2) (by linarith)
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  have h2 := sleeve_near hFm hFK hψ (tests_angular χ hχ) hs hχs hnear n
  rw [Real.dist_eq, sub_zero] at h1 ⊢
  have h3 : volume.real (Icc (p:ℝ) q) * (ε / (2 * (L + 1)) * (|K| + |e|)) ≤ ε / 2 := by
    have : volume.real (Icc (p:ℝ) q) * (ε / (2 * (L + 1)) * (|K| + |e|)) =
        ε / 2 * (L / (L + 1)) := by rw [hL]; field_simp
    rw [this]
    refine mul_le_of_le_one_right (by linarith) ?_
    rw [div_le_one (by linarith)]
    linarith
  have h4 := abs_sub_abs_le_abs_sub (∫ w, sleeveDensity n ψ w * disked O v e (rmap E z) w)
    (∫ w, sleeveDensity n χ w * disked O v e (rmap E z) w)
  linarith

end CriticalFK.P1188
