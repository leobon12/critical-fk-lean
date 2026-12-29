import CriticalFK.P60MobiusLimit

/-! The value of the circle reading in a conformal chart: the reading of the reference field along the image
curve plus the circle average of the regular part, with a bound of the first term which is uniform in the
centre. -/

noncomputable section
open MeasureTheory Set Filter Topology Metric QuantumZipper LQGMetric
open scoped ENNReal NNReal Classical Distributions
namespace CriticalFK.P240
open IGBlueprint IGBlueprint.Lib N76_1Fin N76_1CircleIndex N76_1ZeroWidth N76_1ChartIndex P60
open SmallGammaGeodesics.MeasPair

variable {U V : Window} {F : ℂ → ℂ} {z z₀ : ℂ} {r t R : ℝ}

/-- The readings of a compact family of image circles are bounded. -/
theorem family_reading_bound {h : Fld U} (hh : ChartGood h) (A : AnalyticCircles F z₀ r)
    (ht : 0 < t) (htδ : t ≤ A.delta) (hr : 0 < r) (hF : DifferentiableOn ℂ F (points V))
    (hi : InjOn F (points V)) (hKV : cthickening t (sphere z₀ r) ⊆ points V)
    (hm : MapsTo F (cthickening t (sphere z₀ r)) (points U)) :
    ∃ M : ℝ, ∀ a : Disk, |rawRead h (familyCurve A ht.le htδ a)| ≤ M := by
  obtain ⟨i, B, k, l, hg, -⟩ := family_parameters A ht htδ hr hF hi hKV hm
  obtain ⟨M, -, hM⟩ := class_control hh i B k l
  have hc := familyCurve_continuous A ht.le htδ
  have hf : Continuous (fun a => rawRead h (familyCurve A ht.le htδ a)) := by
    refine Metric.continuous_iff.2 fun a ε hε => ?_
    obtain ⟨δ, hδ, hd⟩ := (hM 0).1 ε hε
    obtain ⟨η, hη, hηc⟩ := Metric.continuous_iff.1 hc a δ hδ
    exact ⟨η, hη, fun a' ha' => hd _ (hg a' _ (aa_pos k) le_rfl)
      _ (hg a _ (aa_pos k) le_rfl) (hηc a' ha')⟩
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact ⟨C, fun a => hC a trivial⟩

/-- `family_bumps_tendsto` with the value of the limit. -/
theorem family_bumps_value {h : Fld U} (hh : ChartGood h)
    (A : AnalyticCircles F z r) (ht : 0 < t) (htδ : t ≤ A.delta) (hr : 0 < r)
    (hF : DifferentiableOn ℂ F (points V)) (hi : InjOn F (points V))
    (hKV : cthickening t (sphere z r) ⊆ points V)
    (hm : MapsTo F (cthickening t (sphere z r)) (points U))
    (hR : GaussianLQG.circleMeasure z r (closedBall 0 R)ᶜ = 0)
    (φ : ℕ → Test V) (ψ : ℕ → Test U)
    (hφ : ∀ᶠ n in atTop, ∀ w, φ n w = bumpMeas n (GaussianLQG.circleMeasure z r) R w)
    (hψs : ∀ᶠ n in atTop, tsupport (ψ n : ℂ → ℝ) ⊆ F '' tsupport (φ n : ℂ → ℝ))
    (hp : ∀ n, ∀ a : ℂ → ℝ, ∫ w, a w * ψ n w = ∫ w, a (F w) * φ n w) :
    Tendsto (fun n => h (ψ n)) atTop (𝓝 (rawRead h (familyCurve A ht.le htδ diskZero))) := by
  obtain ⟨i, B, k, l, hg, hbuf⟩ := family_parameters A ht htδ hr hF hi hKV hm
  have hscale : Tendsto (fun n : ℕ => (2 : ℝ)⁻¹ ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine chart_family_tendsto hh ht i B k l _ (familyCurve_continuous A ht.le htδ) hg
    _ (familyEval_measurable A ht.le htδ) (fun _ _ => rfl) ψ ?_ ?_
  · filter_upwards [hφ, hψs, hscale.eventually (Iio_mem_nhds ht)] with n hn hs hnt
    apply hs.trans
    rintro _ ⟨w, hw, rfl⟩
    apply buffer_sub_carrier (aa_pos k) (hbuf _ ?_)
    have he : (φ n : ℂ → ℝ) = bumpMeas n (GaussianLQG.circleMeasure z r) R := funext hn
    rw [he] at hw
    exact cthickening_mono hnt.le _ (bumpMeas_support (circleMeasure_sphere hr) hR n hw)
  · filter_upwards [hφ, hscale.eventually (Iio_mem_nhds ht)] with n hn hnt
    intro a ha ⟨C, hC⟩
    exact family_pushed_average A hF hr ht htδ hKV hnt.le hR (φ n) hn (ψ n) (hp n) ha hC

/-- `regular_bumps_tendsto` with the value of the limit. -/
theorem regular_bumps_value {b : ℂ → ℝ} (hb : ContinuousOn b (points V))
    (hr : 0 < r) (hV : sphere z r ⊆ points V)
    (hR : GaussianLQG.circleMeasure z r (closedBall 0 R)ᶜ = 0)
    (φ : ℕ → Test V)
    (hφ : ∀ᶠ n in atTop, ∀ w, φ n w = bumpMeas n (GaussianLQG.circleMeasure z r) R w) :
    Tendsto (fun n => ∫ w, b w * φ n w) atTop (𝓝 (Real.circleAverage b z r)) := by
  obtain ⟨δ, hδ, G, hG⟩ := continuous_extension V.isOpen hb (isCompact_sphere z r) hV
  have hs : Tendsto (fun n : ℕ => (2 : ℝ)⁻¹ ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have he : Real.circleAverage b z r = Real.circleAverage G z r := by
    apply Real.circleAverage_congr_sphere
    rw [abs_of_pos hr]
    exact fun w hw => (hG (self_subset_thickening hδ _ hw)).symm
  rw [he]
  refine (CircleAvg.tendsto_mollAvg_ofCont G r z).congr' ?_
  filter_upwards [hφ, hs.eventually (Iio_mem_nhds hδ)] with n hn hnd
  have hp : ∫ w, b w * φ n w = ∫ w, G w * bumpMeas n (GaussianLQG.circleMeasure z r) R w := by
    apply integral_congr_ae (ae_of_all _ fun w => ?_)
    rw [hn]
    by_cases hw : w ∈ tsupport (bumpMeas n (GaussianLQG.circleMeasure z r) R : ℂ → ℝ)
    · rw [hG (cthickening_subset_thickening' hδ hnd _
        (bumpMeas_support (circleMeasure_sphere hr) hR n hw))]
    · rw [image_eq_zero_of_notMem_tsupport hw, mul_zero, mul_zero]
  rw [hp, ← N25_2.regular_apply (G.continuous.locallyIntegrable.locallyIntegrableOn _),
    pairing_bumpMeas n hR, regular_ofCont]
  exact (GaussianLQG.integral_circleMeasure z r
    (((map_continuous (ofCont G)).comp (continuous_bumpTest n)).aestronglyMeasurable)).symm

/-- The family seen from another centre. -/
def recentre (A : AnalyticCircles F z₀ r) (z : ℂ) (δ : ℝ) (hδ : 0 < δ)
    (hz : ‖z - z₀‖ + δ ≤ A.delta) : AnalyticCircles F z r :=
  have hs : closedBall z δ ⊆ closedBall z₀ A.delta :=
    closedBall_subset_closedBall' (by rw [dist_eq_norm]; linarith)
  ⟨A.orientation, δ, A.radius, hδ, A.radius_gt, A.extend,
    A.continuous.mono (prod_mono hs subset_rfl), fun v hv => A.analytic v (hs hv),
    fun v hv => A.agrees v (hs hv)⟩

/-- The circle average of a plane field, near a circle where it is the pullback of a field with chart
readings plus a continuous function. -/
theorem circle_value {g : Fld U} {h : PlaneField} {b : ℂ → ℝ} (hg : ChartGood g)
    (hb : ContinuousOn b (points V)) (hF : DifferentiableOn ℂ F (points V))
    (hi : InjOn F (points V)) (hm : MapsTo F (points V) (points U))
    (hk : restrictField V h = pullAdd V F b g)
    (A : AnalyticCircles F z₀ r) (ht : 0 < t) (htδ : t ≤ A.delta) (hr : 0 < r)
    (hz : ‖z - z₀‖ < t) (hV : sphere z r ⊆ points V) :
    ∃ a : Disk, circleAvg h r z =
      rawRead g (familyCurve A ht.le htδ a) + Real.circleAverage b z r := by
  obtain ⟨δ, hδ, hdV⟩ := (isCompact_sphere z r).exists_cthickening_subset_open V.isOpen hV
  let s := min δ (t - ‖z - z₀‖)
  have hs : 0 < s := lt_min hδ (sub_pos.2 hz)
  have hsV : cthickening s (sphere z r) ⊆ points V := (cthickening_mono (min_le_left _ _) _).trans hdV
  let A' := recentre A z s hs (by have := min_le_right δ (t - ‖z - z₀‖); linarith)
  obtain ⟨R, hR⟩ := (GaussianLQG.isRegular_circleMeasure z hr).2.1
  let φ : ℕ → Test V := fun n => localTest V (bumpMeas n (GaussianLQG.circleMeasure z r) R)
  obtain ⟨P, p1, p2, p3, p4⟩ := N4_6FieldCompose.pullAdd_rule hF hi hm hb
  have hφ : ∀ᶠ n in atTop, ∀ w, φ n w = bumpMeas n (GaussianLQG.circleMeasure z r) R w :=
    (circle_test_eventually hr hV hR).mono fun n hn w => congrArg (fun q : PlaneTest => q w) hn
  have hsup : ∀ᶠ n in atTop, tsupport (P (φ n) : ℂ → ℝ) ⊆ F '' tsupport (φ n : ℂ → ℝ) := by
    filter_upwards [hφ] with n hn
    exact (N76_1PushedTest.push_properties hF hi (φ n) (P (φ n)) (p1 _) (p4 _)
      (fun a => p3 a _) (fun w => by rw [hn]; exact bumpMeas_nonneg _ _ _ _)
      (by simp_rw [hn]; rw [integral_bumpMeas, probReal_univ])).1
  have h1 := family_bumps_value hg A' hs le_rfl hr hF hi hsV (hm.mono_left hsV) hR φ
    (fun n => P (φ n)) hφ hsup (fun n a => p3 a _)
  have h2 := regular_bumps_value hb hr hV hR φ hφ
  have h3 : Tendsto (fun n => restrictField V h (φ n)) atTop
      (𝓝 (rawRead g (familyCurve A' hs.le le_rfl diskZero) + Real.circleAverage b z r)) := by
    refine (h1.add h2).congr fun n => ?_
    rw [hk, p2]
  have hEq : ∀ᶠ n in atTop, restrictField V h (φ n) = CircleAvg.mollAvg h n z r := by
    filter_upwards [circle_test_eventually hr hV hR] with n hn
    rw [MoT.S03F1.restrict_eval le_top]
    have heq : asTest ⊤ (φ n) = bumpMeas n (GaussianLQG.circleMeasure z r) R := by
      ext w
      rw [MoT.S03F1.asTest_apply le_top]
      exact congrArg (fun φ : PlaneTest => φ w) hn
    rw [heq, pairing_bumpMeas n hR]
    exact GaussianLQG.integral_circleMeasure z r
      (((map_continuous h).comp (continuous_bumpTest n)).aestronglyMeasurable)
  have hv := CircleAvg.circleAvg_eq_of_tendsto (h3.congr' hEq)
  have ha : ‖t⁻¹ • (z - z₀)‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 ht), inv_mul_le_iff₀ ht, mul_one]
    exact hz.le
  refine ⟨⟨t⁻¹ • (z - z₀), mem_closedBall_zero_iff.2 ha⟩, ?_⟩
  rw [hv]
  congr 2
  ext u
  change A.extend (z + s • (0 : ℂ)) u.val = A.extend (z₀ + t • (t⁻¹ • (z - z₀))) u.val
  rw [smul_zero, add_zero, smul_smul, mul_inv_cancel₀ ht.ne', one_smul, add_sub_cancel]

end CriticalFK.P240
