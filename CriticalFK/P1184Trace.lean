import CriticalFK.P1133Trace
import CriticalFK.P1081Records

/-! The local trace step of P1133 on a physical side of a wall. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Topology Metric InnerProductSpace IGBlueprint CriticalFK.S10
open scoped ContDiff Classical
namespace CriticalFK.P1184
open P205 P1133

/-- `P1133.transported_local` for a region `S` of the sphere, whose plane part is `E`. -/
theorem transported_side {f : SphereMap} {U E : Window} {S : Region}
    (hE : points E = pt ⁻¹' S) (hf : Extended f disc S)
    {θ R r' : ℝ} (hrR : r' < R)
    (hU : ∀ w : ℂ, ‖w‖ < 1 → ‖w - cis θ‖ < R → f (pt w) ∈ onSphere U)
    {ψ : ℝ → ℝ} (hψ : AngularTest ψ) (hs : ∀ t ∈ tsupport ψ, ‖cis t - 1‖ ≤ r') :
    ∀ᶠ n in atTop, tsupport (transportedSleeve U f θ n ψ) ⊆ points (U ⊓ E) ∧
      ∀ u : ℂ → ℝ, ∫ z, u z * transportedSleeve U f θ n ψ z =
        ∫ w, sleeveDensity n ψ w * u (localCoord f (cis θ * w)) := by
  filter_upwards [width_eventually (show 1 - (R - r') < 1 by linarith)] with n hn
  have hfl : ∀ {X : Window} {z : ℂ}, pt z ∈ onSphere X ↔ z ∈ points X := fun {X z} =>
    OnePoint.coe_injective.mem_set_image
  have hsub : points (U ⊓ E) ⊆ flat S := fun z hz => hE.subset hz.2
  have hd : DifferentiableOn ℂ (coord f) (points (U ⊓ E)) := (coord_diff hf).mono hsub
  have hi : InjOn (coord f) (points (U ⊓ E)) := (coord_inj hf).mono hsub
  set χ : ℂ → ℝ := fun w => sleeveDensity n ψ (cis (-θ) * w) with hχ
  have hχs : ContDiff ℝ (⊤ : ℕ∞) χ := (density_smooth n hψ).comp (contDiff_const.mul contDiff_id)
  have h0 : ∀ w ∉ patch n ψ θ, χ w = 0 := fun w hw => density_patch n ψ θ hw
  have hS : patch n ψ θ ⊆ coord f '' points (U ⊓ E) := by
    rintro _ ⟨⟨ρ, t⟩, ⟨hρ, ht⟩, rfl⟩
    have hw := width_pos n
    have hw' := width_le n
    have hρ0 : 0 ≤ ρ := by linarith [hρ.1]
    have hρn : ‖(ρ : ℂ)‖ = ρ := by rw [Complex.norm_real, Real.norm_of_nonneg hρ0]
    set w : ℂ := cis θ * ((ρ : ℂ) * cis t) with hwd
    have h1 : ‖w‖ < 1 := by
      rw [hwd, norm_cis_mul, norm_mul, hρn, cis_norm, mul_one]
      linarith [hρ.2]
    have h2 : ‖w - cis θ‖ < R := by
      have e : w - cis θ = cis θ * ((ρ : ℂ) * (cis t - 1) + ((ρ - 1 : ℝ) : ℂ)) := by
        rw [hwd]; push_cast; ring
      rw [e, norm_cis_mul]
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_mul, hρn, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith [hρ.2])]
      have h3 := hs t ht
      have h4 := hρ.1
      have h5 := hρ.2
      simp only at h4 h5
      nlinarith [norm_nonneg (cis t - 1)]
    obtain ⟨z, hz, hz'⟩ := hU w h1 h2
    have hzE : z ∈ points E := hE.symm.subset (show pt z ∈ S from hz' ▸ disc_in hf h1)
    exact ⟨z, ⟨hz, hzE⟩, coord_eq hf h1 hz'.symm⟩
  have hform : (fun z => if pt z ∈ f '' disc then
      sleeveDensity n ψ (cis (-θ) * coord f z) * ‖deriv (coord f) z‖ ^ 2 else 0) =
      Lib.N79_1Cmn.pull (U ⊓ E) (coord f) χ := by
    funext z
    rw [image_disc hf]
    unfold Lib.N79_1Cmn.pull
    by_cases hz : z ∈ points (U ⊓ E)
    · rw [indicator_of_mem hz, ite_eq_left (show pt z ∈ S from hsub hz)]
    · rw [indicator_of_notMem hz]
      split_ifs with hzE
      · have h1 : χ (coord f z) = 0 := h0 _ fun h => by
          obtain ⟨y, hy, hy'⟩ := hS h
          exact hz (coord_inj hf (hsub hy) hzE hy' ▸ hy)
        rw [show sleeveDensity n ψ (cis (-θ) * coord f z) = 0 from h1, zero_mul]
      · rfl
  obtain ⟨h1, h2, h3⟩ := Lib.N79_1Cmn.pull_test hd hi hχs (patch_compact n hψ θ) h0 hS
  have h3' := h3.trans (Lib.N79_1Cmn.back_sub hS)
  have h4 : ⇑(transportedSleeve U f θ n ψ) = Lib.N79_1Cmn.pull (U ⊓ E) (coord f) χ := by
    funext z
    rw [← hform] at h1 h2 h3' ⊢
    exact Lib.N4_7Inv.asTest_apply_of (V := U) _ h1 h2 (fun x hx => (h3' hx).1) z
  refine ⟨by rw [h4]; exact h3', fun u => ?_⟩
  simp only [h4]
  rw [Lib.N79_1Cmn.integral_pull hd hi u χ fun w hw => h0 w fun h => hw (hS h),
    ← integral_turn θ]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only [hχ, cis_neg_mul]
  by_cases hw : cis θ * w ∈ patch n ψ θ
  · obtain ⟨z, hz, hz'⟩ := hS hw
    rw [← hz', Lib.N79_1Cmn.back_chart hi hz, local_coord hf (hsub hz), mul_comm]
  · have h5 := density_patch n ψ θ hw
    rw [cis_neg_mul] at h5
    rw [h5, zero_mul, mul_zero]

/-- **The local boundary value on a physical side.** The side `S` may contain the
pole: only sleeves near the point, hence inside the plane window `U`, are used. -/
theorem trace_side {U E : Window} {S : Region} (hE : points E = pt ⁻¹' S) {g : Fld U}
    {v : ℂ → ℝ} {e : ℝ} (hJ : JordanDisk S) (hv : Harmonic (points (U ⊓ E)) v)
    (hg : ∀ φ : Test U, tsupport φ ⊆ points (U ⊓ E) → g φ = ∫ z, v z * φ z)
    (hvK : ∃ K : ℝ, ∀ z ∈ points (U ⊓ E), |v z| ≤ K)
    (ht : P1081.PhysicalBoundaryTrace U g S (onSphere U) e) {z : ℂ}
    (hzE : pt z ∈ frontier S) (hzU : z ∈ points U) :
    Tendsto v (𝓝[points (U ⊓ E)] z) (𝓝 e) := by
  obtain ⟨f, hf, hi⟩ := hJ
  obtain ⟨K, hK⟩ := hvK
  obtain ⟨θ, hθ⟩ := exists_angle hf hzE
  -- the arc around the point which lies in U
  have hUo : IsOpen (onSphere U) := OnePoint.isOpenEmbedding_coe.isOpenMap _ U.isOpen
  obtain ⟨R, hR0, hR1, hR⟩ : ∃ R : ℝ, 0 < R ∧ R ≤ 1 ∧
      ∀ w : ℂ, ‖w‖ ≤ 1 → ‖w - cis θ‖ < R → f (pt w) ∈ onSphere U := by
    have h1 := (chart_cont hf (cis θ) (mem_closedBall_zero_iff.2 (cis_norm θ).le)).eventually
      (hUo.mem_nhds (show f (pt (cis θ)) ∈ onSphere U from hθ ▸ mem_onSphere.2 hzU))
    obtain ⟨R, hR, h2⟩ := Metric.mem_nhdsWithin_iff.1 h1
    refine ⟨min R 1, lt_min hR one_pos, min_le_right _ _, fun w hw hw' => h2 ⟨?_, ?_⟩⟩
    · exact mem_ball_iff_norm.2 (hw'.trans_le (min_le_left _ _))
    · exact mem_closedBall_zero_iff.2 hw
  set O := points (U ⊓ E) with hO
  have hOo : IsOpen O := (U ⊓ E).isOpen
  have hOE : O ⊆ flat S := fun y hy => hE.subset hy.2
  have hfin : ∀ w : ℂ, ‖w‖ < 1 → ‖w - cis θ‖ < R → w ∈ finDisc f := fun w hw hw' => ⟨hw, fun h => by
    obtain ⟨y, -, hy⟩ := h ▸ hR w hw.le hw'
    exact OnePoint.coe_ne_infty y hy⟩
  -- the harmonic function in the disk, extended by zero
  set u : ℂ → ℝ := O.indicator v with hu
  have hvc : ContinuousOn v O := fun y hy => (hv y hy).1.continuousAt.continuousWithinAt
  have hum : Measurable u := hvc.measurable_piecewise continuousOn_const hOo.measurableSet
  have huK : ∀ y, |u y| ≤ |K| := fun y => by
    by_cases hy : y ∈ O
    · rw [hu, indicator_of_mem hy]; exact (hK y hy).trans (le_abs_self K)
    · rw [hu, indicator_of_notMem hy, abs_zero]; exact abs_nonneg K
  set T : ℂ → ℂ := fun w => localCoord f (cis θ * w) with hT
  have hTa : ∀ w, cis θ * w ∈ finDisc f → AnalyticAt ℂ T w := fun w h1 => by
    exact AnalyticAt.comp (g := localCoord f)
      ((local_diff hf).analyticAt ((finDisc_open hf).mem_nhds h1))
      (analyticAt_const.mul analyticAt_id)
  set F : ℂ → ℝ := (ball (0:ℂ) 1).indicator fun w => u (T w) - e with hF
  have hFm : Measurable F := by
    set A : Set ℂ := {w | cis θ * w ∈ finDisc f} with hA
    have hAo : IsOpen A := (finDisc_open hf).preimage (continuous_const.mul continuous_id)
    have h0 : Measurable (A.piecewise T fun _ => value pole) :=
      (show ContinuousOn T A from fun w hw =>
        (hTa w hw).continuousAt.continuousWithinAt).measurable_piecewise
        continuousOn_const hAo.measurableSet
    have h1 : Measurable ((ball (0:ℂ) 1).indicator T) := by
      have h3 : (ball (0:ℂ) 1).indicator T =
          (ball (0:ℂ) 1).indicator (A.piecewise T fun _ => value pole) := by
        funext w
        by_cases hw : w ∈ ball (0:ℂ) 1
        · rw [indicator_of_mem hw, indicator_of_mem hw]
          by_cases hwA : w ∈ A
          · rw [piecewise_eq_of_mem _ _ _ hwA]
          · rw [piecewise_eq_of_notMem _ _ _ hwA]
            have h4 : f (pt (cis θ * w)) = pole := by
              by_contra h5
              exact hwA ⟨by rw [norm_cis_mul]; exact mem_ball_zero_iff.1 hw, h5⟩
            show value (f (pt (cis θ * w))) = _
            rw [h4]
        · rw [indicator_of_notMem hw, indicator_of_notMem hw]
      rw [h3]
      exact h0.indicator measurableSet_ball
    have h2 : F = (ball (0:ℂ) 1).indicator
        fun w => u ((ball (0:ℂ) 1).indicator T w) - e := by
      funext w
      by_cases hw : w ∈ ball (0:ℂ) 1
      · simp only [hF, indicator_of_mem hw]
      · simp only [hF, indicator_of_notMem hw]
    rw [h2]
    exact ((hum.comp h1).sub_const e).indicator measurableSet_ball
  have hFK : ∀ w, |F w| ≤ |K| + |e| := fun w => by
    by_cases hw : w ∈ ball (0:ℂ) 1
    · rw [hF, indicator_of_mem hw]
      exact (abs_sub _ _).trans (add_le_add_left (huK _) _)
    · rw [hF, indicator_of_notMem hw, abs_zero]; positivity
  have hrot : ∀ w : ℂ, ‖cis θ * w - cis θ‖ = ‖w - 1‖ := fun w => by
    rw [show cis θ * w - cis θ = cis θ * (w - 1) by ring, norm_cis_mul]
  have hTO : ∀ w ∈ ball (0:ℂ) 1 ∩ ball 1 R, T w ∈ O := fun w hw => by
    have h1 : ‖cis θ * w‖ < 1 := by rw [norm_cis_mul]; exact mem_ball_zero_iff.1 hw.1
    have h0 : ‖cis θ * w - cis θ‖ < R := by rw [hrot]; exact mem_ball_iff_norm.1 hw.2
    have h2 : pt (T w) = f (pt (cis θ * w)) := pt_local (hfin _ h1 h0).2
    refine ⟨mem_onSphere.1 ?_, hE.symm.subset (show pt (T w) ∈ S from ?_)⟩
    · rw [h2]; exact hR _ h1.le h0
    · rw [h2]; exact disc_in hf h1
  have hFh : HarmonicOnNhd F (ball 0 1 ∩ ball 1 R) := fun w hw => by
    have h1 : HarmonicAt (fun w => v (T w) - e) w :=
      (Lib.N80GreenDisk.harmonicAt_comp (u := v) (T := T) (hv _ (hTO w hw)) (hTa w (hfin _ (by rw [norm_cis_mul]; exact mem_ball_zero_iff.1 hw.1)
        (by rw [hrot]; exact mem_ball_iff_norm.1 hw.2)))).sub
        (harmonicAt_const e)
    refine (harmonicAt_congr_nhds ?_).1 h1
    filter_upwards [(isOpen_ball.inter isOpen_ball).mem_nhds hw] with y hy
    rw [hF, indicator_of_mem hy.1, hu, indicator_of_mem (hTO y hy)]
  -- the traces
  have htr : ∀ ψ : ℝ → ℝ, AngularTest ψ → (∀ t ∈ tsupport ψ, ‖cis t - 1‖ ≤ 2 * R / 3) →
      Tendsto (fun n => ∫ w, sleeveDensity n ψ w * F w) atTop (𝓝 0) := by
    intro ψ hψ hs
    have hadd : ∀ t, cis (θ + t) = cis θ * cis t := fun t => by
      unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring
    have h1 := ht f hf hi θ ψ hψ fun t hts => hR _ (cis_norm _).le (by
      rw [hadd, hrot]; linarith [hs t hts])
    have h2 := h1.sub_const (e * ∫ t, ψ t)
    rw [sub_self] at h2
    refine h2.congr' ?_
    filter_upwards [transported_side hE hf (show 2 * R / 3 < R by linarith)
      (fun w hw hw' => hR w hw.le hw') hψ hs] with n hn
    have h3 : ∫ y, v y * transportedSleeve U f θ n ψ y =
        ∫ y, u y * transportedSleeve U f θ n ψ y := by
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      by_cases hy : y ∈ O
      · simp only [hu, indicator_of_mem hy]
      · simp only [image_eq_zero_of_notMem_tsupport fun h => hy (hn.1 h), mul_zero]
    have hdi : Integrable (sleeveDensity n ψ) :=
      (density_smooth n hψ).continuous.integrable_of_hasCompactSupport
        ((sleeve_compact n).of_isClosed_subset (isClosed_tsupport _) (density_tsupport n ψ))
    have hsplit : ∀ w, sleeveDensity n ψ w * F w =
        sleeveDensity n ψ w * u (T w) - sleeveDensity n ψ w * e := fun w => by
      by_cases hw : w ∈ ball (0:ℂ) 1
      · rw [hF, indicator_of_mem hw]; ring
      · rw [density_off fun h => hw (sleeve_sub n h)]; ring
    have hi1 : Integrable fun w => sleeveDensity n ψ w * F w :=
      hdi.mul_bdd (c := |K| + |e|) hFm.aestronglyMeasurable (Eventually.of_forall hFK)
    have hi2 : Integrable fun w => sleeveDensity n ψ w * u (T w) := by
      refine (hi1.add (hdi.mul_const e)).congr (Eventually.of_forall fun w => ?_)
      simp only [Pi.add_apply, hsplit]; ring
    rw [hg _ hn.1, h3, hn.2 u, ← sleeve_const n hψ e]
    simp only [hsplit]
    exact (integral_sub hi2 (hdi.mul_const e)).symm
  -- the limit
  set c := 4 * (|K| + |e|) / (R / 3) ^ 2 with hc
  have hlim : Tendsto (fun y => cis (-θ) * coord f y) (𝓝[O] z) (𝓝 1) := by
    have h1 := ((coord_tendsto hf hi (cis_norm θ) hθ).mono_left
      (nhdsWithin_mono z hOE)).const_mul (cis (-θ))
    have h2 : cis (-θ) * cis θ = 1 := by simpa using cis_neg_mul θ 1
    rwa [h2] at h1
  have hbd : Tendsto (fun y => c * (1 - (cis (-θ) * coord f y).re)) (𝓝[O] z) (𝓝 0) := by
    have h1 := (((Complex.continuous_re.tendsto 1).comp hlim).const_sub 1).const_mul c
    simpa using h1
  have hsm : Tendsto (fun y => v y - e) (𝓝[O] z) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hbd
    filter_upwards [self_mem_nhdsWithin,
      hlim.eventually (ball_mem_nhds (1:ℂ) (show 0 < R / 3 by linarith))] with y hy hy'
    have h1 := coord_spec hf (hOE hy)
    have h2 : cis (-θ) * coord f y ∈ ball (0:ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_cis_mul]; exact h1.1
    have h3 := local_vanish (show 0 < R / 3 by linarith) (show R / 3 < 2 * R / 3 by linarith)
      (show 2 * R / 3 < R by linarith) hR1 hFm hFK hFh htr h2 hy'
    have h4 : T (cis (-θ) * coord f y) = y := by
      have h5 : cis θ * (cis (-θ) * coord f y) = coord f y := by
        simpa using cis_neg_mul (-θ) (coord f y)
      simp only [hT, h5]
      exact local_coord hf (hOE hy)
    rw [hF, indicator_of_mem h2, h4, hu, indicator_of_mem hy] at h3
    exact h3
  simpa using hsm.add_const e

#print axioms trace_side
end CriticalFK.P1184
