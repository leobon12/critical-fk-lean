import CriticalFK.P1097Plan
import CriticalFK.P205Inverse
import CriticalFK.P1133Local
import CriticalFK.P1133Sleeve

/-! P1133: the local trace step `P1097.Gap2`. The chart of `E` turns the
hypothesis into vanishing sleeve averages on an arc around one point of
the circle; `local_vanish` then gives the limit at that point. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Topology Metric InnerProductSpace IGBlueprint CriticalFK.S10
open scoped Classical
namespace CriticalFK.P1133
open P205

theorem mem_onSphere {X : Window} {z : ℂ} : pt z ∈ onSphere X ↔ z ∈ points X :=
  OnePoint.coe_injective.mem_set_image

/-- A boundary point of a Jordan disk is the value of the chart on the circle. -/
theorem exists_angle {f : SphereMap} {V : Region} (hf : Extended f disc V) {x : ST3.Sphere}
    (hx : x ∈ frontier V) : ∃ θ : ℝ, f (pt (cis θ)) = x := by
  have hc : IsClosed ((fun z => f (pt z)) '' closedBall (0:ℂ) 1) :=
    ((isCompact_closedBall (0:ℂ) 1).image_of_continuousOn (chart_cont hf)).isClosed
  have hV : V ⊆ (fun z => f (pt z)) '' closedBall (0:ℂ) 1 := fun y hy =>
    ⟨inv f y, ball_subset_closedBall (inv_ball hf hy), (inv_spec hf hy).2⟩
  obtain ⟨ζ, hζ, hζ'⟩ := closure_minimal hV hc (frontier_subset_closure hx)
  have h1 : ‖ζ‖ = 1 := by
    refine le_antisymm (mem_closedBall_zero_iff.1 hζ) (not_lt.1 fun h => ?_)
    have h2 : x ∈ V := hζ' ▸ disc_in hf h
    rw [hf.1.2.1.1.frontier_eq] at hx
    exact hx.2 h2
  refine ⟨ζ.arg, ?_⟩
  have h2 : cis ζ.arg = ζ := by
    have := Complex.norm_mul_exp_arg_mul_I ζ
    rwa [h1, Complex.ofReal_one, one_mul] at this
  rw [h2]
  exact hζ'

/-- The disk coordinate extends continuously to the boundary of a Jordan disk. -/
theorem coord_tendsto {f : SphereMap} {V : Region} (hf : Extended f disc V)
    (hi : InjOn f (closure disc)) {ζ z : ℂ} (hζ : ‖ζ‖ = 1) (h : f (pt ζ) = pt z) :
    Tendsto (coord f) (𝓝[flat V] z) (𝓝 ζ) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hcl : ∀ {w : ℂ}, ‖w‖ ≤ 1 → pt w ∈ closure disc := fun {w} hw =>
    image_closure_subset_closure_image OnePoint.continuous_coe
      ⟨w, by rw [Lib.N74_1Full.closure_D]; exact mem_closedBall_zero_iff.2 hw, rfl⟩
  have hA : IsClosed ((fun z => f (pt z)) '' (closedBall (0:ℂ) 1 \ ball ζ δ)) :=
    (((isCompact_closedBall (0:ℂ) 1).diff isOpen_ball).image_of_continuousOn
      ((chart_cont hf).mono sdiff_subset)).isClosed
  have hz : pt z ∉ (fun z => f (pt z)) '' (closedBall (0:ℂ) 1 \ ball ζ δ) := by
    rintro ⟨w, ⟨hw, hw'⟩, he⟩
    have h1 : w = ζ := OnePoint.coe_injective
      (hi (hcl (mem_closedBall_zero_iff.1 hw)) (hcl hζ.le) (he.trans h.symm))
    exact hw' (h1 ▸ mem_ball_self hδ)
  have h2 : ∀ᶠ y in 𝓝 z, pt y ∉ (fun z => f (pt z)) '' (closedBall (0:ℂ) 1 \ ball ζ δ) :=
    OnePoint.continuous_coe.continuousAt.eventually (hA.isOpen_compl.mem_nhds hz)
  filter_upwards [h2.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hy hyV
  by_contra h3
  have h4 := coord_spec hf hyV
  exact hy ⟨coord f y, ⟨mem_closedBall_zero_iff.2 h4.1.le, h3⟩, h4.2⟩

theorem Gap2_of : P1097.Gap2 := by
  rintro U E g v e ⟨f, hf, hi⟩ hv hg ⟨K, hK⟩ ht z hzE hzU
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
  have hOE : O ⊆ flat (onSphere E) := fun y hy => mem_onSphere.2 hy.2
  have hfin : ∀ w : ℂ, ‖w‖ < 1 → w ∈ finDisc f := fun w hw => ⟨hw, fun h => by
    obtain ⟨y, -, hy⟩ := h ▸ disc_in hf hw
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
  have hTa : ∀ w ∈ ball (0:ℂ) 1, AnalyticAt ℂ T w := fun w hw => by
    have h1 : cis θ * w ∈ finDisc f := hfin _ (by
      rw [norm_cis_mul]; exact mem_ball_zero_iff.1 hw)
    exact AnalyticAt.comp (g := localCoord f)
      ((local_diff hf).analyticAt ((finDisc_open hf).mem_nhds h1))
      (analyticAt_const.mul analyticAt_id)
  set F : ℂ → ℝ := (ball (0:ℂ) 1).indicator fun w => u (T w) - e with hF
  have hFm : Measurable F := by
    have h1 : Measurable ((ball (0:ℂ) 1).indicator T) :=
      (show ContinuousOn T (ball 0 1) from fun w hw =>
        (hTa w hw).continuousAt.continuousWithinAt).measurable_piecewise
        continuousOn_const measurableSet_ball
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
    have h2 : pt (T w) = f (pt (cis θ * w)) := pt_local (hfin _ h1).2
    refine ⟨mem_onSphere.1 ?_, mem_onSphere.1 ?_⟩
    · rw [h2]; exact hR _ h1.le (by rw [hrot]; exact mem_ball_iff_norm.1 hw.2)
    · rw [h2]; exact disc_in hf h1
  have hFh : HarmonicOnNhd F (ball 0 1 ∩ ball 1 R) := fun w hw => by
    have h1 : HarmonicAt (fun w => v (T w) - e) w :=
      (Lib.N80GreenDisk.harmonicAt_comp (u := v) (T := T) (hv _ (hTO w hw)) (hTa w hw.1)).sub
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
    filter_upwards [transported_local hf (show 2 * R / 3 < R by linarith)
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

#print axioms Gap2_of
end CriticalFK.P1133
