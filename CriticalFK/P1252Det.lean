import CriticalFK.P1188Trace
import CriticalFK.P1212Trace
import CriticalFK.P1133Trace
import CriticalFK.P205Mean

/-! P1252, deterministic part. The bounded harmonic mean `v` lives in the plane part `O` of
the intersection of a Jordan disk `S` of the sphere with an open region `Q`; both may contain
the pole. Countably many sleeve readings in ONE chart of `S` give the boundary value of `v`
at the points of `Q`, and these values give the trace in EVERY chart of `S`. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory Metric InnerProductSpace IGBlueprint
open scoped Classical
namespace CriticalFK.P1252
open S10 P205 P801 P1188

/-- The plane chart of the disk after a rotation. -/
def rot (f : SphereMap) (θ : ℝ) (w : ℂ) : ℂ := localCoord f (cis θ * w)

variable {f : SphereMap} {S Q : Region} {O : Set ℂ} {v : ℂ → ℝ} {e K : ℝ}

theorem rot_measurable (hf : Extended f disc S) (θ : ℝ) :
    Measurable ((ball (0:ℂ) 1).indicator (rot f θ)) := by
  set A : Set ℂ := {w | cis θ * w ∈ finDisc f} with hA
  have hAo : IsOpen A := (finDisc_open hf).preimage (continuous_const.mul continuous_id)
  have h0 : Measurable (A.piecewise (rot f θ) fun _ => value pole) :=
    (show ContinuousOn (rot f θ) A from fun w hw =>
      (ContinuousAt.comp (g := localCoord f) (f := fun w => cis θ * w) (local_cont hf hw)
        (continuous_const.mul continuous_id).continuousAt).continuousWithinAt).measurable_piecewise
      continuousOn_const hAo.measurableSet
  have h3 : (ball (0:ℂ) 1).indicator (rot f θ) =
      (ball (0:ℂ) 1).indicator (A.piecewise (rot f θ) fun _ => value pole) := by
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

theorem disked_meas (hf : Extended f disc S) (hO : IsOpen O) (hv : HarmonicOnNhd v O) (θ : ℝ) :
    Measurable (disked O v e (rot f θ)) := by
  have hum : Measurable (O.indicator v) :=
    (show ContinuousOn v O from fun y hy => (hv y hy).1.continuousAt.continuousWithinAt)
      |>.measurable_piecewise continuousOn_const hO.measurableSet
  have h2 : disked O v e (rot f θ) = (ball (0:ℂ) 1).indicator
      fun w => O.indicator v ((ball (0:ℂ) 1).indicator (rot f θ) w) - e := by
    funext w
    by_cases hw : w ∈ ball (0:ℂ) 1
    · simp only [disked, indicator_of_mem hw]
    · simp only [disked, indicator_of_notMem hw]
  rw [h2]
  exact ((hum.comp (rot_measurable hf θ)).sub_const e).indicator measurableSet_ball

theorem disked_int {T : ℂ → ℂ} (hm : Measurable (disked O v e T)) (hK : ∀ z ∈ O, |v z| ≤ K)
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
    hdi.mul_bdd (c := |K| + |e|) hm.aestronglyMeasurable
      (Eventually.of_forall (disked_bound hK))
  have hi2 : Integrable fun w => sleeveDensity n ψ w * O.indicator v (T w) := by
    refine (hi1.add (hdi.mul_const e)).congr (Eventually.of_forall fun w => ?_)
    simp only [Pi.add_apply, hsplit]; ring
  rw [← P1133.sleeve_const n hψ e]
  simp only [hsplit]
  exact integral_sub hi2 (hdi.mul_const e)

/-- Late sleeves over an arc in `Q` read the mean itself. -/
theorem sleeve_read (hf : Extended f disc S) (hQ : IsOpen Q) (hO : IsOpen O)
    (hOQ : ∀ z, pt z ∈ Q → pt z ∈ S → z ∈ O) (hv : HarmonicOnNhd v O)
    (hK : ∀ z ∈ O, |v z| ≤ K) {g : PlaneField}
    (hg : ∀ φ : PlaneTest, tsupport φ ⊆ O → g φ = ∫ z, v z * φ z)
    (θ : ℝ) {ψ : ℝ → ℝ} (hψ : AngularTest ψ) (hs : ∀ t ∈ tsupport ψ, f (cis (θ + t)) ∈ Q) :
    ∀ᶠ n in atTop, g (transportedSleeve ⊤ f θ n ψ) - e * ∫ t, ψ t =
      ∫ w, sleeveDensity n ψ w * disked O v e (rot f θ) w := by
  filter_upwards [P1212.density_region hf hQ θ hψ hs, transported hf θ hψ]
    with n ⟨h1, h2, h3⟩ h4
  have e1 : ⇑(transportedSleeve ⊤ f θ n ψ) = P1152.density f θ n ψ :=
    funext fun y => Lib.N4_7Inv.asTest_apply_of (V := ⊤) _ h1 h2 (fun x _ => mem_univ x) y
  have h5 : tsupport (transportedSleeve ⊤ f θ n ψ) ⊆ O := fun y hy =>
    hOQ y (h3 (e1 ▸ hy)) (h4.1 hy)
  rw [disked_int (disked_meas hf hO hv θ) hK n hψ, hg _ h5, integral_indicator_test _ h5, h4.2]
  rfl

theorem exists_turn {ζ : ℂ} (h : ‖ζ‖ = 1) : ∃ (b : Bool) (θ : ℝ),
    θ ∈ Ioo (-Real.pi) Real.pi ∧ cis (if b then Real.pi else 0) * cis θ = ζ := by
  have harg : cis ζ.arg = ζ := by
    have := Complex.norm_mul_exp_arg_mul_I ζ
    rwa [h, Complex.ofReal_one, one_mul] at this
  rcases (Complex.arg_le_pi ζ).lt_or_eq with h1 | h1
  · exact ⟨false, ζ.arg, ⟨Complex.neg_pi_lt_arg _, h1⟩, by simpa [cis] using harg⟩
  · refine ⟨true, 0, ⟨by linarith [Real.pi_pos], Real.pi_pos⟩, ?_⟩
    rw [← harg, h1]
    simp [cis]

/-- **Boundary value at one point** from the countable tests in the two rotated charts. -/
theorem point_value (hf : Extended f disc S) (hi : InjOn f (closure disc)) (hQ : IsOpen Q)
    (hO : IsOpen O) (hOS : ∀ z ∈ O, pt z ∈ S)
    (hOQ : ∀ z, pt z ∈ Q → pt z ∈ S → z ∈ O) (hv : HarmonicOnNhd v O)
    (hK : ∀ z ∈ O, |v z| ≤ K) {g : PlaneField}
    (hg : ∀ φ : PlaneTest, tsupport φ ⊆ O → g φ = ∫ z, v z * φ z)
    (hr : ∀ b : Bool, ∀ χ ∈ tests, Tendsto (fun n =>
      g (transportedSleeve ⊤ f (if b then Real.pi else 0) n χ)) atTop (𝓝 (e * ∫ t, χ t)))
    {z : ℂ} (hzS : pt z ∈ frontier S) (hzQ : pt z ∈ Q) : Tendsto v (𝓝[O] z) (𝓝 e) := by
  obtain ⟨θ₀, hθ₀⟩ := P1133.exists_angle hf hzS
  obtain ⟨b, θ, hθ, hturn⟩ := exists_turn (cis_norm θ₀)
  set α : ℝ := if b then Real.pi else 0 with hα
  obtain ⟨R, hR, hRQ⟩ : ∃ R : ℝ, 0 < R ∧ ∀ w : ℂ, ‖w‖ ≤ 1 → ‖w - cis θ₀‖ < R →
      f (pt w) ∈ Q ∩ {pole}ᶜ := by
    have h1 := (chart_cont hf (cis θ₀) (mem_closedBall_zero_iff.2 (cis_norm θ₀).le)).eventually
      ((hQ.inter (isClosed_singleton (x := pole)).isOpen_compl).mem_nhds
        (show f (pt (cis θ₀)) ∈ Q ∩ {pole}ᶜ from hθ₀ ▸ ⟨hzQ, OnePoint.coe_ne_infty z⟩))
    obtain ⟨R, hR, h2⟩ := Metric.mem_nhdsWithin_iff.1 h1
    exact ⟨R, hR, fun w hw hw' => h2 ⟨mem_ball_iff_norm.2 hw', mem_closedBall_zero_iff.2 hw⟩⟩
  have hrot : ∀ w : ℂ, ‖cis α * w - cis θ₀‖ = ‖w - cis θ‖ := fun w => by
    rw [← hturn, show cis α * w - cis α * cis θ = cis α * (w - cis θ) by ring, norm_cis_mul]
  have hnear : ∀ w ∈ ball (0:ℂ) 1, ‖w - cis θ‖ < R → cis α * w ∈ finDisc f ∧ rot f α w ∈ O := by
    intro w hw hw'
    have h1 : ‖cis α * w‖ < 1 := by rw [norm_cis_mul]; exact mem_ball_zero_iff.1 hw
    have h2 := hRQ _ h1.le (by rwa [hrot])
    have h3 : pt (rot f α w) = f (pt (cis α * w)) := pt_local h2.2
    exact ⟨⟨h1, h2.2⟩, hOQ _ (h3 ▸ h2.1) (h3 ▸ disc_in hf h1)⟩
  have hFm := disked_meas (e := e) hf hO hv α
  have hFK := disked_bound (e := e) (T := rot f α) hK
  have hFh : HarmonicOnNhd (disked O v e (rot f α)) (ball 0 1 ∩ ball (cis θ) R) := by
    intro w hw
    obtain ⟨h1, h2⟩ := hnear w hw.1 (mem_ball_iff_norm.1 hw.2)
    have ha : AnalyticAt ℂ (rot f α) w :=
      AnalyticAt.comp (g := localCoord f)
        ((local_diff hf).analyticAt ((finDisc_open hf).mem_nhds h1))
        (analyticAt_const.mul analyticAt_id)
    have h3 : HarmonicAt (fun w => v (rot f α w) - e) w :=
      (Lib.N80GreenDisk.harmonicAt_comp (u := v) (T := rot f α) (hv _ h2) ha).sub
        (harmonicAt_const e)
    refine (harmonicAt_congr_nhds ?_).1 h3
    filter_upwards [(isOpen_ball.inter isOpen_ball).mem_nhds hw] with y hy
    rw [disked, indicator_of_mem hy.1,
      indicator_of_mem (hnear y hy.1 (mem_ball_iff_norm.1 hy.2)).2]
  -- a rational arc
  obtain ⟨δ, hδ, hδR⟩ := Metric.continuousAt_iff.1 (cis_continuous.continuousAt (x := θ)) R hR
  obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (show max (-Real.pi) (θ - δ) < θ from
    max_lt hθ.1 (by linarith))
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show θ < min Real.pi (θ + δ) from
    lt_min hθ.2 (by linarith))
  have harc : ∀ t ∈ Icc (p:ℝ) q, f (cis (α + t)) ∈ Q := fun t ht => by
    refine (hRQ (cis (α + t)) (cis_norm _).le ?_).1
    rw [cis_add, hrot, ← dist_eq_norm]
    refine hδR ?_
    rw [Real.dist_eq, abs_lt]
    constructor
    · linarith [ht.1, (le_max_right _ _).trans_lt hp1]
    · linarith [ht.2, hq2.trans_le (min_le_right _ _)]
  have hcount : ∀ χ ∈ tests, tsupport χ ⊆ Icc (p:ℝ) q →
      Tendsto (fun n => ∫ w, sleeveDensity n χ w * disked O v e (rot f α) w) atTop (𝓝 0) := by
    intro χ hχ hχs
    have h1 := (hr b χ hχ).sub_const (e * ∫ t, χ t)
    rw [sub_self] at h1
    exact h1.congr' (sleeve_read hf hQ hO hOQ hv hK hg α (tests_angular χ hχ)
      fun t ht => harc t (hχs ht))
  have hlim := point_limit hFm hFK ((le_max_left _ _).trans_lt hp1) hp2 hq1
    (hq2.trans_le (min_le_left _ _)) hR hFh (by
    intro ψ hψ hs
    rw [Metric.tendsto_atTop]
    intro ε hε
    set L := volume.real (Icc (p:ℝ) q) * (|K| + |e|) with hL
    have hL0 : 0 ≤ L := by positivity
    obtain ⟨χ, hχ, hχs, hn⟩ := tests_dense p q ψ hψ hs (ε / (2 * (L + 1))) (by positivity)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (hcount χ hχ hχs) (ε / 2) (by linarith)
    refine ⟨N, fun n hnN => ?_⟩
    have h1 := hN n hnN
    have h2 := sleeve_near hFm hFK hψ (tests_angular χ hχ) hs hχs hn n
    rw [Real.dist_eq, sub_zero] at h1 ⊢
    have h3 : volume.real (Icc (p:ℝ) q) * (ε / (2 * (L + 1)) * (|K| + |e|)) ≤ ε / 2 := by
      have : volume.real (Icc (p:ℝ) q) * (ε / (2 * (L + 1)) * (|K| + |e|)) =
          ε / 2 * (L / (L + 1)) := by rw [hL]; field_simp
      rw [this]
      refine mul_le_of_le_one_right (by linarith) ?_
      rw [div_le_one (by linarith)]
      linarith
    have h4 := abs_sub_abs_le_abs_sub (∫ w, sleeveDensity n ψ w * disked O v e (rot f α) w)
      (∫ w, sleeveDensity n χ w * disked O v e (rot f α) w)
    linarith)
  -- back to the plane
  have hc1 : Tendsto (coord f) (𝓝[O] z) (𝓝 (cis θ₀)) :=
    (P1133.coord_tendsto hf hi (cis_norm θ₀) hθ₀).mono_left
      (nhdsWithin_mono z fun y hy => hOS y hy)
  have hc : Tendsto (fun y => cis (-α) * coord f y) (𝓝[O] z) (𝓝[ball 0 1] (cis θ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h1 := hc1.const_mul (cis (-α))
      rwa [← hturn, cis_neg_mul] at h1
    · filter_upwards [self_mem_nhdsWithin] with y hy
      rw [mem_ball_zero_iff, norm_cis_mul]
      exact (coord_spec hf (hOS y hy)).1
  have hsm : Tendsto (fun y => v y - e) (𝓝[O] z) (𝓝 0) := by
    refine (hlim.comp hc).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have h2 : cis (-α) * coord f y ∈ ball (0:ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_cis_mul]; exact (coord_spec hf (hOS y hy)).1
    have h5 : cis α * (cis (-α) * coord f y) = coord f y := by
      simpa using cis_neg_mul (-α) (coord f y)
    have h4 : rot f α (cis (-α) * coord f y) = y := by
      rw [rot, h5]; exact local_coord hf (hOS y hy)
    rw [Function.comp_apply, disked, indicator_of_mem h2, h4, indicator_of_mem hy]
  simpa using hsm.add_const e

/-- **The boundary values give the physical trace**, also if the pole lies on the arc. -/
theorem trace_of_values (hQ : IsOpen Q) (hO : IsOpen O)
    (hOQ : ∀ z, pt z ∈ Q → pt z ∈ S → z ∈ O) (hv : HarmonicOnNhd v O)
    (hK : ∀ z ∈ O, |v z| ≤ K) {g : PlaneField}
    (hg : ∀ φ : PlaneTest, tsupport φ ⊆ O → g φ = ∫ z, v z * φ z)
    (hval : ∀ z, pt z ∈ frontier S → pt z ∈ Q → Tendsto v (𝓝[O] z) (𝓝 e)) :
    P1081.PhysicalBoundaryTrace ⊤ g S Q e := by
  intro f hf hi θ ψ hψ hs
  have hbd : ∀ ζ : ℂ, ‖ζ‖ = 1 → pt ζ ∈ closure disc := fun ζ hζ =>
    image_closure_subset_closure_image OnePoint.continuous_coe
      ⟨ζ, by rw [Lib.N74_1Full.closure_D]; exact mem_closedBall_zero_iff.2 hζ.le, rfl⟩
  have hrad : ∀ t ∈ tsupport ψ, f (cis (θ + t)) ≠ pole →
      Tendsto (fun r : ℝ => disked O v e (rot f θ) ((r : ℂ) * cis t)) (𝓝[<] 1) (𝓝 0) := by
    intro t ht hne
    set ζ := cis (θ + t) with hζ
    have hζ1 : ‖ζ‖ = 1 := cis_norm _
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 hne
    have hz' : f (pt ζ) = pt z := hz.symm
    have hzQ : pt z ∈ Q := hz' ▸ hs t ht
    have hcr : Tendsto (fun r : ℝ => (r : ℂ) * ζ) (𝓝[<] 1) (𝓝 ζ) := by
      have h1 : Tendsto (fun r : ℝ => (r : ℂ) * ζ) (𝓝 1) (𝓝 (((1 : ℝ) : ℂ) * ζ)) :=
        (Complex.continuous_ofReal.mul continuous_const).tendsto _
      rw [Complex.ofReal_one, one_mul] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    have hball : ∀ᶠ r : ℝ in 𝓝[<] 1, ‖(r : ℂ) * ζ‖ < 1 := by
      filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 from one_pos)] with r hr
      rw [norm_mul, hζ1, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
      exact hr.2
    have hfr : Tendsto (fun r : ℝ => f (pt ((r : ℂ) * ζ))) (𝓝[<] 1) (𝓝 (pt z)) := by
      have h1 := (chart_cont hf ζ (mem_closedBall_zero_iff.2 hζ1.le)).tendsto
      rw [hz'] at h1
      exact h1.comp (tendsto_nhdsWithin_iff.2 ⟨hcr, hball.mono fun r hr =>
        mem_closedBall_zero_iff.2 hr.le⟩)
    have hzS : pt z ∈ frontier S := by
      rw [hf.1.2.1.1.frontier_eq]
      exact ⟨mem_closure_of_tendsto hfr (hball.mono fun r hr => disc_in hf hr),
        hz' ▸ disc_out hf hζ1⟩
    have hgood : ∀ᶠ r : ℝ in 𝓝[<] 1, ‖(r : ℂ) * ζ‖ < 1 ∧
        pt (localCoord f ((r : ℂ) * ζ)) = f (pt ((r : ℂ) * ζ)) ∧
        localCoord f ((r : ℂ) * ζ) ∈ O := by
      filter_upwards [hball, hfr.eventually ((hQ.inter
        (isClosed_singleton (x := pole)).isOpen_compl).mem_nhds
          ⟨hzQ, OnePoint.coe_ne_infty z⟩)] with r h1 h2
      have h3 : pt (localCoord f ((r : ℂ) * ζ)) = f (pt ((r : ℂ) * ζ)) := pt_local h2.2
      exact ⟨h1, h3, hOQ _ (h3 ▸ h2.1) (h3 ▸ disc_in hf h1)⟩
    have hloc : Tendsto (fun r : ℝ => localCoord f ((r : ℂ) * ζ)) (𝓝[<] 1) (𝓝[O] z) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, hgood.mono fun r hr => hr.2.2⟩
      refine (OnePoint.isOpenEmbedding_coe (X := ℂ)).isInducing.tendsto_nhds_iff.2 ?_
      exact hfr.congr' (hgood.mono fun r hr => hr.2.1.symm)
    have h1 := ((hval z hzS hzQ).comp hloc).sub_const e
    rw [sub_self] at h1
    refine h1.congr' ?_
    filter_upwards [hgood] with r hr
    have h2 : cis θ * ((r : ℂ) * cis t) = (r : ℂ) * ζ := by rw [hζ, cis_add]; ring
    have h3 : (r : ℂ) * cis t ∈ ball (0:ℂ) 1 := by
      rw [mem_ball_zero_iff, ← norm_cis_mul θ, h2]; exact hr.1
    have h4 : rot f θ ((r : ℂ) * cis t) = localCoord f ((r : ℂ) * ζ) := by rw [rot, h2]
    rw [disked, indicator_of_mem h3, h4, indicator_of_mem hr.2.2]
    rfl
  have hlim : Tendsto (fun n => ∫ w, sleeveDensity n ψ w * disked O v e (rot f θ) w) atTop
      (𝓝 0) := by
    refine sleeve_zero (disked_meas hf hO hv θ) (disked_bound hK) hψ ?_
    have hnull : volume {t : ℝ | t ∈ tsupport ψ ∧ f (cis (θ + t)) = pole} = 0 := by
      refine Set.Subsingleton.measure_zero (fun s hs' t ht' => ?_) _
      have h2 : cis (θ + s) = cis (θ + t) := OnePoint.coe_injective
        (hi (hbd _ (cis_norm _)) (hbd _ (cis_norm _)) (hs'.2.trans ht'.2.symm))
      have h1 : cis s = cis t := by
        rw [cis_add, cis_add] at h2
        exact mul_left_cancel₀ (norm_ne_zero_iff.1 (by rw [cis_norm]; exact one_ne_zero)) h2
      have ha : ∀ u ∈ tsupport ψ, (cis u).arg = u := fun u hu => by
        rw [cis, Complex.arg_exp_mul_I]
        exact (toIocMod_eq_self _).2 ⟨(hψ.2.2 hu).1, by linarith [(hψ.2.2 hu).2]⟩
      rw [← ha s hs'.1, ← ha t ht'.1, h1]
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with t ht hts
    exact hrad t hts fun h => ht ⟨hts, h⟩
  have h1 := hlim.add_const (e * ∫ t, ψ t)
  rw [zero_add] at h1
  refine h1.congr' ?_
  filter_upwards [sleeve_read (e := e) hf hQ hO hOQ hv hK hg θ hψ hs] with n h2
  rw [← h2, sub_add_cancel]

end CriticalFK.P1252
