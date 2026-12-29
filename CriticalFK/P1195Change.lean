import CriticalFK.P1195Transfer
import CriticalFK.P205Side

/-! P1195: a collar of a window is a coordinate which extends across the circle; thus
averages against profiles in ONE chart of the outer side give the constant trace in all
collars. If a collar exists, then the outer side is a Jordan disk. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory Metric IGBlueprint
open scoped Classical ContDiff
namespace CriticalFK.P1195
open S10 P205 P1194 IGBlueprint.Lib.N74_1Collar

theorem circle_V {δ : ℝ} (hδ : 0 < δ) : sphere (0 : ℂ) 1 ⊆ V 0 (2 * Real.pi) δ := by
  intro z hz
  have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz
  have h2 : z = cis z.arg := by
    have := Complex.norm_mul_exp_arg_mul_I z
    rw [hz1, Complex.ofReal_one, one_mul] at this
    exact this.symm
  have hpi := Real.pi_pos
  by_cases h : 0 ≤ z.arg
  · exact mem_iUnion₂.2 ⟨z.arg, ⟨h, by linarith [Complex.arg_le_pi z]⟩, by
      rw [← h2]; exact mem_ball_self hδ⟩
  · refine mem_iUnion₂.2 ⟨z.arg + 2 * Real.pi, ⟨by linarith [Complex.neg_pi_lt_arg z], by linarith⟩, ?_⟩
    have h3 : cis (z.arg + 2 * Real.pi) = cis z.arg := by
      unfold cis
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    rw [h3, ← h2]; exact mem_ball_self hδ

theorem V_norm {α β δ : ℝ} {z : ℂ} (hz : z ∈ V α β δ) : 1 - δ < ‖z‖ := by
  obtain ⟨θ, -, h⟩ := mem_iUnion₂.1 hz
  have h1 := norm_sub_norm_le (cis θ) z
  rw [cis_norm] at h1
  have h2 : ‖cis θ - z‖ < δ := by rw [← dist_eq_norm, dist_comm]; exact h
  linarith

section
variable {W : Window} (hb : Bornology.IsBounded (points W)) {q : ℂ → ℂ} {ρ : ℝ}
  (hq : Collar q (points W) ρ)
include hb hq

/-- **The change from a collar to a chart extends across the circle.** -/
theorem ext_exists {f : SphereMap} (hf : Extended f disc (outer W)) (hi : InjOn f (closure disc)) :
    ∃ T O, Across T O ∧ ∀ z ∈ O, ‖z‖ < 1 → localCoord f (T z) = q z := by
  have hrim := circle_image hf
  rw [frontier_outer hb] at hrim
  have hflat : ∀ z, ρ < ‖z‖ → ‖z‖ < 1 → q z ∈ flat (outer W) := fun z h1 h2 h3 => by
    rw [closure_sphere hb] at h3
    obtain ⟨w, hw, he⟩ := h3
    exact hq.off z h1 h2 (OnePoint.coe_injective he ▸ hw)
  have hcl : ∀ z : ℂ, ‖z‖ ≤ 1 → pt z ∈ closure disc := fun z hz => by
    rw [closure_disc]; exact ⟨z, mem_closedBall_zero_iff.2 hz, rfl⟩
  let T₀ : ℂ → ℂ := fun z => coord f (q z)
  have hT₀ : ∀ z, ρ < ‖z‖ → ‖z‖ < 1 → ‖T₀ z‖ < 1 ∧ f (pt (T₀ z)) = pt (q z) :=
    fun z h1 h2 => coord_spec hf (hflat z h1 h2)
  -- the limit at the circle
  have hlim : ∀ z₀ ζ : ℂ, ‖z₀‖ = 1 → ‖ζ‖ = 1 → f (pt ζ) = pt (q z₀) →
      Tendsto T₀ (𝓝[ball (0 : ℂ) 1] z₀) (𝓝 ζ) := by
    intro z₀ ζ h0 hζ he
    have ev : ∀ᶠ z in 𝓝[ball (0 : ℂ) 1] z₀, ρ < ‖z‖ ∧ ‖z‖ < 1 := by
      have h1 : ∀ᶠ z in 𝓝 z₀, ρ < ‖z‖ :=
        (isOpen_lt continuous_const continuous_norm).mem_nhds (show ρ < ‖z₀‖ by rw [h0]; exact hq.lt)
      filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with z a b
      exact ⟨a, mem_ball_zero_iff.1 b⟩
    have hqc : Tendsto (fun z => pt (q z)) (𝓝[ball (0 : ℂ) 1] z₀) (𝓝 (pt (q z₀))) := by
      have h1 : Tendsto q (𝓝[{z | ρ < ‖z‖ ∧ ‖z‖ ≤ 1}] z₀) (𝓝 (q z₀)) :=
        hq.cont z₀ ⟨by rw [h0]; exact hq.lt, h0.le⟩
      refine (OnePoint.continuous_coe.tendsto _).comp (h1.comp (tendsto_id'.2 ?_))
      exact le_inf (nhdsWithin_le_nhds) (le_principal_iff.2 (ev.mono fun z hz => ⟨hz.1, hz.2.le⟩))
    refine (isCompact_closedBall (0 : ℂ) 1).tendsto_nhds_of_unique_mapClusterPt
      (ev.mono fun z hz => mem_closedBall_zero_iff.2 (hT₀ z hz.1 hz.2).1.le) fun w hw hcp => ?_
    obtain ⟨𝒰, h𝒰, hw𝒰⟩ := mapClusterPt_iff_ultrafilter.1 hcp
    have h1 : Tendsto (fun z => f (pt (T₀ z))) 𝒰 (𝓝 (f (pt w))) := by
      have h2 := (chart_cont hf) w hw
      refine Tendsto.comp (g := fun z => f (pt z)) h2 (tendsto_nhdsWithin_iff.2 ⟨hw𝒰, ?_⟩)
      exact h𝒰 (ev.mono fun z hz => mem_closedBall_zero_iff.2 (hT₀ z hz.1 hz.2).1.le)
    have h2 : Tendsto (fun z => f (pt (T₀ z))) 𝒰 (𝓝 (pt (q z₀))) :=
      (hqc.mono_left h𝒰).congr' (h𝒰 (ev.mono fun z hz => (hT₀ z hz.1 hz.2).2.symm))
    have h3 := tendsto_nhds_unique h1 h2
    exact OnePoint.coe_injective (hi (hcl w (mem_closedBall_zero_iff.1 hw)) (hcl ζ hζ.le)
      (h3.trans he.symm))
  have hpart : ∀ z₀ : ℂ, ‖z₀‖ = 1 → ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ f (pt ζ) = pt (q z₀) := by
    intro z₀ h0
    have h1 : pt (q z₀) ∈ pt '' frontier (closure (points W)) := by
      rw [← hq.rim]; exact ⟨_, ⟨z₀, mem_sphere_zero_iff_norm.2 h0, rfl⟩, rfl⟩
    rw [← hrim] at h1
    obtain ⟨ζ, hζ, he⟩ := h1
    exact ⟨ζ, mem_sphere_zero_iff_norm.1 hζ, he⟩
  -- the change has no zero near the circle
  have hO0 : IsOpen {x : ℂ | pt x ≠ f (pt 0)} :=
    (isClosed_singleton.preimage OnePoint.continuous_coe).isOpen_compl
  obtain ⟨r, hr0, hr1, hr2⟩ := rim_nhds hq hO0 fun x hx he => by
    have h1 : pt x ∈ frontier (outer W) := by rw [frontier_outer hb]; exact ⟨x, hx, rfl⟩
    have h2 : f (pt 0) ∈ outer W := disc_in hf (by rw [norm_zero]; exact one_pos)
    have hop : IsOpen (outer W) := isClosed_closure.isOpen_compl
    rw [he, hop.frontier_eq] at h1
    exact h1.2 h2
  set δ : ℝ := (1 - r) / 2 with hδd
  have hδ : 0 < δ := by rw [hδd]; linarith
  have hin : ∀ z ∈ ball (0 : ℂ) 1 ∩ V 0 (2 * Real.pi) (2 * δ), r < ‖z‖ ∧ ‖z‖ < 1 := fun z hz =>
    ⟨by have := V_norm hz.2; rw [hδd] at this; linarith, mem_ball_zero_iff.1 hz.1⟩
  have hd : DifferentiableOn ℂ T₀ (ball (0 : ℂ) 1 ∩ V 0 (2 * Real.pi) (2 * δ)) :=
    (coord_diff hf).comp (hq.diff.mono fun z hz => ⟨hr0.trans_lt (hin z hz).1, (hin z hz).2⟩)
      fun z hz => hflat z (hr0.trans_lt (hin z hz).1) (hin z hz).2
  obtain ⟨Ψ, p1, p2, p3, p4⟩ := collar_with_norm (T := T₀) (α := 0) (β := 2 * Real.pi) hδ hd
    (fun z hz => mem_ball_zero_iff.2 (hT₀ z (hr0.trans_lt (hin z hz).1) (hin z hz).2).1)
    (fun z hz w hw he => by
      have a := hin z hz
      have b := hin w hw
      refine hq.inj ⟨hr0.trans_lt a.1, a.2.le⟩ ⟨hr0.trans_lt b.1, b.2.le⟩ ?_
      exact coord_inj hf (hflat z (hr0.trans_lt a.1) a.2) (hflat w (hr0.trans_lt b.1) b.2) he)
    (fun z hz h0 => by
      have a := hin z hz
      have h1 := (hT₀ z (hr0.trans_lt a.1) a.2).2
      rw [h0] at h1
      exact hr2 z a.1 a.2.le h1.symm)
    (fun z₀ h0 _ => by
      obtain ⟨ζ, h1, h2⟩ := hpart z₀ h0
      exact ⟨ζ, h1, hlim z₀ ζ h0 h1 h2⟩)
  have hsub : V 0 (2 * Real.pi) δ ⊆ V 0 (2 * Real.pi) (2 * δ) := V_mono (by linarith)
  refine ⟨Ψ, V 0 (2 * Real.pi) δ, ⟨isOpen_V _ _ _, circle_V hδ, p1, p2, p4, fun ζ hζ => ?_⟩,
    fun z hz h1 => ?_⟩
  · have hζ1 := mem_sphere_zero_iff_norm.1 hζ
    have h1 : f (pt ζ) ∈ pt '' frontier (closure (points W)) := by
      rw [← hrim]; exact ⟨ζ, hζ, rfl⟩
    rw [← hq.rim] at h1
    obtain ⟨_, ⟨z₀, hz₀, rfl⟩, he⟩ := h1
    have h0 := mem_sphere_zero_iff_norm.1 hz₀
    refine ⟨z₀, hz₀, ?_⟩
    have hbot : (𝓝[ball (0 : ℂ) 1] z₀).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
      rw [closure_ball _ one_ne_zero]; exact mem_closedBall_zero_iff.2 h0.le)
    have hV := (isOpen_V 0 (2 * Real.pi) δ).mem_nhds (circle_V hδ hz₀)
    have t1 : Tendsto Ψ (𝓝[ball (0 : ℂ) 1] z₀) (𝓝 (Ψ z₀)) :=
      (p1.continuousOn.continuousAt hV).tendsto.mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique t1 ((hlim z₀ ζ h0 hζ1 he.symm).congr' ?_)
    filter_upwards [nhdsWithin_le_nhds hV, self_mem_nhdsWithin] with z a b
    exact (p3 ⟨b, a⟩).symm
  · have a := hin z ⟨mem_ball_zero_iff.2 h1, hsub hz⟩
    rw [p3 ⟨mem_ball_zero_iff.2 h1, hz⟩]
    exact local_coord hf (hflat z (hr0.trans_lt a.1) a.2)

/-- If a collar exists then the outer side is a Jordan disk. -/
theorem jordan_outer (hne : (points W).Nonempty) : JordanDisk (outer W) := by
  let e : ST3.LoopCircle ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
  have hsph : ∀ t : ST3.LoopCircle, ((e t : Circle) : ℂ) ∈ sphere (0 : ℂ) 1 := fun t =>
    mem_sphere_zero_iff_norm.2 (Circle.norm_coe _)
  have hss : sphere (0 : ℂ) 1 ⊆ {z | ρ < ‖z‖ ∧ ‖z‖ ≤ 1} := fun z hz => by
    have := mem_sphere_zero_iff_norm.1 hz
    exact ⟨by rw [this]; exact hq.lt, this.le⟩
  let η : ST3.ParametrizedLoop := ⟨fun t => pt (q (e t : ℂ)), OnePoint.continuous_coe.comp
    ((hq.cont.mono hss).comp_continuous (continuous_subtype_val.comp e.continuous) hsph)⟩
  have hs : (ST3.loopOf η).IsSimple := ⟨η, rfl, fun s t h =>
    e.injective (Circle.coe_injective (hq.inj (hss (hsph s)) (hss (hsph t))
      (OnePoint.coe_injective h)))⟩
  have ht : (ST3.loopOf η).trace = frontier (outer W) := by
    rw [ST3.trace_loopOf, frontier_outer hb, ← hq.rim, ← image_comp]
    ext x
    constructor
    · rintro ⟨t, rfl⟩; exact ⟨_, hsph t, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      let z' : Circle := ⟨z, mem_sphere_zero_iff_norm.2 (mem_sphere_zero_iff_norm.1 hz)⟩
      exact ⟨e.symm z', congrArg (fun x : Circle => pt (q (x : ℂ))) (e.apply_symm_apply z')⟩
  have hop : IsOpen (outer W) := isClosed_closure.isOpen_compl
  have hd : ∀ x ∈ outer W, x ∉ frontier (outer W) := fun x hx h => by
    rw [hop.frontier_eq] at h; exact h.2 hx
  have hpole : pole ∈ outer W := by
    show pole ∉ closure (onSphere W)
    rw [closure_sphere hb]
    rintro ⟨w, -, hw⟩
    exact OnePoint.coe_ne_infty w hw
  have hside : ∀ {S : Set Sph}, IsPreconnected S → Disjoint S (frontier (outer W)) →
      (S ∩ outer W).Nonempty → S ⊆ outer W := @fun S hS hdS hn => by
    by_contra hns
    obtain ⟨x, hx, hx'⟩ := not_subset.1 hns
    have hcov : S ⊆ outer W ∪ (closure (outer W))ᶜ := fun y hy => by
      by_cases h1 : y ∈ outer W
      · exact Or.inl h1
      · refine Or.inr fun h2 => hdS.le_bot ⟨hy, ?_⟩
        rw [hop.frontier_eq]; exact ⟨h2, h1⟩
    obtain ⟨y, -, hy1, hy2⟩ := hS _ _ hop isClosed_closure.isOpen_compl hcov hn
      ⟨x, hx, (hcov hx).resolve_left hx'⟩
    exact hy2 (subset_closure hy1)
  obtain ⟨A, B, h⟩ := P209.exists_twoSides hs (x := pole) (by rw [ht]; exact hd _ hpole)
  have key : ∀ {A B}, P209.TwoSides (ST3.loopOf η).trace A B → pole ∈ A → JordanDisk (outer W) := by
    intro A B h hA
    have h1 : A ⊆ outer W := hside h.connA.isPreconnected (ht ▸ h.disjA) ⟨pole, hA, hpole⟩
    have h2 : Disjoint B (outer W) := by
      rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
      intro hn
      have h3 : B ⊆ outer W := hside h.connB.isPreconnected (ht ▸ h.symm.disjA) hn
      obtain ⟨x, hx⟩ := hne
      have hxW : pt x ∈ onSphere W := ⟨x, hx, rfl⟩
      have h4 : pt x ∈ frontier (outer W) := by
        by_contra h5
        have h6 : pt x ∈ A ∪ B := by rw [h.union, ht]; exact h5
        exact (h6.elim (fun k => h1 k) fun k => h3 k) (subset_closure hxW)
      rw [frontier_outer hb] at h4
      obtain ⟨y, hy, he⟩ := h4
      rw [OnePoint.coe_injective he] at hy
      exact hy.2 (interior_maximal subset_closure W.isOpen hx)
    have h3 : outer W = A := by
      refine Subset.antisymm (fun x hx => ?_) h1
      have h6 : x ∈ A ∪ B := by rw [h.union, ht]; exact hd x hx
      exact h6.resolve_right fun k => h2.le_bot ⟨k, hx⟩
    rw [h3]; exact jordan_side hs h
  have hp : pole ∈ A ∪ B := by rw [h.union, ht]; exact hd _ hpole
  exact hp.elim (key h) (key h.symm)

end

/-- A sleeve is an integral over the disk against a profile. -/
theorem polar_ball (θ : ℝ) {ψ : ℝ → ℝ} (hψ : AngularTest ψ) {H : ℝ × ℂ → ℝ}
    (hH : ∀ (k : ℕ) (z : ℂ), ‖z‖ < 1 → sleeveDensity k ψ (cis (-θ) * z) = pr H k z)
    (k : ℕ) (u : ℂ → ℝ) : ∫ p : ℝ × ℝ, prof p.1 * ψ p.2 * u (cis θ * spot k p) =
      ∫ z in ball (0 : ℂ) 1, pr H k z * u z := by
  rw [← sleeve_polar k hψ fun w => u (cis θ * w),
    ← integral_turn (-θ) fun w => sleeveDensity k ψ w * u (cis θ * w),
    ← integral_indicator measurableSet_ball]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  beta_reduce
  have h1 : cis θ * (cis (-θ) * z) = z := by
    rw [← mul_assoc]; unfold cis; rw [← Complex.exp_add]; push_cast; ring_nf; simp
  rw [h1]
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · rw [indicator_of_mem hz, hH k z (mem_ball_zero_iff.1 hz)]
  · rw [indicator_of_notMem hz]
    have h2 : 1 ≤ ‖z‖ := not_lt.1 fun h => hz (mem_ball_zero_iff.2 h)
    unfold sleeveDensity
    rw [norm_mul, cis_norm, one_mul, bump_zero, zero_mul, zero_div, zero_mul]
    rintro ⟨h3, -⟩
    have : (1 - ‖z‖) / sleeveWidth k ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (width_pos k).le
    linarith

/-- **From one chart to all collars.** -/
theorem flat_of_prof {W : Window} (hb : Bornology.IsBounded (points W)) {g : ℂ → ℝ}
    (hg : Measurable g) {K b : ℝ} (hK : ∀ z, |g z| ≤ K) {f : SphereMap}
    (hf : Extended f disc (outer W)) (hi : InjOn f (closure disc))
    (hz : ProfZero fun y => g (localCoord f y) - b) : Flat g (points W) b := by
  intro q ρ hq θ ψ hψ
  obtain ⟨T, O, hT, he⟩ := ext_exists hb hq hf hi
  have h1 : ProfZero fun z => g (q z) - b := transfer hT (fun z hz h => by rw [he z hz h]) hz
  obtain ⟨H, hH, -, hHs⟩ := sleeve_shape θ hψ
  have hA : MeasurableSet {z : ℂ | ρ < ‖z‖ ∧ ‖z‖ < 1} :=
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)).measurableSet
  have hm : AEStronglyMeasurable (fun z => g (q z)) (volume.restrict {z : ℂ | ρ < ‖z‖ ∧ ‖z‖ < 1}) :=
    (hg.comp_aemeasurable (hq.diff.continuousOn.aemeasurable hA)).aestronglyMeasurable
  have h2 := (h1 H hH).add_const (b * ∫ t, ψ t)
  rw [zero_add] at h2
  refine h2.congr' ?_
  filter_upwards [pr_integrable hH hq.lt hm fun z => hK _,
    pr_integrable hH (u := fun _ => (1 : ℝ)) (K := 1) hq.lt aestronglyMeasurable_const
      (fun _ => by rw [abs_one])] with k i1 i2
  have e1 := polar_ball θ hψ hHs k fun z => g (q z)
  have e2 := polar_ball θ hψ hHs k fun _ => 1
  simp only [mul_one] at e2 i2
  rw [Measure.volume_eq_prod, integral_prod_mul, prof_integral, one_mul] at e2
  rw [e1, e2, ← integral_const_mul, ← integral_add _ (i2.const_mul b)]
  · refine integral_congr_ae (ae_of_all _ fun z => ?_)
    beta_reduce; ring
  · refine (i1.sub (i2.const_mul b)).congr (ae_of_all _ fun z => ?_)
    show pr H k z * g (q z) - b * pr H k z = pr H k z * (g (q z) - b)
    ring

end CriticalFK.P1195
