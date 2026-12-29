import CriticalFK.S05Statements4
import MoT.S05M7

/-! P103: the chart of a component of the disk off a path extends to the
closed disk. From `MoT.S05M7.exists_extension` (Milnor, 16.5 and 16.6). -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P103
open CriticalFK.S05

/-- The radial extension is the continuous extension, where there is one. -/
theorem radial_eq {f G : ℂ → ℂ} (hG : ContinuousOn G (Metric.closedBall 0 1))
    (h : EqOn G f IGBlueprint.D) : EqOn (radialExtension f) G (Metric.closedBall 0 1) := by
  intro p hp
  have hp1 : ‖p‖ ≤ 1 := by simpa using hp
  unfold radialExtension
  split_ifs with h1 h0
  · exact (h (by simpa [IGBlueprint.D] using h1)).symm
  · have hlim : Tendsto (fun r : ℝ => (r : ℂ) * p) (𝓝[<] (1 : ℝ)) (𝓝[Metric.closedBall 0 1] p) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun r : ℝ => (r : ℂ) * p) (𝓝 (1 : ℝ)) (𝓝 (((1 : ℝ) : ℂ) * p)) :=
          (Complex.continuous_ofReal.mul continuous_const).tendsto 1
        rw [Complex.ofReal_one, one_mul] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr
        have : ‖(r : ℂ) * p‖ ≤ 1 := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
          nlinarith [hr.1, hr.2, norm_nonneg p]
        simpa using this
    have h2 := (hG p hp).tendsto.comp hlim
    refine Tendsto.limUnder_eq (h2.congr' ?_)
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr
    refine h ?_
    have : ‖(r : ℂ) * p‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
      nlinarith [hr.1, hr.2, norm_nonneg p]
    simpa [IGBlueprint.D] using this
  · exact absurd (le_antisymm hp1 (not_lt.1 h1)) h0

theorem pt_emb : IsOpenEmbedding pt := OnePoint.isOpenEmbedding_coe

theorem closure_pt {A : Set ℂ} (hA : Bornology.IsBounded A) : closure (pt '' A) = pt '' closure A := by
  refine Subset.antisymm (closure_minimal (image_mono subset_closure) ?_)
    (image_closure_subset_closure_image pt_emb.continuous)
  exact (hA.isCompact_closure.image pt_emb.continuous).isClosed

theorem closure_disk : closure (pt '' IGBlueprint.D) = pt '' Metric.closedBall 0 1 := by
  rw [closure_pt (A := IGBlueprint.D) Metric.isBounded_ball]
  exact congrArg _ (closure_ball _ one_ne_zero)

/-- The circle with a path: compact and locally connected in the sphere. -/
def wall (η : C(unitInterval, ℂ)) : Set ℂ := Metric.sphere 0 1 ∪ range η

theorem wall_compact (η : C(unitInterval, ℂ)) : IsCompact (wall η) :=
  (isCompact_sphere 0 1).union (isCompact_range η.continuous)

theorem wall_loc (η : C(unitInterval, ℂ)) : LocallyConnectedSpace (pt '' wall η) := by
  have hI : LocallyConnectedSpace unitInterval :=
    (isQuotientMap_projIcc (h := zero_le_one' ℝ)).isCoinducing.locallyConnectedSpace
  have : LocallyConnectedSpace (unitInterval ⊕ unitInterval) := S31T.locallyConnectedSpace_sum
  let F : unitInterval ⊕ unitInterval → Sph :=
    Sum.elim (fun t => pt (Complex.exp ((2 * Real.pi * (t : ℝ) : ℝ) * Complex.I))) (fun t => pt (η t))
  have hF : Continuous F := by
    refine Continuous.sumElim ?_ ?_
    · exact pt_emb.continuous.comp (by fun_prop)
    · exact pt_emb.continuous.comp η.continuous
  have hr : range F = pt '' wall η := by
    rw [Set.Sum.elim_range, wall, image_union, ← range_comp]
    congr 1
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨_, by simp only [mem_sphere_iff_norm, sub_zero]; exact Complex.norm_exp_ofReal_mul_I _, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      have hz1 : ‖z‖ = 1 := by simpa using hz
      have hpi := Real.pi_pos
      by_cases ha : 0 ≤ z.arg
      · refine ⟨⟨z.arg / (2 * Real.pi), by positivity, ?_⟩, ?_⟩
        · rw [div_le_one (by positivity)]; linarith [Complex.arg_le_pi z]
        · show pt _ = pt _
          congr 1
          rw [mul_div_cancel₀ _ (by positivity : (2 * Real.pi) ≠ 0)]
          simpa [hz1] using Complex.norm_mul_exp_arg_mul_I z
      · refine ⟨⟨z.arg / (2 * Real.pi) + 1, ?_, ?_⟩, ?_⟩
        · have : -1 ≤ z.arg / (2 * Real.pi) := by
            rw [le_div_iff₀ (by positivity)]; linarith [Complex.neg_pi_lt_arg z]
          linarith
        · have : z.arg / (2 * Real.pi) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
          linarith
        · show pt _ = pt _
          congr 1
          have : ((2 * Real.pi * (z.arg / (2 * Real.pi) + 1) : ℝ) : ℂ) * Complex.I
              = z.arg * Complex.I + 2 * Real.pi * Complex.I := by
            rw [mul_add, mul_div_cancel₀ _ (by positivity : (2 * Real.pi) ≠ 0)]
            push_cast; ring
          dsimp only
          rw [this, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
          simpa [hz1] using Complex.norm_mul_exp_arg_mul_I z
  rw [← hr]
  exact S31T.locallyConnectedSpace_range_sph hF

theorem comp_facts {K : Set ℂ} (hK : IsCompact K) {U : Set ℂ} (hU : IsComp (IGBlueprint.D \ K) U) :
    IsOpen U ∧ IsConnected U ∧ U ⊆ IGBlueprint.D \ K := by
  obtain ⟨z, hz, rfl⟩ := hU
  have ho : IsOpen (IGBlueprint.D \ K) := Metric.isOpen_ball.sdiff hK.isClosed
  exact ⟨ho.connectedComponentIn, isConnected_connectedComponentIn_iff.2 hz,
    connectedComponentIn_subset _ _⟩

/-- A component of the disk off the path is a component of the sphere off the wall. -/
theorem comp_sphere (η : C(unitInterval, ℂ)) {U : Set ℂ}
    (hU : IsComp (IGBlueprint.D \ range η) U) : IsComp (pt '' wall η)ᶜ (pt '' U) := by
  obtain ⟨hUo, hUc, hUs⟩ := comp_facts (isCompact_range η.continuous) hU
  obtain ⟨z, hz, rfl⟩ := hU
  have hsub : ∀ w ∈ IGBlueprint.D \ range η, pt w ∈ (pt '' wall η)ᶜ := by
    rintro w ⟨hw, hw'⟩ ⟨v, hv, e⟩
    obtain rfl := pt_emb.injective e
    rcases hv with hv | hv
    · have h1 : ‖v‖ < 1 := by simpa [IGBlueprint.D] using hw
      have h2 : ‖v‖ = 1 := by simpa using hv
      linarith
    · exact hw' hv
  refine ⟨pt z, hsub z hz, Subset.antisymm ?_ ?_⟩
  · refine (hUc.isPreconnected.image _ pt_emb.continuous.continuousOn).subset_connectedComponentIn
      ⟨z, mem_connectedComponentIn hz, rfl⟩ ?_
    rintro _ ⟨w, hw, rfl⟩
    exact hsub w (hUs hw)
  · set C := connectedComponentIn (pt '' wall η)ᶜ (pt z)
    have hC : IsPreconnected C := isPreconnected_connectedComponentIn
    have hzC : pt z ∈ C := mem_connectedComponentIn (hsub z hz)
    have hCs : C ⊆ (pt '' wall η)ᶜ := connectedComponentIn_subset _ _
    have hDo : IsOpen (pt '' IGBlueprint.D) := pt_emb.isOpenMap _ Metric.isOpen_ball
    have hfr : Disjoint C (frontier (pt '' IGBlueprint.D)) := by
      rw [disjoint_left]
      intro x hx hxf
      rw [hDo.frontier_eq, closure_disk] at hxf
      obtain ⟨⟨w, hw, rfl⟩, hw'⟩ := hxf
      refine hCs hx ⟨w, Or.inl ?_, rfl⟩
      have h1 : ‖w‖ ≤ 1 := by simpa using hw
      have h2 : ¬ ‖w‖ < 1 := fun h => hw' ⟨w, mem_ball_zero_iff.2 h, rfl⟩
      simpa using le_antisymm h1 (not_lt.1 h2)
    have hCD : C ⊆ pt '' IGBlueprint.D :=
      Lib.N29_8Lens.sub_of_frontier hC ⟨_, hzC, ⟨z, hz.1, rfl⟩⟩ hfr
    have hpre : IsPreconnected (pt ⁻¹' C) := by
      refine hC.preimage_of_isOpenMap pt_emb.injective pt_emb.isOpenMap ?_
      exact hCD.trans (image_subset_range _ _)
    intro x hx
    obtain ⟨w, hw, rfl⟩ := hCD hx
    refine ⟨w, hpre.subset_connectedComponentIn hzC ?_ hx, rfl⟩
    intro v hv
    refine ⟨?_, fun hvr => hCs hv ⟨v, Or.inr hvr, rfl⟩⟩
    obtain ⟨v', hv', e⟩ := hCD hv
    exact pt_emb.injective e ▸ hv'

theorem uniformization {U : Set ℂ} (hUo : IsOpen U) (hUc : IsConnected U) {f : ℂ → ℂ}
    (hf : IsComponentChart U f) : IsUniformization (atInfinity f) disc (pt '' U) := by
  refine ⟨⟨pt_emb.isOpenMap _ Metric.isOpen_ball, ?_⟩, ⟨pt_emb.isOpenMap _ hUo,
    hUc.image _ pt_emb.continuous.continuousOn⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact ((convex_ball (0 : ℂ) 1).isConnected ⟨0, by simp⟩).image _ pt_emb.continuous.continuousOn
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨f z, hf.2.mapsTo hz, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ e
    exact congrArg pt (hf.2.injOn hz hw (pt_emb.injective e))
  · rintro _ ⟨u, hu, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hf.2.surjOn hu
    exact ⟨pt z, ⟨z, hz, rfl⟩, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    have h1 : ContinuousAt f z := (hf.1.continuousOn z hz).continuousAt (Metric.isOpen_ball.mem_nhds hz)
    refine ContinuousAt.continuousWithinAt ?_
    rw [← pt_emb.continuousAt_iff]
    exact pt_emb.continuous.continuousAt.comp h1
  · intro z hz _
    obtain ⟨w, hw, e⟩ := hz
    obtain rfl := pt_emb.injective e
    exact (hf.1 w hw).differentiableAt (Metric.isOpen_ball.mem_nhds hw)

/-- **The closure of a chart.** Only a path is needed; it need not touch the
circle nor stay in the disk. -/
theorem chart_closure (η : C(unitInterval, ℂ)) {U : Set ℂ}
    (hU : IsComp (IGBlueprint.D \ range η) U) {f : ℂ → ℂ} (hf : IsComponentChart U f) :
    ContinuousOn (radialExtension f) (Metric.closedBall 0 1) ∧
    radialExtension f '' Metric.closedBall 0 1 = closure U := by
  obtain ⟨hUo, hUc, hUs⟩ := comp_facts (isCompact_range η.continuous) hU
  have hUb : Bornology.IsBounded U :=
    Metric.isBounded_ball.subset (fun x hx => (hUs hx).1 : U ⊆ Metric.ball 0 1)
  obtain ⟨g, hg, hext, him, -, -⟩ := MoT.S05M7.exists_extension
    ((wall_compact η).image pt_emb.continuous) (wall_loc η) (comp_sphere η hU) (Or.inr rfl)
    (uniformization hUo hUc hf)
  have hcl : closure disc = pt '' Metric.closedBall 0 1 := closure_disk
  rw [hcl, closure_pt hUb] at him
  have hgc := hext.2
  rw [hcl] at hgc
  have hval : ∀ p ∈ Metric.closedBall (0 : ℂ) 1, g (pt p) = pt (value (g (pt p))) := by
    intro p hp
    have : g (pt p) ∈ pt '' closure U := him ▸ mem_image_of_mem g (mem_image_of_mem pt hp)
    obtain ⟨u, -, hu⟩ := this
    rw [← hu]; rfl
  have hG : ContinuousOn (fun p => value (g (pt p))) (Metric.closedBall 0 1) := by
    rw [pt_emb.isInducing.continuousOn_iff]
    refine (hgc.comp pt_emb.continuous.continuousOn (mapsTo_image _ _)).congr fun p hp => ?_
    exact (hval p hp).symm
  have hE : EqOn (fun p => value (g (pt p))) f IGBlueprint.D := by
    intro p hp
    show value (g (pt p)) = f p
    rw [hg ⟨p, hp, rfl⟩]; rfl
  have hr := radial_eq hG hE
  refine ⟨hG.congr hr, ?_⟩
  rw [hr.image_eq]
  apply pt_emb.injective.image_injective
  rw [← him, image_image, image_image]
  exact image_congr fun p hp => (hval p hp).symm

/-- General deterministic step of p.44; no named hypothesis. -/
theorem ClosureFromTrace_of : CriticalFK.S05.ClosureFromTrace :=
  fun η _ _ _ hU _ hf => chart_closure η hU hf

end CriticalFK.P103
