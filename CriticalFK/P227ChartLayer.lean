import CriticalFK.P227SameInside
import CriticalFK.P212Invariance
import CriticalFK.P223InvLayer
import CriticalFK.P214Cov

/-! P227: one fixed chart of one fixed Dirichlet domain, which may contain infinity: for almost every field on the disk
the half-layer of the disk is the half-layer of the domain, read in the chart. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall
open MoT hiding Q
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal
open IGBlueprint.Lib IGBlueprint.Lib.SphereRiemann IGBlueprint.Lib.SphereTopology
open scoped ENNReal Classical
namespace CriticalFK.P227
open S10 S11 P223

theorem corr_nil (f : ℂ → ℂ) : corr 0 f = fun _ => (0 : ℝ) := by
  funext z; simp [corr, P231.Q_nil]

theorem bij_conf {f : ℂ → ℂ} {V U : Window} (hf : IsConformalBijection f (V : Set ℂ) (U : Set ℂ)) : Conf f V U :=
  ⟨hf.1, hf.2.injOn, hf.2.mapsTo⟩

/-- The two notions of the pulled back field agree. -/
theorem pull_chg {f : ℂ → ℂ} {V U : Window} (hf : IsConformalBijection f (V : Set ℂ) (U : Set ℂ)) (T : Fld U) :
    P212.pull hf T = chg 0 V f T := by
  have hc := bij_conf hf
  refine DFunLike.ext _ _ fun φ => ?_
  obtain ⟨P, s1, s2, -, s4⟩ := Lib.N4_6FieldCompose.pullAdd_rule hc.diff hc.inj hc.maps (hc.corr_cont 0)
  have e : chg 0 V f T φ = T (P φ) := by unfold chg; rw [s2]; simp [corr_nil]
  rw [e, P212.pull_apply]
  congr 1
  refine DFunLike.coe_injective (funext fun y => ?_)
  by_cases hy : y ∈ f '' points V
  · obtain ⟨z, hz, rfl⟩ := hy
    have hne : ‖deriv f z‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 (hc.deriv_ne hz))
    refine mul_right_cancel₀ hne (Eq.trans ?_ (s4 φ z hz).symm)
    have hinv : ∀ z ∈ points V, Function.invFunOn f (points V) (f z) = z := fun z hz => hc.inj.leftInvOn_invFunOn hz
    have h := SmallGammaGeodesics.CC.hasDerivAt_leftInv V.isOpen hc.diff hc.inj hinv ⟨z, hz, rfl⟩
    rw [hinv z hz] at h
    change (U : Set ℂ).indicator (fun y => ‖deriv (Function.invFunOn f (points V)) y‖ ^ 2 *
      φ (Function.invFunOn f (points V) y)) (f z) * _ = _
    rw [indicator_of_mem (show f z ∈ (U : Set ℂ) from hf.2.mapsTo hz), h.deriv, hinv z hz, norm_inv]
    field_simp [norm_ne_zero_iff.2 (hc.deriv_ne hz)]
  · have a1 : (confPushTest hf φ : ℂ → ℝ) y = 0 := image_eq_zero_of_notMem_tsupport fun h =>
      hy (hf.2.image_eq.superset ((confPushTest hf φ).tsupport_subset h))
    have a2 : (P φ : ℂ → ℝ) y = 0 := image_eq_zero_of_notMem_tsupport fun h => hy (s1 φ h)
    exact a1.trans a2.symm

/-- The field on the image is determined by its reading. -/
theorem chg_inj {f : ℂ → ℂ} {V U : Window} (hf : IsConformalBijection f (V : Set ℂ) (U : Set ℂ)) {S T : Fld U}
    (h : chg 0 V f S = chg 0 V f T) : S = T := by
  rw [← pull_chg hf, ← pull_chg hf] at h
  have hg := SupercriticalConformalCovariance.Reversal.inverse_conformal hf
  have hb : ∀ z ∈ points U, f (Function.invFunOn f (V : Set ℂ) z) = z := fun z hz => hf.2.invOn_invFunOn.2 hz
  have := congrArg (P212.pull hg) h
  rwa [P212.pull_pull hg hf hb, P212.pull_pull hg hf hb] at this

/-- The chart off infinity. -/
theorem coord_bij {q : QuantumChart} {D : Window} (h : Fits q D) :
    IsConformalBijection q.coord (offPole q : Set ℂ) (D : Set ℂ) := by
  have hc := P231.coord_into h
  refine ⟨hc.diff, hc.maps, hc.inj, fun z hz => ?_⟩
  obtain ⟨u, hu, e⟩ := h.mem_iff.2 hz
  refine ⟨u, ?_, by unfold QuantumChart.coord; rw [e]; rfl⟩
  show u ∈ points (offPole q)
  rw [points_offPole, poles_closed]
  exact ⟨hu, fun h0 => OnePoint.coe_ne_infty z (e.symm.trans h0)⟩

/-- A chart of the sphere which misses infinity on the closed disk. -/
theorem jordan_of_sphere {g : SphereMap} {R : Set Sph} {F : Window} (hu : IsUniformization g disc R)
    (hc : ContinuousOn g (closure disc)) (hi : InjOn g (closure disc)) (hF : onSphere F = R)
    (hn : ∀ x ∈ closure disc, g x ≠ pole) : JordanConformalMap (localCoord g) F := by
  have hcl : ∀ {z : ℂ}, z ∈ closure IGBlueprint.D → pt z ∈ closure disc := fun {z} hz => by
    rw [N78Ray.closure_disc, ← P212.closure_D]; exact mem_image_of_mem _ hz
  have hd : ∀ {z : ℂ}, z ∈ IGBlueprint.D → pt z ∈ disc := fun {z} hz => mem_image_of_mem _ hz
  have hv : ∀ {z : ℂ}, z ∈ closure IGBlueprint.D → pt (localCoord g z) = g (pt z) := fun {z} hz =>
    Lib.N17_2Chart.pt_value (hn _ (hcl hz))
  have hcont : ContinuousOn (localCoord g) (closure IGBlueprint.D) := by
    intro z hz
    have h1 : ContinuousWithinAt (fun z => g (pt z)) (closure IGBlueprint.D) z :=
      (hc _ (hcl hz)).comp OnePoint.continuous_coe.continuousWithinAt fun w hw => hcl hw
    have h2 : ContinuousAt value (g (pt z)) := by
      rw [← hv hz]
      have he : 𝓝 (pt (localCoord g z)) = map pt (𝓝 (localCoord g z)) :=
        (OnePoint.isOpenEmbedding_coe.map_nhds_eq (localCoord g z)).symm
      unfold ContinuousAt
      rw [he, tendsto_map'_iff]
      exact tendsto_id
    exact ContinuousAt.comp_continuousWithinAt (f := fun z => g (pt z)) h2 h1
  have hinj : InjOn (localCoord g) (closure IGBlueprint.D) := fun z hz w hw e => by
    have h1 := (hv hz).symm.trans ((congrArg pt e).trans (hv hw))
    exact OnePoint.coe_injective (hi (hcl hz) (hcl hw) h1)
  have hdiff : DifferentiableOn ℂ (localCoord g) IGBlueprint.D := fun z hz =>
    (hu.2.2.2.2 z (hd hz) (hn _ (subset_closure (hd hz)))).differentiableWithinAt
  have hbij : BijOn (localCoord g) IGBlueprint.D (points F) := by
    refine ⟨fun z hz => ?_, hinj.mono subset_closure, fun w hw => ?_⟩
    · refine P201.mem_onSphere.1 ?_
      rw [hF, hv (subset_closure hz)]; exact hu.2.2.1.mapsTo (hd hz)
    · have h1 : pt w ∈ R := by rw [← hF]; exact mem_image_of_mem _ hw
      obtain ⟨_, ⟨z, hz, rfl⟩, e⟩ := hu.2.2.1.surjOn h1
      exact ⟨z, hz, by show value (g (pt z)) = w; rw [e]; rfl⟩
  have hbd : Bornology.IsBounded (points F) := by
    rw [← hbij.image_eq]
    refine (IsCompact.image_of_continuousOn ?_ hcont).isBounded.subset (image_mono subset_closure)
    rw [P212.closure_D]; exact isCompact_closedBall _ _
  exact ⟨⟨by rw [hF]; exact ⟨g, ⟨hu, hc⟩, hi⟩, hbd⟩, hdiff,
    fun z hz => QuantumZipper.CA.deriv_ne_zero_of_injOn Metric.isOpen_ball hdiff (hinj.mono subset_closure) hz,
    hbij, hcont, hinj⟩

theorem disk_dirichlet : IsDirichletDomain dWin := by
  refine Or.inl ⟨⟨id, ?_⟩, ?_⟩
  · rw [S10.onSphere_dWin]
    exact ⟨SphereRiemann.isRegion_disc, SphereRiemann.isRegion_disc, bijOn_id _, continuousOn_id, fun z _ _ => differentiableAt_id⟩
  · rw [P212.pD]; exact Metric.isBounded_ball

/-- `P212.trace_push`, read on the disk. -/
theorem disk_trace (h1 : U6_1a) {f : ℂ → ℂ} {F : Window} (hf : JordanConformalMap f F) (m : ℝ) :
    ∀ᵐ k ∂gffLaw dWin (fun _ => m * heightGap), ∀ z ∈ IGBlueprint.D,
      (z ∈ (halfLayer dWin m k).trace ↔ f z ∈ (halfLayer F m (P212.pull (P212.conf_back hf) k)).trace) := by
  have hg := heightGap_pos
  have h := P212.trace_push h1 hf disk_dirichlet (P212.isDirichlet_of_jordan hf.1) (m := m * heightGap) hg hg (by linarith)
  filter_upwards [P212.ae_pull (P212.conf_back hf) P214.adm_disk h] with k hk z hz
  rw [P212.pull_pull (P212.conf hf) (P212.conf_back hf) (P212.back_left hf)] at hk
  show _ ↔ f z ∈ (twoValued F (m * heightGap) heightGap heightGap _).trace
  rw [hk.2]
  exact (P212.mem_push hf hk.1 (subset_closure hz)).symm

/-- The chart of a Dirichlet domain: infinity is not on the rim, and if it is inside there is a point outside. -/
structure Tame (q : QuantumChart) (D : Window) : Prop where
  fits : Fits q D
  rim : ∀ z, ‖z‖ = 1 → q.embed z ≠ pole
  out : pole ∈ q.embed '' IGBlueprint.D → ∃ w : ℂ, pt w ∉ q.embed '' cB

theorem sphere_embed {q : QuantumChart} (h : InjOn q.embed cB) :
    ContinuousOn q.sphereMap (closure disc) ∧ InjOn q.sphereMap (closure disc) := by
  rw [N78Ray.closure_disc]
  constructor
  · rintro _ ⟨z, _, rfl⟩
    refine ContinuousAt.continuousWithinAt ?_
    have he : 𝓝 (pt z) = map pt (𝓝 z) := (OnePoint.isOpenEmbedding_coe.map_nhds_eq z).symm
    unfold ContinuousAt
    rw [he, tendsto_map'_iff]
    exact q.continuous_embed.tendsto z
  · rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ e
    rw [← cB_eq] at hz hw
    exact congrArg pt (h hz hw e)

/-- **The half-layer in one chart.** -/
theorem chart_layer (h1 : U6_1a) {q : QuantumChart} {D : Window} (h : Tame q D) (m : ℝ) :
    ∀ᵐ k ∂gffLaw dWin (fun _ => m * heightGap), ∀ T : Fld D, q.Pulls 0 T k → ∀ z ∈ points (offPole q),
      (z ∈ (halfLayer dWin m k).trace ↔ q.coord z ∈ (halfLayer D m T).trace) := by
  obtain ⟨h, hr, ho⟩ := h
  have hg := heightGap_pos
  have hc := coord_bij h
  obtain ⟨sc, si⟩ := sphere_embed h.2
  obtain ⟨⟨R, hR, hu⟩, -⟩ := id h
  have hRe : q.embed '' IGBlueprint.D = R := embed_image hu
  have hoffD : ∀ {z : ℂ}, z ∈ points (offPole q) → z ∈ IGBlueprint.D := fun {z} hz => by
    rw [points_offPole] at hz; exact hz.1
  have hoffW : offPole q ≤ dWin := fun z hz => by
    show z ∈ points dWin
    rw [P212.pD]; exact hoffD hz
  -- the reading determines the field
  have key : ∀ {k : Fld dWin} {T T' : Fld D}, q.Pulls 0 T k →
      restrictField (offPole q) k = chg 0 (offPole q) q.coord T' → T = T' := fun {k T T'} hp e => by
    have := P231.pulls_off h 0 le_rfl (by rw [P231.Q_nil]; exact hp)
    rw [S03S2.chg_rest 0 (P231.coord_into h) le_rfl] at this
    exact chg_inj hc (this.symm.trans e)
  have hdisk : ∀ x ∈ closure disc, ∃ z ∈ cB, pt z = x := fun x hx => by
    rw [N78Ray.closure_disc] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    exact ⟨z, by rw [cB_eq]; exact hz, rfl⟩
  by_cases hp : pole ∈ q.embed '' IGBlueprint.D
  · -- infinity inside: an inversion first
    obtain ⟨w, hw⟩ := ho hp
    let F : Window := ⟨pt ⁻¹' (toPole w '' R), ((toPole w).isOpenMap _ hu.2.1.1).preimage pt_emb.continuous⟩
    have hps : pole ∉ toPole w '' R := by
      rintro ⟨x, hx, e⟩
      rw [← toPole_self w] at e
      rw [← hRe, (toPole w).injective e] at hx
      exact hw (image_mono subset_closure hx)
    have hF : onSphere F = toPole w '' R := by
      ext x
      induction x using OnePoint.rec with
      | infty => exact ⟨fun h => absurd h (P201.pole_onSphere F), fun h => absurd h hps⟩
      | coe z => exact P201.mem_onSphere
    have hn : ∀ x ∈ closure disc, (toPole w ∘ q.sphereMap) x ≠ pole := fun x hx e => by
      obtain ⟨z, hz, rfl⟩ := hdisk x hx
      rw [← toPole_self w] at e
      exact hw ⟨z, hz, (toPole w).injective e⟩
    have hf : JordanConformalMap (localCoord (toPole w ∘ q.sphereMap)) F :=
      jordan_of_sphere (disc_move hu w) ((toPole w).continuous.comp_continuousOn sc)
        ((toPole w).injective.comp_injOn si) hF hn
    set f := localCoord (toPole w ∘ q.sphereMap) with hfd
    have h0 : (0 : ℂ) ∈ points F := by
      show pt 0 ∈ toPole w '' R
      exact ⟨pole, hRe ▸ hp, SphereRiemann.toPole_pole w⟩
    have hDF : D = dn w F := by
      refine TopologicalSpace.Opens.ext ?_
      show points D = points (dn w F)
      ext z
      rw [← toPole_mem, hF, (toPole w).injective.mem_set_image, ← hR]
      rfl
    subst hDF
    have hFd := P212.isDirichlet_of_jordan hf.1
    have hFa := P202.admissible_of_dirichlet hFd
    have hfz : ∀ z ∈ points (offPole q), inv w (q.coord z) = f z := fun z hz => by
      have h2 := hc.2.mapsTo hz
      have h3 : pt (q.coord z) = q.embed z := by
        have hz' : z ∈ points (offPole q) := hz
        rw [points_offPole, poles_closed] at hz'
        exact Lib.N17_2Chart.pt_value hz'.2
      show _ = value (toPole w (q.embed z))
      rw [← h3, Lib.HydroBdry.toPole_pt (sub_ne_zero.2 h2.1)]; rfl
    have a2 := two_push (w := w) h1 hFd hf.1.2 (Or.inl h0) (m := m * heightGap) hg hg (by linarith)
    filter_upwards [disk_trace h1 hf m, P212.ae_pull (P212.conf_back hf) P214.adm_disk a2] with k b1 b2 T hT z hz
    set S := P212.pull (P212.conf_back hf) k with hS
    have ek : k = chg 0 dWin f S := by
      rw [← pull_chg (P212.conf hf), hS, P212.pull_pull (P212.conf hf) (P212.conf_back hf) (P212.back_left hf)]
    have cw : Conf (inv w) (dn w F) (pn F) := bij_conf (P223.conf F)
    have cw' : Conf (inv w) (dn w F) F := ⟨cw.diff, cw.inj, fun z hz => pn_le F (cw.maps hz)⟩
    have eT : T = Ph w F S := by
      refine key hT ?_
      have e1 : Ph w F S = chg 0 (dn w F) (inv w) S := by
        unfold Ph; rw [pull_chg, S03S2.chg_rest 0 cw (pn_le F)]
      rw [e1, chg_comp 0 cw' (bij_conf hc), ek, S03S2.rest_chg 0 (bij_conf (P212.conf hf)) hoffW]
      exact S03S2.chg_congr' 0 (fun z hz => (hfz z hz).symm) _
    subst eT
    rw [b1 z (hoffD hz), ← hfz z hz]
    exact (b2.2.1 _).symm
  · have hn : ∀ x ∈ closure disc, q.sphereMap x ≠ pole := fun x hx e => by
      obtain ⟨z, hz, rfl⟩ := hdisk x hx
      rw [cB_eq, mem_closedBall_zero_iff] at hz
      rcases hz.lt_or_eq with h2 | h2
      · exact hp ⟨z, mem_D.2 h2, e⟩
      · exact hr z h2 e
    have hF : onSphere D = R := by
      ext x
      induction x using OnePoint.rec with
      | infty => exact ⟨fun h => absurd h (P201.pole_onSphere D), fun h => absurd (hRe ▸ h) hp⟩
      | coe z => rw [show ((z : ℂ) : Sph) = pt z from rfl, P201.mem_onSphere, ← hR]; rfl
    have hf : JordanConformalMap q.coord D := jordan_of_sphere hu sc si hF hn
    filter_upwards [disk_trace h1 hf m] with k b1 T hT z hz
    set S := P212.pull (P212.conf_back hf) k with hS
    have ek : k = chg 0 dWin q.coord S := by
      rw [← pull_chg (P212.conf hf), hS, P212.pull_pull (P212.conf hf) (P212.conf_back hf) (P212.back_left hf)]
    have eT : T = S := by
      refine key hT ?_
      conv_lhs => rw [ek]
      exact S03S2.rest_chg 0 (bij_conf (P212.conf hf)) hoffW _
    subst eT
    exact b1 z (hoffD hz)

end CriticalFK.P227
#print axioms CriticalFK.P227.chart_layer
