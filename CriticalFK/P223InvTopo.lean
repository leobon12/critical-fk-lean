import CriticalFK.P223Inv
import CriticalFK.P201Good
import CriticalFK.P202Cells
import CriticalFK.P211Side

/-! P223: connectedness of the image windows; the image of a simply connected window is one; the pole side of a wall
is the image of a bounded Jordan window. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open IGBlueprint hiding Wall
open IGBlueprint.Lib.SphereRiemann IGBlueprint.Lib.SphereTopology
namespace CriticalFK.P223
open S10
variable {w : ℂ}

theorem pt_emb : IsOpenEmbedding pt := OnePoint.isOpenEmbedding_coe

theorem conn_onSphere {S : Set ℂ} : IsPreconnected (pt '' S) ↔ IsPreconnected S :=
  pt_emb.isEmbedding.isInducing.isPreconnected_image

/-- An open connected plane set without a point. -/
theorem punct {G : Set ℂ} (hG : IsOpen G) (hc : IsPreconnected G) (z : ℂ) : IsPreconnected (G \ {z}) := by
  have h := Lib.N11_4Tgk.open_punct (pt_emb.isOpenMap _ hG) (conn_onSphere.2 hc) z
  rw [← image_singleton, ← image_sdiff pt_emb.injective] at h
  exact conn_onSphere.1 h

theorem ret_conn {S : Set ℂ} (h0 : (0 : ℂ) ∉ S) (hS : IsPreconnected S) : IsPreconnected (ret w '' S) :=
  hS.image _ fun u hu => (diff_ret fun h => h0 (h ▸ hu)).continuousAt.continuousWithinAt

theorem dn_conn {F : Window} (hF : IsPreconnected (points F)) : IsPreconnected (points (dn w F)) := by
  rw [dn_image]; exact ret_conn (fun h => h.2 rfl) (punct F.isOpen hF 0)

/-- Components go to components. -/
theorem dn_comp (G : Window) {z : ℂ} (hz : z ∈ points (dn w G)) :
    connectedComponentIn (points (dn w G)) z = {x | x ≠ w ∧ inv w x ∈ connectedComponentIn (points G) (inv w z)} := by
  apply Subset.antisymm
  · intro x hx
    have hxm := connectedComponentIn_subset _ _ hx
    refine ⟨hxm.1, ?_⟩
    have h1 : IsPreconnected (inv w '' connectedComponentIn (points (dn w G)) z) :=
      isPreconnected_connectedComponentIn.image _ fun u hu =>
        (diff_inv (connectedComponentIn_subset _ _ hu).1).continuousAt.continuousWithinAt
    refine h1.subset_connectedComponentIn (mem_image_of_mem _ (mem_connectedComponentIn hz)) ?_ (mem_image_of_mem _ hx)
    rintro _ ⟨u, hu, rfl⟩; exact (connectedComponentIn_subset _ _ hu).2
  · rintro x ⟨h1, h2⟩
    have hC : IsPreconnected (ret w '' (connectedComponentIn (points G) (inv w z) \ {0})) :=
      ret_conn (fun h => h.2 rfl) (punct G.isOpen.connectedComponentIn isPreconnected_connectedComponentIn 0)
    refine hC.subset_connectedComponentIn ?_ ?_ ⟨inv w x, ⟨h2, fun h => h1 (inv_eq_zero'.1 h)⟩, ret_inv w x⟩
    · exact ⟨inv w z, ⟨mem_connectedComponentIn hz.2, fun h => hz.1 (inv_eq_zero'.1 h)⟩, ret_inv w z⟩
    · rintro _ ⟨u, hu, rfl⟩; exact ret_mem (connectedComponentIn_subset _ _ hu.1) hu.2

/-- From the sphere to the plane for a bounded window. -/
theorem plane_of_sphere {U : Window} (hb : Bornology.IsBounded (points U)) (hc : IsPreconnected (onSphere U)ᶜ) :
    IsConnected (points U)ᶜ := by
  refine (P201.connected_iff (O := U) hb).2 ?_
  rintro ⟨s, h1, h2⟩
  have hK : IsClosed (pt '' closure (P201.fu s : Set ℂ)) :=
    ((Metric.isCompact_of_isClosed_isBounded isClosed_closure (P201.fu_bdd s).closure).image pt_emb.continuous).isClosed
  obtain ⟨z, hz, hz'⟩ := not_subset.1 h2
  obtain ⟨v, hv, ⟨x, hx, rfl⟩, hv2⟩ := hc (pt '' (P201.fu s : Set ℂ)) (pt '' closure (P201.fu s : Set ℂ))ᶜ
    (pt_emb.isOpenMap _ (P201.fu s).isOpen) hK.isOpen_compl (fun y hy => by
      by_cases h : y ∈ pt '' closure (P201.fu s : Set ℂ)
      · obtain ⟨x, hx, rfl⟩ := h
        left
        refine ⟨x, by_contra fun h' => hy (P201.mem_onSphere.2 (h1 ⟨hx, ?_⟩)), rfl⟩
        rwa [(P201.fu s).isOpen.interior_eq]
      · exact Or.inr h) ⟨pt z, fun h => hz' (P201.mem_onSphere.1 h), ⟨z, hz, rfl⟩⟩
      ⟨pole, P201.pole_onSphere U, fun ⟨x, _, e⟩ => OnePoint.coe_ne_infty x e⟩
  exact hv2 ⟨x, subset_closure hx, rfl⟩

theorem sphere_of_plane {U : Window} (hb : Bornology.IsBounded (points U)) (hc : IsPreconnected (points U)ᶜ) :
    IsPreconnected (onSphere U)ᶜ := by
  have e : (onSphere U)ᶜ = pt '' (points U)ᶜ ∪ {pole} := by
    ext x
    induction x using OnePoint.rec with
    | infty => exact ⟨fun _ => Or.inr rfl, fun _ => P201.pole_onSphere U⟩
    | coe z =>
      constructor
      · intro h; exact Or.inl ⟨z, fun h' => h (P201.mem_onSphere.2 h'), rfl⟩
      · rintro (⟨x, hx, e⟩ | h)
        · intro h'; exact hx (OnePoint.coe_injective e ▸ P201.mem_onSphere.1 h')
        · exact absurd h (OnePoint.coe_ne_infty z)
  rw [e]
  refine (conn_onSphere.2 hc).subset_closure subset_union_left (union_subset subset_closure ?_)
  rw [singleton_subset_iff, mem_closure_iff_nhds]
  intro t ht
  obtain ⟨n, hn⟩ := P209.exists_far isOpen_interior (mem_interior_iff_mem_nhds.2 ht)
  obtain ⟨R, hR⟩ := hb.subset_ball 0
  obtain ⟨k, hk⟩ := exists_nat_gt (max (n : ℝ) R)
  have h1 : pt ((k : ℕ) : ℂ) ∈ interior t := hn (by
    show (n : ℝ) ≤ ‖((k : ℕ) : ℂ)‖
    simpa using ((le_max_left _ _).trans hk.le))
  refine ⟨_, interior_subset h1, ⟨_, fun h => ?_, rfl⟩⟩
  have h3 := hR h
  rw [mem_ball_zero_iff] at h3
  have h4 : (k : ℝ) < R := by simpa using h3
  exact absurd (h4.trans_le (le_max_right (n : ℝ) R)) (not_lt.2 hk.le)

theorem toPole_mem {w z : ℂ} {F : Window} : toPole w (pt z) ∈ onSphere F ↔ z ∈ points (dn w F) := by
  by_cases h : z = w
  · rw [h, toPole_self]
    exact ⟨fun h => absurd h (P201.pole_onSphere F), fun h => absurd rfl h.1⟩
  · rw [Lib.HydroBdry.toPole_pt (sub_ne_zero.2 h), P201.mem_onSphere]
    exact ⟨fun h' => ⟨h, h'⟩, fun h' => h'.2⟩

theorem far_bound {F : Window} (h0 : (0 : ℂ) ∉ closure (points F)) : Bornology.IsBounded (points (dn w F)) := by
  obtain ⟨r, hr, hB⟩ := Metric.isOpen_iff.1 isClosed_closure.isOpen_compl 0 h0
  refine isBounded_closedBall.subset (t := closedBall w r⁻¹) fun z hz => ?_
  have h1 : r ≤ ‖inv w z‖ := by
    by_contra h
    exact hB (mem_ball_zero_iff.2 (not_le.1 h)) (subset_closure hz.2)
  unfold inv at h1
  rw [norm_inv] at h1
  rw [mem_closedBall, dist_eq_norm]
  have h2 : 0 < ‖z - w‖ := norm_pos_iff.2 (sub_ne_zero.2 hz.1)
  rwa [le_inv_comm₀ hr h2] at h1

/-- **The outside of the image is connected.** -/
theorem dn_compl {G : Window} (hb : Bornology.IsBounded (points G)) (hc : IsPreconnected (points G)ᶜ)
    (h0 : (0 : ℂ) ∈ points G ∨ (0 : ℂ) ∉ closure (points G)) : IsConnected (points (dn w G))ᶜ := by
  have hT : IsPreconnected (toPole w ⁻¹' (onSphere G)ᶜ) := by
    exact (toPole w).isPreconnected_preimage.2 (sphere_of_plane hb hc)
  have hw : w ∈ (points (dn w G))ᶜ := fun h => h.1 rfl
  rcases h0 with h0 | h0
  · refine ⟨⟨w, hw⟩, conn_onSphere.1 ?_⟩
    have e : pt '' (points (dn w G))ᶜ = toPole w ⁻¹' (onSphere G)ᶜ := by
      ext x
      induction x using OnePoint.rec with
      | infty =>
        constructor
        · rintro ⟨x, -, e⟩; exact absurd e (OnePoint.coe_ne_infty x)
        · intro h; exact absurd (show toPole w pole ∈ onSphere G by
            rw [IGBlueprint.Lib.SphereRiemann.toPole_pole]; exact P201.mem_onSphere.2 h0) h
      | coe z =>
        constructor
        · rintro ⟨x, hx, e⟩
          rw [← OnePoint.coe_injective e]
          exact fun h => hx (toPole_mem.1 h)
        · intro h; exact ⟨z, fun h' => h (toPole_mem.2 h'), rfl⟩
    rw [e]; exact hT
  · refine plane_of_sphere (far_bound h0) ?_
    have e : (onSphere (dn w G))ᶜ = toPole w ⁻¹' (onSphere G)ᶜ := by
      ext x
      induction x using OnePoint.rec with
      | infty =>
        refine ⟨fun _ h => h0 (subset_closure (P201.mem_onSphere.1 ?_)), fun _ => P201.pole_onSphere _⟩
        rw [← IGBlueprint.Lib.SphereRiemann.toPole_pole w]; exact h
      | coe z => exact not_congr (P201.mem_onSphere.trans toPole_mem.symm)
    rw [e]; exact hT

/-- **The image of a bounded simply connected window.** -/
theorem dn_dirichlet {F : Window} (hF : IsDirichletDomain F) (hb : Bornology.IsBounded (points F))
    (h0 : (0 : ℂ) ∈ points F ∨ (0 : ℂ) ∉ closure (points F)) : IsDirichletDomain (dn w F) := by
  have hcF : IsConnected (points F) ∧ IsPreconnected (points F)ᶜ := by
    rcases hF with h | h
    · have := P201.dirichlet_iff1.1 h; exact ⟨this.1, this.2.2.isPreconnected⟩
    · have := P201.dirichlet_iff2.1 h; exact ⟨this.1, this.2.1.2.isPreconnected⟩
  have hco := dn_compl (w := w) hb hcF.2 h0
  obtain ⟨R, hR0, hR⟩ := hb.subset_ball_lt 0 0
  have hne : (points (dn w F)).Nonempty := by
    obtain ⟨x, hx⟩ := hcF.1.nonempty
    obtain ⟨r, hr, hB⟩ := Metric.isOpen_iff.1 F.isOpen x hx
    by_cases hx0 : x = 0
    · refine ⟨ret w ((r / 2 : ℝ) : ℂ), ret_mem (hB ?_) (by exact_mod_cast (half_pos hr).ne')⟩
      rw [hx0, mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (half_pos hr).le]
      exact half_lt_self hr
    · exact ⟨_, ret_mem hx hx0⟩
  have hc : IsConnected (points (dn w F)) := ⟨hne, dn_conn hcF.1.isPreconnected⟩
  rcases h0 with h0 | h0
  · obtain ⟨r, hr, hB⟩ := Metric.isOpen_iff.1 F.isOpen 0 h0
    refine Or.inr (P201.dirichlet_iff2.2 ⟨hc, ⟨?_, hco⟩, ?_⟩)
    · refine isBounded_closedBall.subset (t := closedBall w r⁻¹) fun z hz => ?_
      by_cases hzw : z = w
      · rw [hzw]; exact mem_closedBall_self (by positivity)
      have h1 : r ≤ ‖inv w z‖ := by
        by_contra h
        exact hz ⟨hzw, hB (mem_ball_zero_iff.2 (not_le.1 h))⟩
      unfold inv at h1
      rw [norm_inv] at h1
      rw [mem_closedBall, dist_eq_norm]
      have h2 : 0 < ‖z - w‖ := norm_pos_iff.2 (sub_ne_zero.2 hzw)
      rwa [le_inv_comm₀ hr h2] at h1
    · refine ⟨w, fun h => h.1 rfl, ret w (R : ℂ), fun h => ?_, fun h => ?_⟩
      · have h2 := h.2; rw [inv_ret] at h2
        have h3 := hR h2
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hR0.le] at h3
        exact lt_irrefl _ h3
      · exact hR0.ne' (by exact_mod_cast ret_eq.1 h.symm)
  · exact Or.inl (P201.dirichlet_iff1.2 ⟨hc, far_bound h0, hco⟩)

/-- The disc version of `MoT.S05M7.move`: a chart followed by the map which sends `w` to the pole. -/
theorem disc_move {f : SphereMap} {U : Region} (hf : IsUniformization f disc U) (b : ℂ) :
    IsUniformization (toPole b ∘ f) disc (toPole b '' U) := by
  have hD : IsOpen D := isOpen_ball
  refine ⟨hf.1, ⟨(toPole b).isOpenMap _ hf.2.1.1, hf.2.1.2.image _ (toPole b).continuous.continuousOn⟩,
    (toPole b).injective.injOn.bijOn_image.comp hf.2.2.1, (toPole b).continuous.comp_continuousOn hf.2.2.2.1, fun z hz hne => ?_⟩
  have hzD : z ∈ D := by obtain ⟨x, hx, e⟩ := hz; exact pt_injective e ▸ hx
  have hfc : ∀ y ∈ D, ContinuousAt f (pt y) := fun y hy =>
    hf.2.2.2.1.continuousAt (hf.1.1.mem_nhds (mem_image_of_mem pt hy))
  have key : ∀ y ∈ D, f (pt y) ≠ pole → toPole b (f (pt y)) ≠ pole → DifferentiableAt ℂ (localCoord (toPole b ∘ f)) y := by
    intro y hy h1 h2
    have h3 := MoT.S05M7.pt_localCoord h1
    refine HoloAt.comp (hf.2.2.2.2 y (mem_image_of_mem pt hy) h1) (hfc y hy) h3.symm (MoT.S05M7.holoAt_toPole fun h => h2 ?_)
    rw [← h3, h, toPole_self]
  by_cases h1 : f (pt z) = pole
  · have hMc : ContinuousAt ((toPole b ∘ f) ∘ pt) z :=
      ((toPole b).continuous.continuousAt.comp (hfc z hzD)).comp OnePoint.continuous_coe.continuousAt
    have hc : ContinuousAt (localCoord (toPole b ∘ f)) z := by
      have hv : ContinuousAt value (((toPole b ∘ f) ∘ pt) z) := by
        have : ((toPole b ∘ f) ∘ pt) z = pt 0 := by
          show toPole b (f (pt z)) = _
          rw [h1, IGBlueprint.Lib.SphereRiemann.toPole_pole]
        rw [this]; exact continuousAt_value 0
      exact hv.comp hMc
    refine (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ hc).differentiableAt
    have h2 : ∀ᶠ y in 𝓝 z, toPole b (f (pt y)) ≠ pole := hMc.eventually_ne hne
    filter_upwards [h2.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (hD.mem_nhds hzD)] with y h3 h4 h5
    exact key y h5 (fun h => h4 (pt_injective (hf.2.2.1.injOn (mem_image_of_mem pt h5) (mem_image_of_mem pt hzD) (h.trans h1.symm)))) h3
  · exact key z hzD h1 hne

/-- **A side with the pole is the image of a bounded Jordan window which contains the origin.** -/
theorem side_image {W : Wall} (hW : W.Valid) {s : Side} (hp : pole ∈ W.side s) (hw : pt w ∉ closure (W.side s)) :
    ∃ F : Window, IsJordanWindow F ∧ (0 : ℂ) ∈ points F ∧ sideWindow W s = dn w F := by
  let F : Window := ⟨pt ⁻¹' (toPole w '' W.side s), ((toPole w).isOpenMap _ (P209.side_open hW s)).preimage pt_emb.continuous⟩
  have hps : pole ∉ toPole w '' W.side s := by
    rintro ⟨x, hx, e⟩
    rw [← toPole_self w] at e
    exact hw (subset_closure ((toPole w).injective e ▸ hx))
  have hF : onSphere F = toPole w '' W.side s := by
    ext x
    induction x using OnePoint.rec with
    | infty => exact ⟨fun h => absurd h (P201.pole_onSphere F), fun h => absurd h hps⟩
    | coe z => exact P201.mem_onSphere
  have hs := P205.sideChart_spec hW s
  refine ⟨F, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [hF]
    exact ⟨_, ⟨disc_move hs.1.1 w, (toPole w).continuous.comp_continuousOn hs.1.2⟩, (toPole w).injective.comp_injOn hs.2⟩
  · by_contra hn
    refine hps ?_
    exfalso
    -- the image of the closure misses the pole
    have hc : IsClosed (toPole w '' closure (W.side s)) := (toPole w).isClosedMap _ isClosed_closure
    have hpc : pole ∈ (toPole w '' closure (W.side s))ᶜ := by
      rintro ⟨x, hx, e⟩
      rw [← toPole_self w] at e
      exact hw ((toPole w).injective e ▸ hx)
    obtain ⟨n, hn'⟩ := P209.exists_far hc.isOpen_compl hpc
    refine hn (isBounded_closedBall.subset (t := closedBall 0 (n : ℝ)) fun z hz => ?_)
    rw [mem_closedBall_zero_iff]
    by_contra h
    exact hn' (show (n : ℝ) ≤ ‖z‖ from (not_le.1 h).le) (image_mono subset_closure hz)
  · show pt 0 ∈ toPole w '' W.side s
    exact ⟨pole, hp, IGBlueprint.Lib.SphereRiemann.toPole_pole w⟩
  · refine TopologicalSpace.Opens.ext ?_
    show points (sideWindow W s) = points (dn w F)
    rw [P209.points_sideWindow hW s]
    ext z
    rw [← toPole_mem, hF, (toPole w).injective.mem_set_image]
    rfl

end CriticalFK.P223
