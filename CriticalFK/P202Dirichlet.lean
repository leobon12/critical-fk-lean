import CriticalFK.P202Measurable
import IGBlueprint.Lib.SphereTopology
import InteractingSLE.Foundations.Complex.RiemannMap
import SupercriticalConformalCovariance.ZBConformal.Covariance
import IGBlueprint.Lib.N25_3FinAdm

/-! P202: the cells of a layer are again Dirichlet domains (simply connected on the sphere), and a Dirichlet
domain admits the zero-boundary field. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint Metric LQGMetric
open Lib.SphereTopology
open SupercriticalConformalCovariance (IsConformalBijection)

namespace CriticalFK.P202
open S10

theorem isRegion_disc : IsRegion disc := by
  refine ⟨OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball, ?_⟩
  exact ((convex_ball (0 : ℂ) 1).isConnected ⟨0, mem_ball_self one_pos⟩).image _
    OnePoint.continuous_coe.continuousOn

theorem pt_inj {z w : ℂ} (h : pt z = pt w) : z = w := OnePoint.coe_injective h

theorem isOpen_onSphere (U : Window) : IsOpen (onSphere U) := OnePoint.isOpenEmbedding_coe.isOpenMap _ U.isOpen

/-- A conformal bijection of the disk, followed by a homeomorphism of the sphere which is holomorphic off its
pole, is a uniformization. -/
theorem uniformization_of {W : Set ℂ} (hW : IsOpen W) (hc : IsConnected W) (hs : IsSimplyConnected W)
    (hne : W ≠ univ) (T : Sph ≃ₜ Sph)
    (hT : ∀ w ∈ W, T (pt w) ≠ pole → DifferentiableAt ℂ (localCoord T) w) :
    ∃ f, IsUniformization f disc (T '' (pt '' W)) := by
  obtain ⟨z0, hz0⟩ := hc.nonempty
  obtain ⟨φ, ⟨hd, hb⟩, -⟩ := InteractingSLE.exists_isConformalBijection_ball hW hc hs hne hz0
  let g : ℂ → ℂ := Function.invFunOn φ W
  have hg : BijOn g (ball 0 1) W := (InvOn.symm ⟨hb.injOn.leftInvOn_invFunOn, hb.surjOn.rightInvOn_invFunOn⟩).bijOn
    (hb.surjOn.mapsTo_invFunOn) hb.mapsTo
  have hgd : DifferentiableOn ℂ g (ball 0 1) := by
    have h := InteractingSLE.isConformalBijection_invFunOn hW ⟨hd, hb⟩
    exact h.1
  let F : SphereMap := fun x => T (atInfinity g x)
  have hF : ∀ z, F (pt z) = T (pt (g z)) := fun z => rfl
  refine ⟨F, isRegion_disc, ⟨T.isOpenMap _ (OnePoint.isOpenEmbedding_coe.isOpenMap _ hW),
    (hc.image _ OnePoint.continuous_coe.continuousOn).image _ T.continuous.continuousOn⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨pt (g z), ⟨g z, hg.mapsTo hz, rfl⟩, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ h
    rw [hF, hF] at h
    rw [hg.injOn hz hw (pt_inj (T.injective h))]
  · rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hg.surjOn hw
    exact ⟨pt z, ⟨z, hz, rfl⟩, rfl⟩
  · have h1 : ContinuousOn (fun z => T (pt (g z))) (ball 0 1) :=
      T.continuous.comp_continuousOn (OnePoint.continuous_coe.comp_continuousOn hgd.continuousOn)
    rintro _ ⟨z, hz, rfl⟩
    have h2 := (h1.continuousAt (isOpen_ball.mem_nhds hz))
    have h3 : ContinuousAt F (pt z) := by
      show ContinuousAt F ((z : ℂ) : OnePoint ℂ)
      rw [OnePoint.continuousAt_coe]
      exact h2
    exact h3.continuousWithinAt
  · rintro z ⟨z', hz, h⟩ hp
    have e := pt_inj h; subst e
    rw [hF] at hp
    have h1 := hT (g z') (hg.mapsTo hz) hp
    have h2 : DifferentiableAt ℂ g z' := hgd.differentiableAt (isOpen_ball.mem_nhds hz)
    exact h1.comp z' h2

/-- **A region of the sphere whose complement is connected and has two points is a conformal disk.** -/
theorem exists_uniformization {V : Region} (hV : IsRegion V) (hc : IsConnected Vᶜ) (hn : (Vᶜ).Nontrivial) :
    ∃ f, IsUniformization f disc V := by
  have hcomp : ∀ {X : Region}, IsRegion X → IsComp (Xᶜ)ᶜ X := fun {X} hX => by
    obtain ⟨z, hz⟩ := hX.2.nonempty
    refine ⟨z, by rwa [compl_compl], ?_⟩
    rw [compl_compl]
    exact (hX.2.isPreconnected.connectedComponentIn hz).symm
  by_cases hp : pole ∈ V
  · obtain ⟨x, hx, y, hy, hxy⟩ := hn
    obtain ⟨a, ha⟩ : ∃ a : ℂ, pt a ∈ Vᶜ := by
      induction x using OnePoint.rec with
      | infty => exact absurd hp hx
      | coe a => exact ⟨a, hx⟩
    obtain ⟨ho, hcn, hs⟩ := isSimplyConnected_toPole hV.1.isClosed_compl hc ha (hcomp hV)
    have hpn : pole ∉ toPole a '' V := by
      rintro ⟨v, hv, h⟩
      have : v = pt a := (toPole a).injective (h.trans (toPole_self a).symm)
      exact ha (this ▸ hv)
    have hne : pt ⁻¹' (toPole a '' V) ≠ univ := by
      intro h
      have hall : ∀ v : Sph, v ≠ pole → v ∈ toPole a '' V := by
        intro v hv
        induction v using OnePoint.rec with
        | infty => exact absurd rfl hv
        | coe w => exact (h ▸ mem_univ w : w ∈ pt ⁻¹' (toPole a '' V))
      have key : ∀ v ∈ Vᶜ, v = pt a := fun v hv => by
        by_contra hva
        have h1 : toPole a v ≠ pole := fun h2 => hva ((toPole a).injective (h2.trans (toPole_self a).symm))
        obtain ⟨u, hu, hue⟩ := hall _ h1
        exact hv ((toPole a).injective hue ▸ hu)
      exact hxy ((key x hx).trans (key y hy).symm)
    have hdiff : ∀ w ∈ pt ⁻¹' (toPole a '' V), (toPole a).symm (pt w) ≠ pole →
        DifferentiableAt ℂ (localCoord (toPole a).symm) w := by
      intro w _ hw
      have e : ∀ v : ℂ, v ≠ 0 → (toPole a).symm (pt v) = pt (v⁻¹ + a) := fun v hv => by
        rw [Homeomorph.symm_apply_eq, toPole_apply_pt, add_sub_cancel_right, invert_pt_of_ne (inv_ne_zero hv), inv_inv]
      have hw0 : w ≠ 0 := by
        rintro rfl
        apply hw
        rw [Homeomorph.symm_apply_eq]
        rfl
      have h1 : DifferentiableAt ℂ (fun v : ℂ => v⁻¹ + a) w := (differentiableAt_inv hw0).add_const a
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ne.mem_nhds hw0] with v hv
      show value ((toPole a).symm (pt v)) = _
      rw [e v hv]; rfl
    obtain ⟨f, hf⟩ := uniformization_of ho hcn hs hne (toPole a).symm hdiff
    refine ⟨f, ?_⟩
    have e : (toPole a).symm '' (toPole a '' V) = V := by
      rw [image_image]; simp
    rwa [image_preimage_pt hpn, e] at hf
  · obtain ⟨ho, hcn, hs⟩ := isSimplyConnected_preimage_pt hV.1.isClosed_compl hc hp (hcomp hV)
    have hne : pt ⁻¹' V ≠ univ := by
      intro h
      obtain ⟨x, hx, y, hy, hxy⟩ := hn
      have key : ∀ v ∈ Vᶜ, v = pole := fun v hv => by
        induction v using OnePoint.rec with
        | infty => rfl
        | coe w => exact absurd (h ▸ mem_univ w : w ∈ pt ⁻¹' V) hv
      exact hxy ((key x hx).trans (key y hy).symm)
    obtain ⟨f, hf⟩ := uniformization_of ho hcn hs hne (Homeomorph.refl Sph) fun w _ _ => differentiableAt_id
    refine ⟨f, ?_⟩
    rw [image_preimage_pt hp] at hf
    simpa using hf

/-- The converse, for the admissibility: a conformal image of the disk off finitely many points. -/
theorem admissible_of_uniformization {f : SphereMap} {V : Region} (hf : IsUniformization f disc V) {U : Window}
    (hU : onSphere U ⊆ V) (hp : pole ∉ onSphere U) : ZBAdmissible U := by
  obtain ⟨-, -, hb, hc, hd⟩ := hf
  have hc1 : ContinuousOn (fun z : ℂ => f (pt z)) (ball 0 1) :=
    hc.comp OnePoint.continuous_coe.continuousOn fun z hz => ⟨z, hz, rfl⟩
  let W : Window := ⟨ball 0 1 ∩ (fun z : ℂ => f (pt z)) ⁻¹' onSphere U,
    hc1.isOpen_inter_preimage isOpen_ball (isOpen_onSphere U)⟩
  let F : ℂ → ℂ := localCoord f
  have hF : ∀ z ∈ (W : Set ℂ), pt (F z) = f (pt z) ∧ F z ∈ (U : Set ℂ) := by
    rintro z ⟨-, u, hu, he⟩
    have : F z = u := by
      show value (f (pt z)) = u
      rw [show f (pt z) = pt u from he.symm]; rfl
    rw [this]; exact ⟨he, hu⟩
  have hconf : IsConformalBijection F (W : Set ℂ) (U : Set ℂ) := by
    refine ⟨fun z hz => (hd z ⟨z, hz.1, rfl⟩ fun h => hp ?_).differentiableWithinAt, fun z hz => (hF z hz).2, ?_, ?_⟩
    · rw [← h]; exact hz.2
    · intro z hz w hw h
      have e : f (pt z) = f (pt w) := by rw [← (hF z hz).1, ← (hF w hw).1, h]
      exact pt_inj (hb.injOn ⟨z, hz.1, rfl⟩ ⟨w, hw.1, rfl⟩ e)
    · intro u hu
      obtain ⟨_, ⟨z, hz, rfl⟩, he⟩ := hb.surjOn (hU ⟨u, hu, rfl⟩)
      have hzW : z ∈ (W : Set ℂ) := ⟨hz, ⟨u, hu, he.symm⟩⟩
      exact ⟨z, hzW, pt_inj ((hF z hzW).1.trans he)⟩
  exact SupercriticalConformalCovariance.ZBConformal.zbAdmissible_of_conf
    (InteractingSLE.isConformalBijection_invFunOn W.isOpen hconf)
    (LQGMetric.zbAdmissible_of_isBounded (isBounded_ball.subset inter_subset_left))

theorem admissible_of_dirichlet {U : Window} (hU : IsDirichletDomain U) : ZBAdmissible U := by
  have hp : pole ∉ onSphere U := by rintro ⟨_, _, h⟩; exact OnePoint.coe_ne_infty _ h
  rcases hU with ⟨⟨f, hf⟩, -⟩ | ⟨f, hf⟩
  · exact admissible_of_uniformization hf Subset.rfl hp
  · exact admissible_of_uniformization hf subset_union_left hp

/-- The plane is not a Dirichlet domain. -/
theorem ne_univ_of_dirichlet {U : Window} (hU : IsDirichletDomain U) : points U ≠ univ := by
  intro h
  have : U = ⊤ := TopologicalSpace.Opens.ext h
  exact Lib.N25_3Fin.not_adm_top (this ▸ admissible_of_dirichlet hU)

end CriticalFK.P202
