import CriticalFK.F01AtlasLimits
import CriticalFK.F01PointChartCompletion

/-! Completion and two-chart uniformization for an arbitrary complex atlas
on a compact topological sphere. -/
noncomputable section
open Set Metric Filter Topology
open IGBlueprint (Sph pt pole)
open QLE.StatementC
namespace CriticalFK.F01.ComplexAtlas
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] (A : ComplexAtlas X)
theorem exists_uniformization_of_complement_chart (S : X ≃ₜ Sph)
    (v : X) (d c : OpenPartialHomeomorph X ℂ)
    (hd : A.IsHolomorphicChart d) (hc : A.IsHolomorphicChart c)
    {r : ℝ} (hr : 0 < r) (hdv : v ∈ d.source) (hd0 : d v = 0)
    (hdt : d.target = ball 0 r) (hcs : c.source = {v}ᶜ) :
    ∃ f : X ≃ₜ Sph, A.IsUniformization f := by
  classical
  let : T2Space X := S.isEmbedding.t2Space
  have hsource (x : X) : x ∈ c.source ↔ x ≠ v := by rw [hcs]; rfl
  have hnonzero {z : ℂ} (hz : z ∈ d.target) (hn : z ≠ 0) : d.symm z ≠ v := by
    intro he
    apply hn
    rw [← d.right_inv hz, he, hd0]
  let g : ℂ → ℂ := fun z => c (d.symm z)
  have hgd : DifferentiableOn ℂ g (ball 0 r \ {0}) := by
    apply (A.holomorphicChart_compatible S d c hd hc).mono
    intro z hz
    have hzt : z ∈ d.target := hdt ▸ hz.1
    exact ⟨hzt, (hsource _).mpr (hnonzero hzt hz.2)⟩
  have hgi : InjOn g (ball 0 r \ {0}) := by
    intro z hz w hw he
    have hzt : z ∈ d.target := hdt ▸ hz.1
    have hwt : w ∈ d.target := hdt ▸ hw.1
    exact d.symm.injOn hzt hwt (c.injOn
      ((hsource _).mpr (hnonzero hzt hz.2)) ((hsource _).mpr (hnonzero hwt hw.2)) he)
  obtain ⟨δ, F, hδ, hδr, hFc, _, hFe, hFd⟩ :=
    univalent_puncture_spherical_extension hr hgd hgi
  let f : X → Sph := Function.update (fun x => pt (c x)) v (F 0)
  have hfv : f v = F 0 := by simp [f]
  have hfoff (x : X) (hx : x ≠ v) : f x = pt (c x) :=
    Function.update_of_ne hx _ _
  have hagree {x : X} (hx : x ∈ d.source) (hδx : d x ∈ ball 0 δ) :
      f x = F (d x) := by
    by_cases hxv : x = v
    · subst x
      rw [hfv, hd0]
    have hdx : d x ≠ 0 := fun he => hxv (d.injOn hx hdv (he.trans hd0.symm))
    rw [hfoff x hxv, hFe (d x) hδx hdx]
    change pt (c x) = pt (c (d.symm (d x)))
    rw [d.left_inv hx]
  have hzero : (0 : ℂ) ∈ ball 0 δ := mem_ball_self hδ
  have hnear : ∀ᶠ x in 𝓝 v, x ∈ d.source ∧ d x ∈ ball 0 δ := by
    have hball : ball (0 : ℂ) δ ∈ 𝓝 (d v) := by
      rw [hd0]
      exact isOpen_ball.mem_nhds hzero
    exact inter_mem (d.open_source.mem_nhds hdv) ((d.continuousAt hdv) hball)
  have hcv : ContinuousAt f v := by
    have hF0 := hFc.continuousAt (isOpen_ball.mem_nhds hzero)
    have hcomp : ContinuousAt (fun x => F (d x)) v := by
      apply ContinuousAt.comp (f := d) _ (d.continuousAt hdv)
      simpa only [hd0] using hF0
    apply hcomp.congr_of_eventuallyEq
    filter_upwards [hnear] with x hx
    exact hagree hx.1 hx.2
  have hcf : Continuous f := continuous_iff_continuousAt.mpr fun x => by
    by_cases hxv : x = v
    · subst x; exact hcv
    have hxc := (hsource x).mpr hxv
    have hcont : ContinuousAt (fun y => pt (c y)) x :=
      OnePoint.continuous_coe.continuousAt.comp (c.continuousAt hxc)
    apply hcont.congr_of_eventuallyEq
    filter_upwards [c.open_source.mem_nhds hxc] with y hy
    exact hfoff y ((hsource y).mp hy)
  have hif : InjOn f ({v}ᶜ) := by
    intro x hx y hy he
    rw [hfoff x hx, hfoff y hy] at he
    exact c.injOn ((hsource x).mpr hx) ((hsource y).mpr hy) (OnePoint.coe_injective he)
  have hop : ∀ V : Set X, IsOpen V → v ∉ V → IsOpen (f '' V) := by
    intro V hV hv
    have hVc : V ⊆ c.source := fun x hx => (hsource x).mpr (fun he => hv (he ▸ hx))
    have him : f '' V = (fun z : ℂ => pt z) '' (c '' V) := by
      rw [image_image]
      apply image_congr
      intro x hx
      exact hfoff x ((hsource x).mp (hVc hx))
    rw [him]
    exact OnePoint.isOpenMap_coe _ (c.isOpen_image_of_subset_source hV hVc)
  let : NeBot (𝓝[≠] v) := A.punctured_nhds_neBot S v
  have hfinj : Function.Injective f := injective_of_injOn_compl_singleton hcv hif hop
  have hfsurj := A.spherical_injection_surjective S hcf hfinj
  let e : X ≃ Sph := Equiv.ofBijective f ⟨hfinj, hfsurj⟩
  let H : X ≃ₜ Sph := hcf.homeoOfEquivCompactToT2 (f := e)
  refine ⟨H, ?_⟩
  intro a ha z hz
  by_cases hzv : a.symm z = v
  · have hdz : d (a.symm z) = 0 := hzv ▸ hd0
    have hbase : H (a.symm z) = F 0 := by
      change f (a.symm z) = F 0
      rw [hzv, hfv]
    have hda := hd a ha z hz (hzv.symm ▸ hdv)
    have hFdz : DifferentiableAt ℂ (fun w => coordNear (F 0) (F w)) (d (a.symm z)) := by
      simpa only [hdz] using hFd 0 hzero
    apply (hFdz.comp z hda).congr_of_eventuallyEq
    have hvn : {x | x ∈ d.source ∧ d x ∈ ball 0 δ} ∈ 𝓝 (a.symm z) := by
      rw [hzv]
      exact hnear
    have hnearz : ∀ᶠ w in 𝓝 z, a.symm w ∈ d.source ∧ d (a.symm w) ∈ ball 0 δ :=
      (a.continuousAt_symm hz) hvn
    filter_upwards [hnearz] with w hw
    change coordNear (H (a.symm z)) (f (a.symm w)) = coordNear (F 0) (F (d (a.symm w)))
    rw [hbase, hagree hw.1 hw.2]
  · have hxc := (hsource _).mpr hzv
    have hfz : H (a.symm z) = pt (c (a.symm z)) := hfoff _ hzv
    have hdiff := hc a ha z hz hxc
    apply hdiff.congr_of_eventuallyEq
    filter_upwards [(a.continuousAt_symm hz) (c.open_source.mem_nhds hxc)] with w hw
    change coordNear (H (a.symm z)) (f (a.symm w)) = c (a.symm w)
    rw [hfz, hfoff _ ((hsource _).mp hw), coordNear,
      if_neg (show pt (c (a.symm z)) ≠ pole from OnePoint.coe_ne_infty _)]
    rfl
theorem exists_uniformization_of_two_charts (S : X ≃ₜ Sph)
    (c d : OpenPartialHomeomorph X ℂ)
    (hc : A.IsHolomorphicChart c) (hd : A.IsHolomorphicChart d)
    (hct : c.target = ball 0 1) (hcover : c.source ∪ d.source = univ) :
    ∃ f : X ≃ₜ Sph, A.IsUniformization f := by
  obtain ⟨q, ⟨E⟩⟩ := A.two_charts_diskExhaustion S c d hc hd hct hcover
  obtain ⟨a, ha, has⟩ := E.exists_global_chart S
  have h0 : (0 : ℂ) ∈ c.target := hct ▸ mem_ball_self one_pos
  exact A.exists_uniformization_of_complement_chart S (c.symm 0) c a hc ha
    one_pos (c.map_target h0) (c.right_inv h0) hct has

end CriticalFK.F01.ComplexAtlas
