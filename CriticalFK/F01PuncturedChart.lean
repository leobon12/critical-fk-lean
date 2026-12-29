import CriticalFK.F01ChartTransitions
import CriticalFK.F01PunctureExtension
import CriticalFK.F01PointCompletion
import CriticalFK.F01SphereCompletion

/-! Completing a holomorphic coordinate on the complement of one vertex. -/

noncomputable section
open Set Metric Filter Topology
open IGBlueprint (Sph pt pole)
open QLE.StatementC

namespace CriticalFK.F01.SidePairing
variable {n : ℕ} (P : SidePairing n)

theorem exists_uniformization_of_punctured_chart (S : P.Space ≃ₜ Sph)
    (s : Fin n × Fin 3) (c : OpenPartialHomeomorph P.Space ℂ)
    (hc : P.IsHolomorphicChart c) (hcs : c.source = {P.vertexMap s}ᶜ) :
    ∃ f : P.Space ≃ₜ Sph, P.IsUniformization f := by
  classical
  let : T2Space P.Space := S.isEmbedding.t2Space
  let v := P.vertexMap s
  let d := P.vertexChart S s
  let r := P.coneRadius s (1 / 4)
  have hr : 0 < r := P.coneRadius_pos s (by norm_num)
  have hdv : v ∈ d.source := P.vertex_mem_vertexChart S s
  have hd0 : d v = 0 := P.vertexChart_vertex S s
  have hdt : d.target = ball 0 r := P.vertexChart_target S s
  have hsource (x : P.Space) : x ∈ c.source ↔ x ≠ v := by rw [hcs]; rfl
  have hnonzero {z : ℂ} (hz : z ∈ d.target) (hn : z ≠ 0) : d.symm z ≠ v := by
    intro he
    apply hn
    rw [← d.right_inv hz, he, hd0]
  let g : ℂ → ℂ := fun z => c (d.symm z)
  have hgd : DifferentiableOn ℂ g (ball 0 r \ {0}) := by
    apply (P.holomorphicChart_compatible S d c (P.vertexChart_holomorphic S s) hc).mono
    intro z hz
    have hzt : z ∈ d.target := hdt ▸ hz.1
    exact ⟨hzt, (hsource _).mpr (hnonzero hzt hz.2)⟩
  have hgi : InjOn g (ball 0 r \ {0}) := by
    intro z hz w hw he
    have hzt : z ∈ d.target := hdt ▸ hz.1
    have hwt : w ∈ d.target := hdt ▸ hw.1
    exact d.symm.injOn hzt hwt (c.injOn
      ((hsource _).mpr (hnonzero hzt hz.2)) ((hsource _).mpr (hnonzero hwt hw.2)) he)
  obtain ⟨δ, F, hδ, hδr, hFc, _, hFe, _⟩ :=
    univalent_puncture_spherical_extension hr hgd hgi
  let f : P.Space → Sph := Function.update (fun x => pt (c x)) v (F 0)
  have hfv : f v = F 0 := by simp [f]
  have hfoff (x : P.Space) (hx : x ≠ v) : f x = pt (c x) :=
    Function.update_of_ne hx _ _
  have hagree {x : P.Space} (hx : x ∈ d.source) (hδx : d x ∈ ball 0 δ) :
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
  have hop : ∀ V : Set P.Space, IsOpen V → v ∉ V → IsOpen (f '' V) := by
    intro V hV hv
    have hVc : V ⊆ c.source := fun x hx => (hsource x).mpr (fun he => hv (he ▸ hx))
    have him : f '' V = (fun z : ℂ => pt z) '' (c '' V) := by
      rw [image_image]
      apply image_congr
      intro x hx
      exact hfoff x ((hsource x).mp (hVc hx))
    rw [him]
    exact OnePoint.isOpenMap_coe _ (c.isOpen_image_of_subset_source hV hVc)
  let : NeBot (𝓝[≠] v) := P.punctured_nhds_neBot S v
  have hfinj : Function.Injective f := injective_of_injOn_compl_singleton hcv hif hop
  have hfsurj := P.spherical_injection_surjective S hcf hfinj
  let e : P.Space ≃ Sph := Equiv.ofBijective f ⟨hfinj, hfsurj⟩
  let H : P.Space ≃ₜ Sph := hcf.homeoOfEquivCompactToT2 (f := e)
  refine ⟨H, ?_⟩
  intro a ha z hz
  have hvvert : v ∈ P.vertices := ⟨s, rfl⟩
  have hno {w : ℂ} (hw : w ∈ a.target) : a.symm w ≠ v := by
    intro he
    exact ha.1 _ (a.map_target hw) (he.symm ▸ hvvert)
  have hfz : H (a.symm z) = pt (c (a.symm z)) := hfoff _ (hno hz)
  have hdiff := hc a ha z hz ((hsource _).mpr (hno hz))
  apply hdiff.congr_of_eventuallyEq
  filter_upwards [a.open_target.mem_nhds hz] with w hw
  change coordNear (H (a.symm z)) (f (a.symm w)) = c (a.symm w)
  rw [hfz, hfoff _ (hno hw), coordNear,
    if_neg (show pt (c (a.symm z)) ≠ pole from OnePoint.coe_ne_infty _)]
  rfl

end CriticalFK.F01.SidePairing
