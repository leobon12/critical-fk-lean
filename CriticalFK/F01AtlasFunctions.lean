import CriticalFK.F01Atlas
import CriticalFK.F01Invariance
import Mathlib.Topology.Connected.Clopen

/-! Holomorphic functions and chart construction on a complete complex atlas. -/
noncomputable section
open Set Filter Topology
open IGBlueprint (Sph pole)
namespace CriticalFK.F01.ComplexAtlas
variable {X : Type*} [TopologicalSpace X] (A : ComplexAtlas X)
include A

theorem isOpen_image_complex (S : X ≃ₜ Sph) {U : Set X} (hU : IsOpen U)
    {f : X → ℂ} (hc : ContinuousOn f U) (hi : InjOn f U) : IsOpen (f '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨c, _, hxC⟩ := A.exists_holomorphicChart S x
  let V : Set ℂ := c.target ∩ c.symm ⁻¹' U
  have hV : IsOpen V := c.continuousOn_symm.isOpen_inter_preimage c.open_target hU
  have hxV : c x ∈ V := ⟨c.map_source hxC, by change c.symm (c x) ∈ U; rwa [c.left_inv hxC]⟩
  have hfc : ContinuousOn (fun z => f (c.symm z)) V :=
    hc.comp (c.continuousOn_symm.mono inter_subset_left) (fun _ hz => hz.2)
  have hfi : InjOn (fun z => f (c.symm z)) V :=
    fun z hz w hw he => c.symm.injOn hz.1 hw.1 (hi hz.2 hw.2 he)
  have hO := IGBlueprint.Lib.N11_4Tfr.isOpen_image hV hfc hfi
  have hmem : f x ∈ (fun z => f (c.symm z)) '' V :=
    ⟨c x, hxV, by simpa only [c.left_inv hxC]⟩
  apply mem_of_superset (hO.mem_nhds hmem)
  rintro y ⟨z, hz, rfl⟩
  exact ⟨c.symm z, hz.2, rfl⟩

theorem isOpenMap_restrict_complex (S : X ≃ₜ Sph) {U : Set X} (hU : IsOpen U)
    {f : X → ℂ} (hc : ContinuousOn f U) (hi : InjOn f U) :
    IsOpenMap (U.domRestrict f) := by
  intro V hV
  have hsub : (Subtype.val '' V : Set X) ⊆ U := by
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  have hO := A.isOpen_image_complex S (hU.isOpenMap_subtype_val V hV)
    (hc.mono hsub) (hi.mono hsub)
  have he : f '' (Subtype.val '' V : Set X) = U.domRestrict f '' V := by
    ext y
    constructor
    · rintro ⟨x, ⟨u, hu, rfl⟩, hy⟩
      exact ⟨u, hu, hy⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u.val, ⟨u, hu, rfl⟩, rfl⟩
  rwa [he] at hO

def chartFromInjection (S : X ≃ₜ Sph) {U : Set X} (hU : IsOpen U)
    {f : X → ℂ} (hc : ContinuousOn f U) (hi : InjOn f U) :
    OpenPartialHomeomorph X ℂ := by
  let : Nonempty X := ⟨S.symm pole⟩
  exact OpenPartialHomeomorph.ofContinuousOpenRestrict (hi.toPartialEquiv f U) hc
    (A.isOpenMap_restrict_complex S hU hc hi) hU

theorem chartFromInjection_source (S : X ≃ₜ Sph) {U : Set X} (hU : IsOpen U)
    {f : X → ℂ} (hc : ContinuousOn f U) (hi : InjOn f U) :
    (A.chartFromInjection S hU hc hi).source = U := rfl

theorem chartFromInjection_apply (S : X ≃ₜ Sph) {U : Set X} (hU : IsOpen U)
    {f : X → ℂ} (hc : ContinuousOn f U) (hi : InjOn f U) (x : X) :
    A.chartFromInjection S hU hc hi x = f x := rfl

theorem chartFromInjection_target (S : X ≃ₜ Sph) {U : Set X} (hU : IsOpen U)
    {f : X → ℂ} (hc : ContinuousOn f U) (hi : InjOn f U) :
    (A.chartFromInjection S hU hc hi).target = f '' U := rfl

/-- Holomorphicity in the established local complex structure, with continuity
on the specified set. The set need not be open in this definition. -/
def IsHolomorphicOn (f : X → ℂ) (U : Set X) : Prop :=
  ContinuousOn f U ∧ ∀ (c : OpenPartialHomeomorph X ℂ), A.IsHolomorphicChart c →
    ∀ z ∈ c.target, c.symm z ∈ U → DifferentiableAt ℂ (fun w => f (c.symm w)) z

theorem IsHolomorphicOn.mono {f : X → ℂ} {U V : Set X}
    (hf : A.IsHolomorphicOn f U) (hVU : V ⊆ U) : A.IsHolomorphicOn f V :=
  ⟨hf.1.mono hVU, fun c hc z hz hx => hf.2 c hc z hz (hVU hx)⟩

theorem IsHolomorphicChart.isHolomorphicOn (S : X ≃ₜ Sph)
    {c : OpenPartialHomeomorph X ℂ} (hc : A.IsHolomorphicChart c) :
    A.IsHolomorphicOn c c.source := by
  refine ⟨c.continuousOn, ?_⟩
  intro d hd z hz hx
  exact (A.holomorphicChart_compatible S d c hd hc).differentiableAt
    ((A.isOpen_chartOverlap d c).mem_nhds ⟨hz, hx⟩)

theorem chartFromInjection_holomorphic (S : X ≃ₜ Sph)
    {U : Set X} (hU : IsOpen U) {f : X → ℂ}
    (hf : A.IsHolomorphicOn f U) (hi : InjOn f U) :
    A.IsHolomorphicChart (A.chartFromInjection S hU hf.1 hi) := by
  intro e he z hz hx
  exact hf.2 e (A.chart_mem_holomorphic he) z hz hx


theorem IsHolomorphicOn.congr {f g : X → ℂ} {U : Set X}
    (hf : A.IsHolomorphicOn f U) (hU : IsOpen U) (he : EqOn g f U) :
    A.IsHolomorphicOn g U := by
  refine ⟨hf.1.congr he, ?_⟩
  intro c hc z hz hx
  apply (hf.2 c hc z hz hx).congr_of_eventuallyEq
  filter_upwards [(c.continuousAt_symm hz) (hU.mem_nhds hx)] with w hw
  exact he hw

theorem IsHolomorphicOn.union {f : X → ℂ} {U V : Set X}
    (hf : A.IsHolomorphicOn f U) (hg : A.IsHolomorphicOn f V)
    (hU : IsOpen U) (hV : IsOpen V) : A.IsHolomorphicOn f (U ∪ V) := by
  refine ⟨hf.1.union_of_isOpen hg.1 hU hV, ?_⟩
  intro c hc z hz hx
  rcases hx with hx | hx
  · exact hf.2 c hc z hz hx
  · exact hg.2 c hc z hz hx

theorem IsHolomorphicOn.comp {f : X → ℂ} {U : Set X}
    (hf : A.IsHolomorphicOn f U) {g : ℂ → ℂ} {V : Set ℂ}
    (hV : IsOpen V) (hg : DifferentiableOn ℂ g V) (hm : MapsTo f U V) :
    A.IsHolomorphicOn (g ∘ f) U := by
  refine ⟨hg.continuousOn.comp hf.1 hm, ?_⟩
  intro c hc z hz hx
  exact (hg.differentiableAt (hV.mem_nhds (hm hx))).comp z (hf.2 c hc z hz hx)

theorem isHolomorphicOn_of_local {f : X → ℂ} {U : Set X}
    (hlocal : ∀ x ∈ U, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ A.IsHolomorphicOn f V) :
    A.IsHolomorphicOn f U := by
  constructor
  · intro x hx
    obtain ⟨V, hV, hxV, hf⟩ := hlocal x hx
    exact (hf.1.continuousAt (hV.mem_nhds hxV)).continuousWithinAt
  · intro c hc z hz hx
    obtain ⟨V, _, hxV, hf⟩ := hlocal _ hx
    exact hf.2 c hc z hz hxV

theorem holomorphicOn_chart_comp (S : X ≃ₜ Sph)
    (c : OpenPartialHomeomorph X ℂ) (hc : A.IsHolomorphicChart c)
    {V : Set ℂ} (hV : IsOpen V) {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g V) :
    A.IsHolomorphicOn (g ∘ c) (c.source ∩ c ⁻¹' V) := by
  have hf : A.IsHolomorphicOn c (c.source ∩ c ⁻¹' V) :=
    IsHolomorphicOn.mono A (hc.isHolomorphicOn A S) inter_subset_left
  exact IsHolomorphicOn.comp A hf hV hg (fun _ hx => hx.2)


variable [CompactSpace X]

theorem punctured_nhds_neBot (S : X ≃ₜ Sph) (p : X) : NeBot (𝓝[≠] p) := by
  have he : S.symm ⁻¹' ({p}ᶜ : Set X) = ({S p}ᶜ : Set Sph) := by
    ext z
    simp only [mem_preimage, mem_compl_iff, mem_singleton_iff, S.symm_apply_eq]
  have hm := S.symm.isOpenEmbedding.map_nhdsWithin_preimage_eq ({p}ᶜ) (S p)
  rw [he, S.symm_apply_apply] at hm
  rw [← hm]
  infer_instance

theorem spherical_injection_isOpenMap (S : X ≃ₜ Sph) {f : X → Sph}
    (hc : Continuous f) (hi : Function.Injective f) : IsOpenMap f := by
  intro V hV
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨c, _, hxC⟩ := A.exists_holomorphicChart S x
  let U : Set ℂ := c.target ∩ c.symm ⁻¹' V
  have hU : IsOpen U := c.continuousOn_symm.isOpen_inter_preimage c.open_target hV
  have hxU : c x ∈ U := ⟨c.map_source hxC, by change c.symm (c x) ∈ V; rwa [c.left_inv hxC]⟩
  have hfc : ContinuousOn (fun z => f (c.symm z)) U :=
    hc.comp_continuousOn (c.continuousOn_symm.mono inter_subset_left)
  have hfi : InjOn (fun z => f (c.symm z)) U :=
    fun z hz w hw he => c.symm.injOn hz.1 hw.1 (hi he)
  have hO := isOpen_image_sphere hU hfc hfi
  have hmem : f x ∈ (fun z => f (c.symm z)) '' U :=
    ⟨c x, hxU, by simpa only [c.left_inv hxC]⟩
  apply mem_of_superset (hO.mem_nhds hmem)
  rintro y ⟨z, hz, rfl⟩
  exact ⟨c.symm z, hz.2, rfl⟩

theorem spherical_injection_surjective (S : X ≃ₜ Sph) {f : X → Sph}
    (hc : Continuous f) (hi : Function.Injective f) : Function.Surjective f := by
  have hop : IsOpen (range f) := (A.spherical_injection_isOpenMap S hc hi).isOpen_range
  have hcl : IsClosed (range f) := hc.isClosedMap.isClosed_range
  have he : range f = univ := (show IsClopen (range f) from ⟨hcl, hop⟩).eq_univ
    ⟨f (S.symm pole), mem_range_self _⟩
  intro y
  change y ∈ range f
  rw [he]
  exact mem_univ y


end CriticalFK.F01.ComplexAtlas
