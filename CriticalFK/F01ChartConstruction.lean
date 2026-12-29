import CriticalFK.F01ChartTransitions

/-! Producing charts from injective holomorphic functions on open surface sets. -/

noncomputable section
open Set Filter Topology
open IGBlueprint (Sph pole)

namespace CriticalFK.F01.SidePairing
variable {n : ℕ} (P : SidePairing n)

theorem isOpen_image_complex (S : P.Space ≃ₜ Sph) {U : Set P.Space} (hU : IsOpen U)
    {f : P.Space → ℂ} (hc : ContinuousOn f U) (hi : InjOn f U) : IsOpen (f '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨c, _, hxC⟩ := P.exists_holomorphicChart S x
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

theorem isOpenMap_restrict_complex (S : P.Space ≃ₜ Sph) {U : Set P.Space} (hU : IsOpen U)
    {f : P.Space → ℂ} (hc : ContinuousOn f U) (hi : InjOn f U) :
    IsOpenMap (U.domRestrict f) := by
  intro V hV
  have hsub : (Subtype.val '' V : Set P.Space) ⊆ U := by
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  have hO := P.isOpen_image_complex S (hU.isOpenMap_subtype_val V hV)
    (hc.mono hsub) (hi.mono hsub)
  have he : f '' (Subtype.val '' V : Set P.Space) = U.domRestrict f '' V := by
    ext y
    constructor
    · rintro ⟨x, ⟨u, hu, rfl⟩, hy⟩
      exact ⟨u, hu, hy⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u.val, ⟨u, hu, rfl⟩, rfl⟩
  rwa [he] at hO

def chartFromInjection (S : P.Space ≃ₜ Sph) {U : Set P.Space} (hU : IsOpen U)
    {f : P.Space → ℂ} (hc : ContinuousOn f U) (hi : InjOn f U) :
    OpenPartialHomeomorph P.Space ℂ := by
  let : Nonempty P.Space := ⟨S.symm pole⟩
  exact OpenPartialHomeomorph.ofContinuousOpenRestrict (hi.toPartialEquiv f U) hc
    (P.isOpenMap_restrict_complex S hU hc hi) hU

theorem chartFromInjection_source (S : P.Space ≃ₜ Sph) {U : Set P.Space} (hU : IsOpen U)
    {f : P.Space → ℂ} (hc : ContinuousOn f U) (hi : InjOn f U) :
    (P.chartFromInjection S hU hc hi).source = U := rfl

theorem chartFromInjection_apply (S : P.Space ≃ₜ Sph) {U : Set P.Space} (hU : IsOpen U)
    {f : P.Space → ℂ} (hc : ContinuousOn f U) (hi : InjOn f U) (x : P.Space) :
    P.chartFromInjection S hU hc hi x = f x := rfl

theorem chartFromInjection_target (S : P.Space ≃ₜ Sph) {U : Set P.Space} (hU : IsOpen U)
    {f : P.Space → ℂ} (hc : ContinuousOn f U) (hi : InjOn f U) :
    (P.chartFromInjection S hU hc hi).target = f '' U := rfl

/-- Holomorphicity in the established local complex structure, with continuity
on the specified set. The set need not be open in this definition. -/
def IsHolomorphicOn (f : P.Space → ℂ) (U : Set P.Space) : Prop :=
  ContinuousOn f U ∧ ∀ (c : OpenPartialHomeomorph P.Space ℂ), P.IsHolomorphicChart c →
    ∀ z ∈ c.target, c.symm z ∈ U → DifferentiableAt ℂ (fun w => f (c.symm w)) z

theorem IsHolomorphicOn.mono {f : P.Space → ℂ} {U V : Set P.Space}
    (hf : P.IsHolomorphicOn f U) (hVU : V ⊆ U) : P.IsHolomorphicOn f V :=
  ⟨hf.1.mono hVU, fun c hc z hz hx => hf.2 c hc z hz (hVU hx)⟩

theorem IsHolomorphicChart.isHolomorphicOn (S : P.Space ≃ₜ Sph)
    {c : OpenPartialHomeomorph P.Space ℂ} (hc : P.IsHolomorphicChart c) :
    P.IsHolomorphicOn c c.source := by
  refine ⟨c.continuousOn, ?_⟩
  intro d hd z hz hx
  exact (P.holomorphicChart_compatible S d c hd hc).differentiableAt
    ((P.isOpen_chartOverlap d c).mem_nhds ⟨hz, hx⟩)

theorem chartFromInjection_holomorphic (S : P.Space ≃ₜ Sph)
    {U : Set P.Space} (hU : IsOpen U) {f : P.Space → ℂ}
    (hf : P.IsHolomorphicOn f U) (hi : InjOn f U) :
    P.IsHolomorphicChart (P.chartFromInjection S hU hf.1 hi) := by
  intro e he z hz hx
  exact hf.2 e (he.holomorphic P S) z hz hx

end CriticalFK.F01.SidePairing
