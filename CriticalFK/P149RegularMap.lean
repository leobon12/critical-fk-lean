import CriticalFK.P149RegularSource
import CriticalFK.P37Defs
import Mathlib.Topology.Homeomorph.Lemmas

/-! Local charts pass through the auxiliary quotient because its regular
source points have globally singleton quotient classes. The physical-fiber
condition remains separate from this source-side fact. -/

noncomputable section
open Set Topology
namespace CriticalFK.P149
open S07

theorem quotient_openEmbedding_of_singleton_fibers
    {X Q : Type*} [TopologicalSpace X] [TopologicalSpace Q]
    {q : X → Q} (hq : IsQuotientMap q) {U : Set X} (hU : IsOpen U)
    (hs : ∀ x ∈ U, q ⁻¹' {q x} = {x}) :
    IsOpenEmbedding (q ∘ (Subtype.val : U → X)) := by
  have hi : Function.Injective (q ∘ (Subtype.val : U → X)) := by
    intro x y he
    apply Subtype.ext
    have hx : x.val ∈ q ⁻¹' {q y.val} := he
    rwa [hs y.val y.property] at hx
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap
    (hq.continuous.comp continuous_subtype_val) hi
  intro V hV
  have he : q ⁻¹' ((q ∘ (Subtype.val : U → X)) '' V) = Subtype.val '' V := by
    ext x
    constructor
    · rintro ⟨y, hy, he⟩
      have hx : x ∈ q ⁻¹' {q y.val} := he.symm
      rw [hs y.val y.property] at hx
      exact ⟨y, hy, hx.symm⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, rfl⟩
  apply hq.isOpen_preimage.mp
  rw [he]
  exact hU.isOpenEmbedding_subtypeVal.isOpenMap _ hV

theorem regular_source_openEmbedding {v : CornerPath} {A : AuxiliaryModel v}
    (h : PrimeSideModel v A) :
    IsOpenEmbedding (auxiliaryProjection v A ∘
      (Subtype.val : regularCarrier v A → AuxiliarySphere)) :=
  quotient_openEmbedding_of_singleton_fibers isQuotientMap_quotient_mk'
    (regularCarrier_isOpen v A) (fun _ hx => regular_source_fiber h hx)

/-- A chart on an open, uncollapsed source piece supplies a local chart on
the quotient. The global fiber is established using a surjective closed
carrier; no local injectivity argument is substituted for that condition. -/
theorem singletonRegularAt_of_carrier
    {X Q Y : Type*} [TopologicalSpace X] [TopologicalSpace Q] [TopologicalSpace Y]
    {q : X → Q} (hq : IsQuotientMap q) {C U : Set X} {V : Set Y}
    (hcover : q '' C = univ) (hUC : U ⊆ C) (hU : IsOpen U) (hV : IsOpen V)
    (hs : ∀ x ∈ U, q ⁻¹' {q x} = {x})
    (e : U ≃ₜ V) {f : Q → Y} {g : X → Y}
    (hfg : ∀ x ∈ C, f (q x) = g x)
    (he : ∀ x : U, (e x).val = g x.val)
    (hglobal : ∀ x ∈ U, ∀ y ∈ C, g y = g x → y = x)
    {x : X} (hx : x ∈ U) : P37.SingletonRegularAt f (q x) := by
  have hqU := quotient_openEmbedding_of_singleton_fibers hq hU hs
  let E := hqU.isEmbedding.toHomeomorph
  constructor
  · ext y
    constructor
    · intro hy
      obtain ⟨z, hz, rfl⟩ : y ∈ q '' C := hcover.symm ▸ mem_univ y
      have hzEq : g z = g x :=
        (hfg z hz).symm.trans (hy.trans (hfg x (hUC hx)))
      exact congrArg q (hglobal x hx z hz hzEq)
    · rintro rfl
      rfl
  · refine ⟨range (q ∘ (Subtype.val : U → X)), V,
      hqU.isOpen_range, hV, ⟨⟨x, hx⟩, rfl⟩, E.symm.trans e, ?_⟩
    intro u
    have hqE : q (E.symm u).val = u.val := congrArg Subtype.val (E.apply_symm_apply u)
    change (e (E.symm u)).val = f u.val
    rw [he, ← hqE, hfg _ (hUC (E.symm u).property)]

end CriticalFK.P149
