import CriticalFK.P37Defs
import IGBlueprint.Lib.N11_4TgkLog

noncomputable section
open Set Topology
namespace CriticalFK.P37
namespace Regular

theorem restrict_open_section {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (V : Set Y) (hV : IsOpen V) (s : V → X) (hs : Continuous s)
    (U : Set X) (hU : IsOpen U) (y : V) (hy : s y ∈ U) :
    ∃ W : Set Y, IsOpen W ∧ y.val ∈ W ∧ ∃ hWV : W ⊆ V,
      ∀ w : W, s (Set.inclusion hWV w) ∈ U := by
  let W := Subtype.val '' (s ⁻¹' U)
  have hWV : W ⊆ V := fun _ ⟨v, _, hv⟩ => hv ▸ v.property
  refine ⟨W, hV.isOpenEmbedding_subtypeVal.isOpenMap _ (hU.preimage hs),
    ⟨y, hy, rfl⟩, hWV, ?_⟩
  intro w
  obtain ⟨v, hv, hvw⟩ := w.property
  have : Set.inclusion hWV w = v := Subtype.ext hvw.symm
  rwa [this]

theorem local_section_in (f : Sphere → Sphere) (x : Sphere)
    (hx : SingletonRegularAt f x) (U : Set Sphere) (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ V : Set Sphere, IsOpen V ∧ f x ∈ V ∧
      ∃ s : V → Sphere, Continuous s ∧ (∀ z, s z ∈ U) ∧
        (∀ z, f (s z) = z.val) := by
  obtain ⟨A, B, _, hB, hxA, e, he⟩ := hx.2
  let s : B → Sphere := Subtype.val ∘ e.symm
  have hs : Continuous s := continuous_subtype_val.comp e.symm.continuous
  have hfxB : f x ∈ B := by rw [← he ⟨x, hxA⟩]; exact (e ⟨x, hxA⟩).property
  have hsx : s ⟨f x, hfxB⟩ = x := by
    have h : (⟨f x, hfxB⟩ : B) = e ⟨x, hxA⟩ := Subtype.ext (he ⟨x, hxA⟩).symm
    simp [s, h]
  obtain ⟨V, hV, hxV, hVB, hsU⟩ :=
    restrict_open_section B hB s hs U hU ⟨f x, hfxB⟩ (by rwa [hsx])
  refine ⟨V, hV, hxV, s ∘ Set.inclusion hVB,
    hs.comp (continuous_inclusion hVB), hsU, ?_⟩
  intro z
  simpa [s] using (he (e.symm (Set.inclusion hVB z))).symm

open IGBlueprint IGBlueprint.Lib.N11_4Tgk

/-- An explicit local right inverse of the spherical ratio at its zero. -/
theorem ratio_section (P Q : ℂ) (hPQ : P ≠ Q) :
    ∃ V : Set ℂ, IsOpen V ∧ ∃ hV0 : (0 : ℂ) ∈ V,
      ∃ s : V → Sph, Continuous s ∧ s ⟨0, hV0⟩ = pt P ∧
        ∀ z, rat P Q (s z) = z.val := by
  let V : Set ℂ := {1}ᶜ
  have hV0 : (0 : ℂ) ∈ V := zero_ne_one
  let t : V → ℂ := fun z => (z.val * Q - P) / (z.val - 1)
  have ht : Continuous t :=
    ((continuous_subtype_val.mul continuous_const).sub continuous_const).div
      (continuous_subtype_val.sub continuous_const) (fun z => sub_ne_zero.mpr z.property)
  refine ⟨V, isClosed_singleton.isOpen_compl, hV0, (fun z => pt (t z)),
    OnePoint.continuous_coe.comp ht, ?_, ?_⟩
  · simp [t]
  · intro z
    have htQ : t z ≠ Q := by
      intro hz
      have hz1 : z.val - 1 ≠ 0 := sub_ne_zero.mpr z.property
      have h := (div_eq_iff hz1).mp hz
      apply hPQ
      linear_combination -h
    rw [rat_pt P htQ]
    apply (div_eq_iff (sub_ne_zero.mpr htQ)).mpr
    dsimp [t]
    have hz1 : z.val - 1 ≠ 0 := sub_ne_zero.mpr z.property
    field_simp
    ring

end Regular
end CriticalFK.P37
