import CriticalFK.P1025Defs

/-! A common conull fibre-injectivity statement gives a total Borel
reconstruction, including harmless values on invalid enumerations. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory IGBlueprint
open scoped Classical

namespace CriticalFK.P1025
open S10

theorem reconstruct_of_injective {Q : Measure WallSample} [IsProbabilityMeasure Q]
    {G : Set WallSample} (hG : ∀ᵐ x ∂Q, x ∈ G)
    (hi : ∀ x ∈ G, ∀ y ∈ G, x.2 = y.2 → x.1 = y.1) :
    ∃ R : WallSystem → AuxiliaryField, Measurable R ∧
      ∀ᵐ x ∂Q, R x.2 = x.1 := by
  let := P206.auxiliary_standardBorel
  let := P206.wall_standardBorel
  obtain ⟨E, hEa, hEm, hEG⟩ := hG.exists_measurable_mem
  have hEae : ∀ᵐ x ∂Q, x ∈ E := hEa
  obtain ⟨x₀, hx₀⟩ := hEae.exists
  let : Nonempty E := ⟨⟨x₀, hx₀⟩⟩
  let : StandardBorelSpace E := hEm.standardBorel
  let f : E → WallSystem := fun x => x.val.2
  have hm : Measurable f := measurable_snd.comp measurable_subtype_coe
  have hf : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    exact Prod.ext (hi x.val (hEG x.val x.property) y.val (hEG y.val y.property) hxy) hxy
  let e := hm.measurableEmbedding hf
  refine ⟨(fun x : E => x.val.1) ∘ e.invFun,
    (measurable_fst.comp measurable_subtype_coe).comp e.measurable_invFun, ?_⟩
  filter_upwards [hEae] with x hx
  exact congrArg (fun y : E => y.val.1) (e.leftInverse_invFun ⟨x, hx⟩)

end CriticalFK.P1025
