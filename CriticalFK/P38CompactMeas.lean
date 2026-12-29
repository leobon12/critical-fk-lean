import CriticalFK.P38BoundaryMeas
import CriticalFK.P38JordanBoundary
import IGBlueprint.Lib.N11_4TrimChoiceMeas

/-! Compact-set observations and the measurable Jordan boundary reader. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped Classical

namespace CriticalFK.P38
open ST3 IGBlueprint.Lib.N11_4.ChoiceMeas

local instance : MeasurableSpace ParametrizedLoop := borel _
local instance : BorelSpace ParametrizedLoop := ⟨rfl⟩
local instance : CompleteSpace Loop := P12.loop_complete
local instance : SecondCountableTopology Loop := P12.loop_secondCountable
local instance : Nonempty Loop :=
  ⟨loopOf (ContinuousMap.const LoopCircle (OnePoint.infty : Sphere))⟩
local instance : MeasurableSpace (Compacts Sphere) := borel _
local instance : BorelSpace (Compacts Sphere) := ⟨rfl⟩

theorem measurable_compacts_of_hits {Ω : Type*} [MeasurableSpace Ω]
    {F : Ω → Compacts Sphere} (hF : Hits fun ω => (F ω : Set Sphere)) :
    Measurable F := by
  have ht : (inferInstance : TopologicalSpace (Compacts Sphere)) =
      TopologicalSpace.generateFrom
        ((fun s : Set (Set Sphere) => ((↑) : Compacts Sphere → Set Sphere) ⁻¹' s) ''
          (powerset '' {U | IsOpen U} ∪
            (fun V : Set Sphere => {s | (s ∩ V).Nonempty}) '' {V | IsOpen V})) :=
    induced_generateFrom_eq
  change @Measurable Ω (Compacts Sphere) _ (borel _) F
  rw [borel_eq_generateFrom_of_subbasis ht]
  apply measurable_generateFrom
  rintro _ ⟨s, hs, rfl⟩
  rcases hs with ⟨U, hU, rfl⟩ | ⟨U, hU, rfl⟩
  · change IsOpen U at hU
    have hm := measurableSet_inter_closed hF hF
      (fun ω => (F ω).isCompact.isClosed) (fun ω => (F ω).isCompact.isClosed)
      hU.isClosed_compl
    have he : F ⁻¹' (((↑) : Compacts Sphere → Set Sphere) ⁻¹' powerset U) =
        {ω | ((F ω : Set Sphere) ∩ (F ω : Set Sphere) ∩ Uᶜ).Nonempty}ᶜ := by
      ext ω
      simp only [mem_preimage, mem_powerset_iff, mem_compl_iff, mem_setOf_eq,
        inter_self, inter_compl_nonempty_iff, not_not]
    rw [he]
    exact hm.compl
  · exact hF U hU

theorem exists_measurable_compact_jordan_reader :
    ∃ F : Compacts Sphere → Loop, Measurable F ∧
      ∀ η : ParametrizedLoop, Function.Injective η →
        F (parametrizedTrace η).toCompacts = loopOf η := by
  let E := {η : ParametrizedLoop | Function.Injective η}
  have : StandardBorelSpace E := measurableSet_injective_parametrization.standardBorel
  let f : E → Compacts Sphere := fun η => (parametrizedTrace η.val).toCompacts
  let g : E → Loop := fun η => loopOf η.val
  have hf : Measurable f :=
    (NonemptyCompacts.continuous_toCompacts.comp parametrizedTrace_continuous).measurable.comp
      measurable_subtype_coe
  have hg : Measurable g := loopOf_continuous.measurable.comp measurable_subtype_coe
  obtain ⟨F, hF, he⟩ := exists_measurable_reader hf hg (fun η ζ h =>
    loopOf_eq_of_injective_range η.val ζ.val η.property ζ.property
      (congrArg (fun K : Compacts Sphere => (K : Set Sphere)) h))
  exact ⟨F, hF, fun η hη => he ⟨η, hη⟩⟩

def compactJordanReader : Compacts Sphere → Loop :=
  exists_measurable_compact_jordan_reader.choose

theorem measurable_compactJordanReader : Measurable compactJordanReader :=
  exists_measurable_compact_jordan_reader.choose_spec.1

theorem compactJordanReader_simple {K : Compacts Sphere} {a : Loop}
    (ha : a.IsSimple) (hK : (K : Set Sphere) = a.trace) :
    compactJordanReader K = a := by
  obtain ⟨η, rfl, hη⟩ := ha
  have he : K = (parametrizedTrace η).toCompacts := by
    apply SetLike.coe_injective
    exact hK.trans (trace_loopOf η)
  rw [he]
  exact exists_measurable_compact_jordan_reader.choose_spec.2 η hη

theorem compactJordanReader_boundary {U : Set Sphere} (hU : IGBlueprint.JordanDisk U) :
    compactJordanReader ⟨frontier U, isClosed_frontier.isCompact⟩ =
      (jordanBoundary U hU).val :=
  compactJordanReader_simple (jordanBoundary_spec U hU).1
    (jordanBoundary_spec U hU).2.symm

#print axioms measurable_compacts_of_hits
#print axioms compactJordanReader_boundary

end CriticalFK.P38
