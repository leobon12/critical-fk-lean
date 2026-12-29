import CriticalFK.P38SimpleLoop
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Topology.Maps.Proper.Basic

/-! A Borel reader of an unparametrized Jordan loop from its compact trace.
The construction uses the Borel space of injective continuous parametrizations
and a measurable factorization; it does not assume that an arbitrary choice
of parametrization is measurable. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped Classical

namespace CriticalFK.P38
open ST3

local instance : MeasurableSpace ParametrizedLoop := borel ParametrizedLoop
local instance : BorelSpace ParametrizedLoop := ⟨rfl⟩
local instance : CompleteSpace Loop := P12.loop_complete
local instance : SecondCountableTopology Loop := P12.loop_secondCountable
local instance : Nonempty Loop :=
  ⟨loopOf (ContinuousMap.const LoopCircle (OnePoint.infty : Sphere))⟩
local instance : MeasurableSpace (NonemptyCompacts Sphere) := borel _
local instance : BorelSpace (NonemptyCompacts Sphere) := ⟨rfl⟩

theorem measurableSet_injective_parametrization :
    MeasurableSet {η : ParametrizedLoop | Function.Injective η} := by
  let E (n : ℕ) : Set (ParametrizedLoop × (LoopCircle × LoopCircle)) :=
    {p | ((n : ℝ) + 1)⁻¹ ≤ dist p.2.1 p.2.2 ∧ p.1 p.2.1 = p.1 p.2.2}
  have hE (n : ℕ) : IsClosed (E n) :=
    (isClosed_le continuous_const (continuous_snd.fst.dist continuous_snd.snd)).inter
      (isClosed_eq (continuous_eval.comp (continuous_fst.prodMk continuous_snd.fst))
        (continuous_eval.comp (continuous_fst.prodMk continuous_snd.snd)))
  have he : {η : ParametrizedLoop | ¬ Function.Injective η} =
      ⋃ n : ℕ, Prod.fst '' E n := by
    ext η
    constructor
    · intro hη
      obtain ⟨x, y, hxy, hne⟩ := Function.not_injective_iff.1 hη
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (dist_pos.2 hne)
      exact mem_iUnion.2 ⟨n, (η, x, y),
        ⟨by simpa only [one_div] using hn.le, hxy⟩, rfl⟩
    · intro hη hi
      obtain ⟨n, p, hp, rfl⟩ := mem_iUnion.1 hη
      have hpos : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
      exact (hpos.trans_le hp.1).ne' (by rw [hi hp.2, dist_self])
  have hm : MeasurableSet {η : ParametrizedLoop | ¬ Function.Injective η} := by
    rw [he]
    exact MeasurableSet.iUnion fun n =>
      (isClosedMap_fst_of_compactSpace _ (hE n)).measurableSet
  simpa only [compl_ofPred, not_not] using hm.compl

def parametrizedTrace (η : ParametrizedLoop) : NonemptyCompacts Sphere :=
  ⟨⟨range η, isCompact_range η.continuous⟩, range_nonempty η⟩

theorem parametrizedTrace_continuous : Continuous parametrizedTrace := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro η ζ
  simp only [one_mul, NNReal.coe_one, NonemptyCompacts.dist_eq]
  apply Metric.hausdorffDist_le_of_mem_dist dist_nonneg
  · rintro _ ⟨x, rfl⟩
    exact ⟨ζ x, mem_range_self x, ContinuousMap.dist_apply_le_dist x⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨η x, mem_range_self x, by
      simpa only [dist_comm] using ContinuousMap.dist_apply_le_dist (f := ζ) (g := η) x⟩

/-- A measurable map constant on the fibres of a Borel observation on a
standard Borel source has a Borel reader on the entire observation space. -/
theorem exists_measurable_reader {X Y Z : Type*}
    [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [MeasurableSpace.CountablySeparated Y]
    [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    {f : X → Y} {g : X → Z} (hf : Measurable f) (hg : Measurable g)
    (h : g.FactorsThrough f) :
    ∃ G : Y → Z, Measurable G ∧ ∀ x, G (f x) = g x := by
  haveI : MeasurableSpace.CountablySeparated (range f) :=
    MeasurableSpace.Subtype.countablySeparated
  obtain ⟨G, hG⟩ := (Function.factorsThrough_iff g).1 h
  have hm : Measurable (domRestrict (range f) G) :=
    hf.measurable_comp_iff_restrict.1 (by rw [← hG]; exact hg)
  obtain ⟨H, hH, he⟩ := hm.exists_eq_measurable_comp
  refine ⟨H, hH, fun x => ?_⟩
  have hx := congrFun he (⟨f x, mem_range_self x⟩ : range f)
  exact hx.symm.trans (congrFun hG x).symm

theorem exists_measurable_jordan_reader :
    ∃ F : NonemptyCompacts Sphere → Loop, Measurable F ∧
      ∀ η : ParametrizedLoop, Function.Injective η →
        F (parametrizedTrace η) = loopOf η := by
  let E := {η : ParametrizedLoop | Function.Injective η}
  letI : StandardBorelSpace E :=
    measurableSet_injective_parametrization.standardBorel
  let f : E → NonemptyCompacts Sphere := fun η => parametrizedTrace η.val
  let g : E → Loop := fun η => loopOf η.val
  have hf : Measurable f := parametrizedTrace_continuous.measurable.comp measurable_subtype_coe
  have hg : Measurable g := loopOf_continuous.measurable.comp measurable_subtype_coe
  obtain ⟨F, hF, he⟩ := exists_measurable_reader hf hg (fun η ζ h =>
    loopOf_eq_of_injective_range η.val ζ.val η.property ζ.property
      (congrArg (fun K : NonemptyCompacts Sphere => (K : Set Sphere)) h))
  exact ⟨F, hF, fun η hη => he ⟨η, hη⟩⟩

#print axioms exists_measurable_jordan_reader

end CriticalFK.P38
