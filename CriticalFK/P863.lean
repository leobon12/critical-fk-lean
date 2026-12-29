import CriticalFK.P863Cantor
import CriticalFK.P863Regular
import CriticalFK.P614Plan
import CriticalFK.P863Cell

/-! P863: `P614.Gap4`, measurability of the resampling event in every finite completion.
Regular Jordan traces are the Jordan traces outside an analytic set. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace IGBlueprint
open scoped Classical

namespace CriticalFK.P863
open S10 ST3 P38

local instance : MeasurableSpace ParametrizedLoop := borel _
local instance : BorelSpace ParametrizedLoop := ⟨rfl⟩
local instance : MeasurableSpace (Compacts Sphere) := borel _
local instance : BorelSpace (Compacts Sphere) := ⟨rfl⟩

def GoodTrace (K : Compacts Sphere) : Prop :=
  JordanTrace K ∧ P614.Regular (pt ⁻¹' (K : Set Sphere))

theorem null_goodTrace : FiniteUniversallyMeasurable {K : Compacts Sphere | GoodTrace K} := by
  intro μ hμ
  have : PolishSpace ParametrizedLoop := LQGMetric.polishSpace_continuousMap _ _
  have hf : Measurable (fun η : ParametrizedLoop => (parametrizedTrace η).toCompacts) :=
    (NonemptyCompacts.continuous_toCompacts.comp parametrizedTrace_continuous).measurable
  have hA := analytic_uncountable measurableSet_bad isClosed_bad
    measurableSet_injective_parametrization hf
  have he : {K : Compacts Sphere | GoodTrace K} = {K : Compacts Sphere | JordanTrace K} \
      (fun η : ParametrizedLoop => (parametrizedTrace η).toCompacts) ''
        ({η | Function.Injective η} ∩ {η | ¬ {t | (η, t) ∈ Bad}.Countable}) := by
    ext K
    constructor
    · rintro ⟨hK, hr⟩
      refine ⟨hK, ?_⟩
      rintro ⟨η, ⟨hη, hu⟩, rfl⟩
      exact hu ((regular_iff hη).1 hr)
    · rintro ⟨⟨η, hη, he⟩, hn⟩
      refine ⟨⟨η, hη, he⟩, ?_⟩
      rw [← he, regular_iff hη]
      by_contra hu
      exact hn ⟨η, ⟨hη, hu⟩, SetLike.coe_injective he⟩
  rw [he]
  exact (null_jordanTrace μ hμ).diff (Lib.N36_3.nullMeasurableSet_of_analytic μ hA)

theorem fresh_iff {U : Window} (hU : Bornology.IsBounded (points U)) (c : ℝ) (h : Fld U) :
    P614.FreshRegular U c h ↔ ∀ i, CellIndex U (rootLayer U c h) i →
      GoodTrace (windowBoundary (cell U (rootLayer U c h) i)) :=
  forall₂_congr fun _ hi =>
    ⟨fun hp => ⟨jordanTrace_windowBoundary hp.1, hp.2⟩,
      fun hp => ⟨jordanDisk_cell hU hi hp.1, hp.2⟩⟩

/-- **Measurability for resampling.** -/
theorem Gap4_of : P614.Gap4 := by
  intro V hV μ hμ
  have hF : TwoValuedFamilySpec twoValuedFamily := P201.U6_1a_new.1
  have hle : MeasurableSet {p : Window × ℝ × Fld V | p.1 ≤ V} :=
    measurable_fst (Lib.N25_1.measurableSet_le_window V)
  have hm := measurable_fst.prodMk (P202.measurable_firstLayer hF V)
  have hc (i : ℕ) := null_goodTrace.preimage
    (measurable_windowBoundary (measurable_guardedCell hF V i)
      (fun p => hV.subset (guardedCell_le V p i))) μ hμ
  have hi (i : ℕ) :=
    (hm (P202.measurableSet_cellIndex i)).compl.nullMeasurableSet.union (hc i)
  convert hle.nullMeasurableSet.inter (NullMeasurableSet.iInter hi) using 1
  ext p
  by_cases hp : p.1 ≤ V
  · simp only [mem_inter_iff, mem_ofPred_eq, hp, true_and, mem_iInter, mem_union,
      mem_compl_iff, mem_preimage, guardedCell, ite_true,
      P202.firstLayer_of_le hp, fresh_iff (hV.subset hp), rootLayer,
      or_iff_not_imp_left, not_not]
  · simp only [mem_inter_iff, mem_ofPred_eq, hp, false_and]

#print axioms Gap4_of

end CriticalFK.P863
