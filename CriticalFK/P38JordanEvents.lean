import CriticalFK.P38NullTransfer
import CriticalFK.P38WindowBoundary
import IGBlueprint.Lib.N36_3NullAnalytic

/-! The Jordan-boundary event is analytic in the compact trace space.
This supplies completed measurability for random-domain recursion without
asserting that an existential geometric event is Borel. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory TopologicalSpace IGBlueprint
open scoped Classical

namespace CriticalFK.P38
open S10 ST3

local instance : MeasurableSpace ParametrizedLoop := borel _
local instance : BorelSpace ParametrizedLoop := ⟨rfl⟩
local instance : MeasurableSpace (Compacts Sphere) := borel _
local instance : BorelSpace (Compacts Sphere) := ⟨rfl⟩

def JordanTrace (K : Compacts Sphere) : Prop :=
  ∃ η : ParametrizedLoop, Function.Injective η ∧ range η = (K : Set Sphere)

theorem analyticSet_jordanTrace : AnalyticSet {K : Compacts Sphere | JordanTrace K} := by
  have hm : Measurable (fun η : ParametrizedLoop => (parametrizedTrace η).toCompacts) :=
    (NonemptyCompacts.continuous_toCompacts.comp parametrizedTrace_continuous).measurable
  convert measurableSet_injective_parametrization.analyticSet_image hm using 1
  ext K
  constructor
  · rintro ⟨η, hη, he⟩
    refine ⟨η, hη, ?_⟩
    exact SetLike.coe_injective he
  · rintro ⟨η, hη, rfl⟩
    exact ⟨η, hη, rfl⟩

theorem null_jordanTrace :
    FiniteUniversallyMeasurable {K : Compacts Sphere | JordanTrace K} := by
  intro μ hμ
  exact Lib.N36_3.nullMeasurableSet_of_analytic μ analyticSet_jordanTrace

theorem JordanTrace.reader_spec {K : Compacts Sphere} (hK : JordanTrace K) :
    (compactJordanReader K).IsSimple ∧ (compactJordanReader K).trace = (K : Set Sphere) := by
  obtain ⟨η, hη, he⟩ := hK
  have hk : K = (parametrizedTrace η).toCompacts := SetLike.coe_injective he.symm
  have hr : compactJordanReader K = loopOf η := by
    rw [hk]
    exact exists_measurable_compact_jordan_reader.choose_spec.2 η hη
  rw [hr]
  exact ⟨⟨η, rfl, hη⟩, (trace_loopOf η).trans he⟩

theorem jordanTrace_windowBoundary {W : Window} (hW : JordanDisk (onSphere W)) :
    JordanTrace (windowBoundary W) := by
  obtain ⟨η, he, hη⟩ := (jordanBoundary_spec _ hW).1
  refine ⟨η, hη, ?_⟩
  rw [← trace_loopOf η, he]
  exact (jordanBoundary_spec _ hW).2

def guardedCell (V : Window) (p : Window × ℝ × Fld V) (i : ℕ) : Window :=
  if p.1 ≤ V then cell p.1 (P202.firstLayer V p) i else ⊥

theorem measurable_guardedCell (hF : TwoValuedFamilySpec twoValuedFamily)
    (V : Window) (i : ℕ) : Measurable (fun p => guardedCell V p i) :=
  ((P202.measurable_cell i).comp
    (measurable_fst.prodMk (P202.measurable_firstLayer hF V))).ite
    (measurable_fst (Lib.N25_1.measurableSet_le_window V)) measurable_const

theorem guardedCell_le (V : Window) (p : Window × ℝ × Fld V) (i : ℕ) :
    guardedCell V p i ≤ V := by
  unfold guardedCell
  split_ifs with hp
  · exact (P202.cell_le' _ _ _).trans hp
  · exact bot_le

def JordanChildren (U : Window) (c : ℝ) (h : Fld U) : Prop :=
  ∀ i, CellIndex U (rootLayer U c h) i →
    JordanTrace (windowBoundary (cell U (rootLayer U c h) i))

theorem null_jordanChildren (hF : TwoValuedFamilySpec twoValuedFamily) :
    NullLocalProperty JordanChildren := by
  intro V hV μ hμ
  have hle : MeasurableSet {p : Window × ℝ × Fld V | p.1 ≤ V} :=
    measurable_fst (Lib.N25_1.measurableSet_le_window V)
  have hm := measurable_fst.prodMk (P202.measurable_firstLayer hF V)
  have hc (i : ℕ) := null_jordanTrace.preimage
    (measurable_windowBoundary (measurable_guardedCell hF V i)
      (fun p => hV.subset (guardedCell_le V p i))) μ hμ
  have hi (i : ℕ) :=
    (hm (P202.measurableSet_cellIndex i)).compl.nullMeasurableSet.union (hc i)
  convert hle.nullMeasurableSet.inter (NullMeasurableSet.iInter hi) using 1
  ext p
  by_cases hp : p.1 ≤ V
  · simp only [mem_inter_iff, mem_ofPred_eq, hp, true_and, mem_iInter, mem_union,
      mem_compl_iff, mem_preimage, guardedCell, ite_true,
      P202.firstLayer_of_le hp, JordanChildren, rootLayer,
      or_iff_not_imp_left, not_not]
  · simp only [mem_inter_iff, mem_ofPred_eq, hp, false_and]

#print axioms null_jordanTrace
#print axioms null_jordanChildren

end CriticalFK.P38
