import CriticalFK.P614Plan
import CriticalFK.P38BoundaryMeas
import CriticalFK.P38WindowBoundary
import CriticalFK.P38JordanEvents
import CriticalFK.P38NullTransfer
import IGBlueprint.Lib.N4_7Meas

/-! P1058: "all cells of the first layer have a boundary of dimension at most `d`" is an event (compact sets, finite covers by balls). -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace IGBlueprint
open scoped Classical ENNReal

namespace CriticalFK.P1058
open S10 ST3 P38

local instance : MeasurableSpace (Compacts Sphere) := borel _
local instance : BorelSpace (Compacts Sphere) := ⟨rfl⟩

/-- A compact set of the plane of dimension at most `d`. -/
def Low (d : ℝ) (K : Compacts Sphere) : Prop :=
  (K : Set Sphere) ⊆ {pole}ᶜ ∧ dimH (pt ⁻¹' (K : Set Sphere)) ≤ ENNReal.ofReal d

theorem measurableSet_low (d : ℝ) : MeasurableSet {K : Compacts Sphere | Low d K} := by
  have hs : ∀ O : Set Sphere, IsOpen O → MeasurableSet {K : Compacts Sphere | (K : Set Sphere) ⊆ O} :=
    fun O hO => (Compacts.isOpen_subsets_of_isOpen hO).measurableSet
  have hp : IsOpen ({pole}ᶜ : Set Sphere) := isClosed_singleton.isOpen_compl
  have e : {K : Compacts Sphere | Low d K} = {K : Compacts Sphere | (K : Set Sphere) ⊆ {pole}ᶜ} ∩
      ⋂ q : ℚ, ⋂ (_ : max d 0 < (q : ℝ)), ⋂ n : ℕ, ⋃ t : Finset (ℕ × ℚ), ⋃ (_ : Lib.N4_7Meas.Small q n t),
        {K : Compacts Sphere | (K : Set Sphere) ⊆ pt '' Lib.N4_7Meas.cover t} := by
    ext K
    simp only [mem_inter_iff, mem_ofPred_eq, mem_iInter, mem_iUnion]
    refine and_congr_right fun hK => ?_
    have hr : (K : Set Sphere) ⊆ range pt := fun z hz => by
      induction z using OnePoint.rec with
      | infty => exact absurd rfl (hK hz)
      | coe w => exact ⟨w, rfl⟩
    have hc : IsCompact (pt ⁻¹' (K : Set Sphere)) :=
      OnePoint.isOpenEmbedding_coe.isInducing.isCompact_preimage' K.isCompact hr
    rw [Lib.N4_7Meas.dimH_le_iff hc d]
    refine forall_congr' fun q => forall_congr' fun _ => forall_congr' fun n => exists_congr fun t => ?_
    have h1 : pt ⁻¹' (K : Set Sphere) ⊆ Lib.N4_7Meas.cover t ↔ (K : Set Sphere) ⊆ pt '' Lib.N4_7Meas.cover t := by
      constructor
      · intro h z hz
        obtain ⟨w, rfl⟩ := hr hz
        exact ⟨w, h hz, rfl⟩
      · intro h w hw
        obtain ⟨v, hv, e⟩ := h hw
        exact OnePoint.coe_injective e ▸ hv
    rw [h1]
    exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
  rw [e]
  exact (hs _ hp).inter (MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun n =>
    MeasurableSet.iUnion fun t => MeasurableSet.iUnion fun _ =>
      hs _ (OnePoint.isOpenEmbedding_coe.isOpenMap _ (Lib.N4_7Meas.isOpen_cover t)))

/-- The event for the first layer. -/
def FreshLow (d : ℝ) (U : Window) (c : ℝ) (h : Fld U) : Prop :=
  ∀ n, CellIndex U (rootLayer U c h) n → Low d (windowBoundary (cell U (rootLayer U c h) n))

theorem null_freshLow (d : ℝ) : NullLocalProperty (FreshLow d) := by
  intro V hV μ hμ
  have hF : TwoValuedFamilySpec twoValuedFamily := P201.U6_1a_new.1
  have hle : MeasurableSet {p : Window × ℝ × Fld V | p.1 ≤ V} :=
    measurable_fst (Lib.N25_1.measurableSet_le_window V)
  have hm := measurable_fst.prodMk (P202.measurable_firstLayer hF V)
  have hc (i : ℕ) : MeasurableSet {p : Window × ℝ × Fld V | Low d (windowBoundary (guardedCell V p i))} :=
    (measurable_windowBoundary (measurable_guardedCell hF V i)
      (fun p => hV.subset (guardedCell_le V p i))) (measurableSet_low d)
  have hi (i : ℕ) := (hm (P202.measurableSet_cellIndex i)).compl.union (hc i)
  convert (hle.inter (MeasurableSet.iInter hi)).nullMeasurableSet using 1
  ext p
  by_cases hp : p.1 ≤ V
  · simp only [mem_inter_iff, mem_ofPred_eq, hp, true_and, mem_iInter, mem_union,
      mem_compl_iff, mem_preimage, guardedCell, ite_true,
      P202.firstLayer_of_le hp, FreshLow, rootLayer,
      or_iff_not_imp_left, not_not]
  · simp only [mem_inter_iff, mem_ofPred_eq, hp, false_and]

/-- The boundary of a bounded window misses the pole. -/
theorem boundary_pole {W : Window} (hW : Bornology.IsBounded (points W)) : (windowBoundary W : Set Sphere) ⊆ {pole}ᶜ := by
  have hc : IsClosed (pt '' closure (points W)) := (hW.isCompact_closure.image OnePoint.continuous_coe).isClosed
  intro z hz he
  have h1 : z ∈ pt '' closure (points W) :=
    closure_minimal (image_mono subset_closure) hc (frontier_subset_closure hz)
  obtain ⟨w, -, e⟩ := h1
  exact OnePoint.coe_ne_infty w (e.trans he)

#print axioms null_freshLow
end CriticalFK.P1058
