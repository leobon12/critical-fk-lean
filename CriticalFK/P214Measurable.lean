import CriticalFK.P214Sweep
import CriticalFK.P202Measurable
import MoT.S03S2A

/-! The measurable-graph clause, including all exceptional field values,
from the guarded joint-measurability clause of `TwoValuedFamilySpec`. First version; the proof of U6.2f
uses `P214StartMeas.lean`, where the starting window is a variable too. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P214
open S10

/-- P201's guarded replacement for the family-measurability clause. -/
def CallerFamilyMeasurable : Prop :=
  ∀ V : Window, Measurable (fun x : Window × ℝ × ℝ × ℝ × Fld V =>
    if x.1 ≤ V then
      twoValuedFamily x.1 x.2.1 x.2.2.1 x.2.2.2.1 (restrictField x.1 x.2.2.2.2)
    else emptyLayer)

theorem restrictField_self (U : Window) (h : Fld U) : restrictField U h = h := by
  refine MoT.S03S2.fext fun φ => ?_
  rw [MoT.S03F1.restrict_eval le_rfl]
  congr 1
  ext z
  exact MoT.S03F1.asTest_apply le_rfl φ z

theorem sweepNode_field_eq_restrict (U : Window) (c : ℝ) (h : Fld U) (a : List ℕ) :
    (sweepNode U c h a).field = restrictField (sweepNode U c h a).domain h := by
  induction a using List.reverseRecOn with
  | nil => exact (restrictField_self U h).symm
  | append_singleton a i ih =>
      rw [sweepNode_append_singleton]
      change restrictField _ (sweepNode U c h a).field = restrictField _ h
      rw [ih]
      exact MoT.S03S2.rest_rest (P202.cell_le' _ _ _) (sweepNode_domain_subset_root U c h a) h

theorem measurable_halfLayer_restrict (hs : CallerFamilyMeasurable)
    (U : Window) {V : Fld U → Window} {d : Fld U → ℝ}
    (hV : Measurable V) (hd : Measurable d) (hle : ∀ h, V h ≤ U) :
    Measurable fun h : Fld U => halfLayer (V h) (d h) (restrictField (V h) h) := by
  have hp : Measurable fun h : Fld U =>
      (V h, d h * heightGap, heightGap, heightGap, h) :=
    hV.prodMk ((hd.mul_const heightGap).prodMk (measurable_const.prodMk
      (measurable_const.prodMk measurable_id)))
  have hm := (hs U).comp hp
  simpa only [Function.comp_def, hle, ite_true, halfLayer, twoValued] using hm

attribute [local irreducible] cell CellIndex halfLayer

theorem measurable_nextHalf_data {Ω : Type*} [MeasurableSpace Ω]
    (N : Ω → HalfNode) (c : ℝ) (i : ℕ)
    (hD : Measurable fun ω => (N ω).domain)
    (hP : Measurable fun ω => (N ω).present)
    (hA : Measurable fun ω => (N ω).active)
    (hL : Measurable fun ω => halfLayer (N ω).domain (N ω).mean (N ω).field) :
    (Measurable fun ω => (nextHalf c (N ω) i).domain) ∧
    (Measurable fun ω => (nextHalf c (N ω) i).mean) ∧
    (Measurable fun ω => (nextHalf c (N ω) i).present) ∧
    (Measurable fun ω => (nextHalf c (N ω) i).active) := by
  let L := fun ω => halfLayer (N ω).domain (N ω).mean (N ω).field
  have hpair : Measurable fun ω => ((N ω).domain, L ω) := hD.prodMk hL
  have hm : Measurable fun ω => (L ω).label i / heightGap :=
    ((P202.measurable_label_apply i).comp hL).div_const _
  have hp : MeasurableSet {ω | (N ω).present = true ∧ (N ω).active = true ∧
      CellIndex (N ω).domain (L ω) i} :=
    (measurableSet_eq_fun hP measurable_const).inter
      ((measurableSet_eq_fun hA measurable_const).inter
        ((P202.measurableSet_cellIndex i).preimage hpair))
  have ha : MeasurableSet {ω |
      ((N ω).present = true ∧ (N ω).active = true ∧ CellIndex (N ω).domain (L ω) i) ∧
      (L ω).label i / heightGap ≠ c - 2 ∧ (L ω).label i / heightGap ≠ c + 2} :=
    hp.inter ((measurableSet_eq_fun hm measurable_const).compl.inter
      (measurableSet_eq_fun hm measurable_const).compl)
  refine ⟨(P202.measurable_cell i).comp hpair, hm, ?_, ?_⟩
  · apply measurable_to_bool
    exact hp.congr (Set.ext fun ω => decide_eq_true_iff.symm)
  · apply measurable_to_bool
    exact ha.congr (Set.ext fun ω => decide_eq_true_iff.symm)

theorem measurable_sweepNode_data (hs : CallerFamilyMeasurable)
    (U : Window) (c : ℝ) (a : List ℕ) :
    (Measurable fun h : Fld U => (sweepNode U c h a).domain) ∧
    (Measurable fun h : Fld U => (sweepNode U c h a).mean) ∧
    (Measurable fun h : Fld U => (sweepNode U c h a).present) ∧
    (Measurable fun h : Fld U => (sweepNode U c h a).active) := by
  induction a using List.reverseRecOn with
  | nil => exact ⟨measurable_const, measurable_const, measurable_const, measurable_const⟩
  | append_singleton a i ih =>
      let L : Fld U → Layer := fun h => halfLayer (sweepNode U c h a).domain
        (sweepNode U c h a).mean (sweepNode U c h a).field
      have hL : Measurable L := by
        have he : L = fun h => halfLayer (sweepNode U c h a).domain
            (sweepNode U c h a).mean (restrictField (sweepNode U c h a).domain h) :=
          funext fun h => congrArg (halfLayer (sweepNode U c h a).domain
            (sweepNode U c h a).mean) (sweepNode_field_eq_restrict U c h a)
        rw [he]
        exact measurable_halfLayer_restrict hs U ih.1 ih.2.1
          (fun h => sweepNode_domain_subset_root U c h a)
      simpa only [sweepNode_append_singleton] using
        measurable_nextHalf_data (fun h : Fld U => sweepNode U c h a) c i
          ih.1 ih.2.2.1 ih.2.2.2 hL

theorem measurableSet_activeAreaSet (hs : CallerFamilyMeasurable)
    (U : Window) (c : ℝ) (n : ℕ) :
    MeasurableSet {x : Fld U × ℂ | x.2 ∈ activeAreaSet U c x.1 n} := by
  simp only [mem_activeAreaSet_iff, ofPred_exists]
  apply MeasurableSet.iUnion
  intro a
  obtain ⟨hD, _, hP, hA⟩ := measurable_sweepNode_data hs U c a
  have hmem : MeasurableSet {x : Fld U × ℂ | x.2 ∈ points (sweepNode U c x.1 a).domain} :=
    ((hD.comp measurable_fst).prodMk measurable_snd) MoT.S05M2.meas_mem
  have hp : MeasurableSet {x : Fld U × ℂ | (sweepNode U c x.1 a).present = true} :=
    measurableSet_eq_fun (hP.comp measurable_fst) measurable_const
  have ha : MeasurableSet {x : Fld U × ℂ | (sweepNode U c x.1 a).active = true} :=
    measurableSet_eq_fun (hA.comp measurable_fst) measurable_const
  exact (MeasurableSet.const (a.length = n)).inter (hp.inter (ha.inter hmem))

end CriticalFK.P214

#print axioms CriticalFK.P214.measurableSet_activeAreaSet
