import CriticalFK.P142Main
import CriticalFK.P144Chains
import CriticalFK.P144Clock
import CriticalFK.P37ClosedDescent

/-! The finite disjoint-union topology on occurrences. The instances are scoped
to P144, so they do not change the section's measurable-space conventions. -/

noncomputable section
open Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P144
open S07

scoped instance sideTopology : TopologicalSpace Side := ⊥
scoped instance sideDiscrete : DiscreteTopology Side := ⟨rfl⟩
scoped instance sideFintype : Fintype Side :=
  ⟨{.left, .right}, fun a => by cases a <;> simp⟩

variable {v : CornerPath}

theorem occurrence_carrier_closed :
    IsClosed {u : Side × ℝ | 0 ≤ u.2 ∧ u.2 ≤ contourEnd v u.1} :=
  (isClosed_le continuous_const continuous_snd).inter
    (isClosed_le continuous_snd
      ((continuous_of_discreteTopology (f := contourEnd v)).comp continuous_fst))

scoped instance occurrenceCompact (v : CornerPath) : CompactSpace (Occurrence v) := by
  apply isCompact_iff_compactSpace.mp
  apply (isCompact_univ.prod (isCompact_Icc (a := (0 : ℝ))
    (b := max (contourEnd v .left) (contourEnd v .right)))).of_isClosed_subset
    occurrence_carrier_closed
  intro u hu
  refine ⟨mem_univ _, hu.1, hu.2.trans ?_⟩
  cases u.1
  · exact le_max_left _ _
  · exact le_max_right _ _

def sideOccurrence (v : CornerPath) (a : Side)
    (u : Icc (0 : ℝ) (contourEnd v a)) : Occurrence v := ⟨(a, u.val), u.property⟩

theorem continuous_sideOccurrence (a : Side) : Continuous (sideOccurrence v a) :=
  (continuous_const.prodMk continuous_subtype_val).subtype_mk _

theorem direct_closed (hv : CornerRegular v) :
    IsClosed {p : Occurrence v × Occurrence v | DirectLink v p.1 p.2} := by
  let R (a : Side) (u w : Icc (0 : ℝ) (contourEnd v a)) :=
    contourHeight v a u = contourHeight v a w ∧
      ∀ r ∈ uIcc u.val w.val, contourHeight v a u ≤ contourHeight v a r
  have hR (a : Side) : IsClosed
      {p : Icc (0 : ℝ) (contourEnd v a) × Icc (0 : ℝ) (contourEnd v a) | R a p.1 p.2} :=
    (P142.DirectRelation_closed_of v hv a).2.1
  have he : {p : Occurrence v × Occurrence v | DirectLink v p.1 p.2} =
      ⋃ a, (fun p : Icc (0 : ℝ) (contourEnd v a) × Icc (0 : ℝ) (contourEnd v a) =>
        (sideOccurrence v a p.1, sideOccurrence v a p.2)) '' {p | R a p.1 p.2} := by
    ext p
    constructor
    · intro h
      refine mem_iUnion.mpr ⟨p.1.val.1, ?_⟩
      let w : Icc (0 : ℝ) (contourEnd v p.1.val.1) :=
        ⟨p.2.val.2, by simpa only [h.1, mem_Icc] using p.2.property⟩
      refine ⟨(⟨p.1.val.2, p.1.property⟩, w), ?_, ?_⟩
      · have h2 := h.2
        simp only [occurrenceHeight, ← h.1] at h2
        exact h2
      apply Prod.ext
      · rfl
      · apply Subtype.ext
        exact Prod.ext h.1 rfl
    · intro h
      obtain ⟨a, p', hp', rfl⟩ := mem_iUnion.mp h
      exact ⟨rfl, hp'⟩
  rw [he]
  exact isClosed_iUnion_of_finite fun a => ((hR a).isCompact.image
    ((continuous_sideOccurrence a).prodMap (continuous_sideOccurrence a))).isClosed

theorem occurrenceHeight_continuous (hv : CornerRegular v) :
    Continuous (occurrenceHeight (v := v)) := by
  have h : ContinuousOn (fun p : Side × ℝ => contourHeight v p.1 p.2)
      {p | 0 ≤ p.2 ∧ p.2 ≤ contourEnd v p.1} :=
    continuousOn_prod_of_discrete_left.mpr fun a => P142.height_continuousOn hv
  exact continuousOn_iff_continuous_domRestrict.mp h

theorem target_closed : IsClosed {u : Occurrence v | IsTargetCopy v u} :=
  (isClosed_eq continuous_subtype_val.snd continuous_const).union
    (isClosed_eq continuous_subtype_val.snd
      ((continuous_of_discreteTopology (f := contourEnd v)).comp continuous_subtype_val.fst))

theorem real_labels_closed :
    IsClosed {u : Occurrence v | u.val.2 ∈ TipLabels v u.val.1} := by
  have he : {u : Occurrence v | u.val.2 ∈ TipLabels v u.val.1} =
      ⋃ a : Side, {u | u.val.1 = a} ∩ {u | u.val.2 ∈ TipLabels v a} := by
    ext u
    simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun h => ⟨u.val.1, rfl, h⟩, fun ⟨a, ha, h⟩ => by simpa only [ha] using h⟩
  rw [he]
  exact isClosed_iUnion_of_finite fun a =>
    (isClosed_eq continuous_subtype_val.fst continuous_const).inter
      (tipLabels_closed.preimage continuous_subtype_val.snd)

end CriticalFK.P144
