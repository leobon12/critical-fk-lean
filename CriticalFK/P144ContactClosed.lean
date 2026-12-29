import CriticalFK.P144OccurrenceTopology

/-! Closedness survives the finite contact gluing. The terminal tips are
handled by the target convention, rather than by a closure of `Contact`. -/

noncomputable section
open Set Filter Topology
open scoped NNReal ENNReal Classical CriticalFK.P144
namespace CriticalFK.P144
open S07

variable {v : CornerPath}

theorem fold_iff_clock (hv : CornerRegular v) (u w : Occurrence v) :
    Fold v u w ↔ (IsTargetCopy v u ∧ IsTargetCopy v w) ∨
      (u.val.2 ∈ TipLabels v u.val.1 ∧ w.val.2 ∈ TipLabels v w.val.1 ∧
        contourTime v u.val.1 u.val.2 = contourTime v w.val.1 w.val.2) := by
  constructor
  · rintro (⟨t, hu, hw⟩ | h)
    · have h1 := tipLabel_of_tip hu
      have h2 := tipLabel_of_tip hw
      exact .inr ⟨h1.1, h2.1, h1.2.trans h2.2.symm⟩
    · exact .inl h
  · rintro (h | ⟨hu, hw, ht⟩)
    · exact .inr h
    · have hlu := (tipLabels_iff.mp hu).1
      have hlw := (tipLabels_iff.mp hw).1
      rcases (clock_le_life hv u.2.2).eq_or_lt with he | he
      · have hu' := (clock_eq_life_iff hv ⟨hlu, u.2.2⟩).mp he
        have hw' := (clock_eq_life_iff hv ⟨hlw, w.2.2⟩).mp (ht.symm.trans he)
        exact .inr ⟨Or.inr hu', Or.inr hw'⟩
      · have hT := (P142.lt_life hv).mpr he
        exact .inl ⟨contourTime v u.val.1 u.val.2,
          ⟨hT, (tipLabels_iff.mp hu).2⟩,
          ⟨hT, by simpa only [ht] using (tipLabels_iff.mp hw).2⟩⟩

theorem fold_closed (hv : CornerRegular v) :
    IsClosed {p : Occurrence v × Occurrence v | Fold v p.1 p.2} := by
  let Q := {u : Occurrence v | u.val.2 ∈ TipLabels v u.val.1}
  have hQ : IsClosed Q := real_labels_closed
  letI : CompactSpace Q := isCompact_iff_compactSpace.mp hQ.isCompact
  let c (u : Q) : ℝ≥0 := contourTime v u.val.val.1 u.val.val.2
  have hc : Continuous c := by
    have ht : Continuous (fun p : Side × Ici (1 : ℝ) => contourTime v p.1 p.2) :=
      continuous_prod_of_discrete_left.mpr fun a => clock_lipschitz.continuous
    have hg : Continuous (fun u : Q =>
        (u.val.val.1, (⟨u.val.val.2, (tipLabels_iff.mp u.2).1⟩ : Ici (1 : ℝ)))) :=
      (continuous_subtype_val.comp continuous_subtype_val).fst.prodMk
        ((continuous_subtype_val.comp continuous_subtype_val).snd.subtype_mk _)
    exact ht.comp hg
  have hE : IsClosed {p : Q × Q | c p.1 = c p.2} :=
    isClosed_eq (hc.comp continuous_fst) (hc.comp continuous_snd)
  have he : {p : Occurrence v × Occurrence v | Fold v p.1 p.2} =
      ({u | IsTargetCopy v u} ×ˢ {u | IsTargetCopy v u}) ∪
        (fun p : Q × Q => (p.1.val, p.2.val)) '' {p | c p.1 = c p.2} := by
    ext p
    rw [mem_ofPred_eq, fold_iff_clock hv]
    constructor
    · rintro (h | ⟨h1, h2, h3⟩)
      · exact .inl h
      · exact .inr ⟨(⟨p.1, h1⟩, ⟨p.2, h2⟩), h3, rfl⟩
    · rintro (h | ⟨q, hq, rfl⟩)
      · exact .inl h
      · exact .inr ⟨q.1.2, q.2.2, hq⟩
  rw [he]
  exact (target_closed.prod target_closed).union
    (hE.isCompact.image (continuous_subtype_val.prodMap continuous_subtype_val)).isClosed

theorem contactGenerator_closed (hv : CornerRegular v) :
    IsClosed {p : Occurrence v × Occurrence v | ContactGenerator v p.1 p.2} :=
  (direct_closed hv).union (fold_closed hv)

theorem contact_closed (hv : CornerRegular v)
    (hp : Polarity v) :
    IsClosed {p : Occurrence v × Occurrence v | Contact v p.1 p.2} :=
  P37.closed_bounded_equivalence_closure (ContactGenerator v) (contactGenerator_closed hv)
    3 (fun _ _ h => contact_chain_bound hv hp h)

end CriticalFK.P144
