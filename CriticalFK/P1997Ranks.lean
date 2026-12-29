import CriticalFK.P1997Node

/-! P1997: partners of children have the same ranks; ranks determine children. Deterministic. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1997
open I01 P701 P598 P1996

theorem rank_unique {v : SurfaceInput} {D : Set S12.Address} {d d' : S12.Address} {n : ℕ} (h : HasRank v D d n) (h' : HasRank v D d' n) :
    ∃ p p', nodeAt v d = some p ∧ nodeAt v d' = some p' ∧ perimOf p = perimOf p' := by
  obtain ⟨h1, p, h2, h3⟩ := h
  obtain ⟨h1', p', h2', h3'⟩ := h'
  refine ⟨p, p', h2, h2', ?_⟩
  have key {d d' : S12.Address} {p p'} (h1' : d' ∈ D) (h2' : nodeAt v d' = some p') (h3 : {π : ℝ | ∃ d' ∈ D, ∃ q, nodeAt v d' = some q ∧ perimOf q = π ∧ perimOf p < π}.encard = n)
      (h3' : {π : ℝ | ∃ d' ∈ D, ∃ q, nodeAt v d' = some q ∧ perimOf q = π ∧ perimOf p' < π}.encard = n) : ¬ perimOf p < perimOf p' := by
    intro hlt
    have hf : {π : ℝ | ∃ d' ∈ D, ∃ q, nodeAt v d' = some q ∧ perimOf q = π ∧ perimOf p' < π}.Finite := finite_of_encard_eq_coe h3'
    refine absurd (hf.encard_lt_encard (t := {π : ℝ | ∃ d' ∈ D, ∃ q, nodeAt v d' = some q ∧ perimOf q = π ∧ perimOf p < π}) ⟨?_, fun hs => ?_⟩) (by rw [h3, h3']; exact lt_irrefl _)
    · rintro π ⟨e, g1, q, g2, g3, g4⟩
      exact ⟨e, g1, q, g2, g3, hlt.trans g4⟩
    · obtain ⟨_, _, _, _, _, g⟩ := hs ⟨d', h1', p', h2', rfl, hlt⟩
      exact lt_irrefl _ g
  exact le_antisymm (not_lt.1 (key (d := d') h1 h2 h3' h3)) (not_lt.1 (key (d := d) h1' h2' h3 h3'))

/-- Every member of D has a partner in D' of the same names, and conversely. -/
def Paired (v : SurfaceInput) (D : Set S12.Address) (v' : SurfaceInput) (D' : Set S12.Address) (R : S12.Address → S12.Address → Prop) : Prop :=
  (∀ d ∈ D, ∃ d' ∈ D', SameChild .marks v d v' d' ∧ R d d') ∧ ∀ d' ∈ D', ∃ d ∈ D, SameChild .marks v d v' d' ∧ R d d'

theorem twin_id {v v' : SurfaceInput} {d d' : S12.Address} (h : SameChild .marks v d v' d') : Twin id 1 v d v' d' := by
  obtain ⟨p, p', h1, h2, h3⟩ := SameChild.perim h
  obtain ⟨_, _, _, _, _, _, h4⟩ := h
  exact ⟨fun e => (h4 e).symm, p, p', h1, h2, by rw [h3, one_mul]⟩

variable {v v' : SurfaceInput} {D D' : Set S12.Address} {R : S12.Address → S12.Address → Prop}

/-- The partner of the child of rank n is the one of rank n. -/
theorem Paired.rank (h : Paired v D v' D' R) (hu : ∀ d ∈ D', ∀ d' ∈ D', ∀ p p', nodeAt v' d = some p → nodeAt v' d' = some p' → perimOf p = perimOf p' → d = d')
    {d d' : S12.Address} {n : ℕ} (h1 : HasRank v D d n) (h2 : HasRank v' D' d' n) : SameChild .marks v d v' d' ∧ R d d' := by
  have ht : Twins id 1 v D v' D' := ⟨fun d hd => let ⟨d', g1, g2, _⟩ := h.1 d hd; ⟨d', g1, twin_id g2⟩, fun d hd => let ⟨d', g1, g2, _⟩ := h.2 d hd; ⟨d', g1, twin_id g2⟩⟩
  obtain ⟨d0, g1, g2, g3⟩ := h.1 d h1.1
  have h3 := (ht.rank one_pos h1.1 g1 (twin_id g2) n).2 h1
  obtain ⟨p, p', e1, e2, e3⟩ := rank_unique h3 h2
  obtain rfl := hu _ g1 _ h2.1 _ _ e1 e2 e3
  exact ⟨g2, g3⟩

theorem Paired.none (h : Paired v D v' D' R) {n : ℕ} (h1 : ∀ d, ¬ HasRank v D d n) (d' : S12.Address) : ¬ HasRank v' D' d' n := by
  intro h2
  have ht : Twins id 1 v D v' D' := ⟨fun d hd => let ⟨d', g1, g2, _⟩ := h.1 d hd; ⟨d', g1, twin_id g2⟩, fun d hd => let ⟨d', g1, g2, _⟩ := h.2 d hd; ⟨d', g1, twin_id g2⟩⟩
  obtain ⟨d, g1, g2, -⟩ := h.2 d' h2.1
  exact h1 d ((ht.rank one_pos g1 h2.1 (twin_id g2) n).1 h2)

theorem Paired.iUnion {K : Set ℕ} {E E' : ℕ → Set S12.Address} (h : ∀ k ∈ K, Paired v (E k) v' (E' k) R) : Paired v (⋃ k ∈ K, E k) v' (⋃ k ∈ K, E' k) R := by
  constructor
  · intro d hd
    obtain ⟨k, hk, hd⟩ := mem_iUnion₂.1 hd
    obtain ⟨d', h1, h2⟩ := (h k hk).1 d hd
    exact ⟨d', mem_iUnion₂.2 ⟨k, hk, h1⟩, h2⟩
  · intro d hd
    obtain ⟨k, hk, hd⟩ := mem_iUnion₂.1 hd
    obtain ⟨d', h1, h2⟩ := (h k hk).2 d hd
    exact ⟨d', mem_iUnion₂.2 ⟨k, hk, h1⟩, h2⟩

/-- **Names of the entries of sweeps.** -/
theorem swept_same (h : Paired v D v' D' R) (hu : ∀ d ∈ D', ∀ d' ∈ D', ∀ p p', nodeAt v' d = some p → nodeAt v' d' = some p' → perimOf p = perimOf p' → d = d')
    {n : ℕ} {m m' : EntryMode} {T T' : S12.PrimaryInput} (h1 : Swept v D n m T) (h2 : Swept v' D' n m' T') :
    normalMode m = normalMode m' ∧ ∀ e, named (normalTree m T e) = named (normalTree m' T' e) := by
  rcases h1 with ⟨d, p, a1, a2, rfl, a4⟩ | ⟨a1, rfl, a3⟩ <;> rcases h2 with ⟨d', p', b1, b2, rfl, b4⟩ | ⟨b1, rfl, b3⟩
  · obtain ⟨⟨q, q', c1, c2, c3, c4, -⟩, -⟩ := h.rank hu a1 b1
    rw [a2] at c1; cases c1
    rw [b2] at c2; cases c2
    refine ⟨c3, fun e => ?_⟩
    have z1 : Zero T e ↔ Zero (treeBelow d v.1) e := Zero.congr (fun e => by rw [← source_named, a4, source_named]) e
    have z2 : Zero T' e ↔ Zero (treeBelow d' v'.1) e := Zero.congr (fun e => by rw [← source_named, b4, source_named]) e
    have h := congrArg named (congrFun c4 e)
    rw [normal_named, normal_named] at h ⊢
    rw [z1, z2, a4, b4]
    exact h
  · obtain ⟨d', g1, g2, g3⟩ := h.1 d a1.1
    have ht : Twins id 1 v D v' D' := ⟨fun d hd => let ⟨d', g1, g2, _⟩ := h.1 d hd; ⟨d', g1, twin_id g2⟩, fun d hd => let ⟨d', g1, g2, _⟩ := h.2 d hd; ⟨d', g1, twin_id g2⟩⟩
    exact absurd ((ht.rank one_pos a1.1 g1 (twin_id g2) n).2 a1) (b1 d')
  · exact absurd b1 (h.none a1 d')
  · exact ⟨rfl, fun e => by unfold normalTree; rw [a3, b3]⟩

end CriticalFK.P1997
