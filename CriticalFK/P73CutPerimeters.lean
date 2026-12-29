import CriticalFK.P73RingBases
import CriticalFK.P73BoundaryEntry

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open ST1 S03 Equiv

variable {n : ℕ+} {p : ℕ} {T : Decorated n}

def ringBaseDarts (T : Decorated n) (L : TriangleLoop T) (c : Dart n → Bool) (b : Bool) :
    Finset (Dart n) :=
  Finset.univ.filter (fun a => faceOf T.1 a ∈ loopFaceSet T L ∧ a.1 ∉ T.2 ∧ c a = b)

theorem ringBaseDarts_card (h : IsDisk p T) (L : TriangleLoop T) (c : Dart n → Bool) (b : Bool) :
    (ringBaseDarts T L c b).card = loopBaseCount h c L b := by
  rw [loopBaseCount_card h c L b, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

theorem rootCutLabel_eq_inr (h : IsDisk p T) (L : TriangleLoop T) (c : Dart n → Bool)
    (a : Dart n) (b : Bool) : rootCutLabel T L c a = .inr b ↔
      (faceOf T.1 a ∈ loopFaceSet T L ∧ c a = b) ∨
      (faceOf T.1 a = faceOf T.1 (root n) ∧ b = true) := by
  by_cases ha : faceOf T.1 a ∈ loopFaceSet T L
  · have hn := loopFace_ne_boundary h L _ ha
    simp [rootCutLabel_ring T L c a ha, ha, hn]
  · by_cases hr : faceOf T.1 a = faceOf T.1 (root n)
    · simp [rootCutLabel_boundary h L c a hr, hr, boundary_not_loopFaceSet h L, eq_comm]
    · simp [rootCutLabel, loopCutLabel, collapseBoundaryLabel, ha, hr]

theorem uncrossed_retained_root_cut (T : Decorated n) (L : TriangleLoop T) (a : Dart n)
    (hx : a.1 ∉ T.2) : a.1 ∈ (rootLoopRemoved T L)ᶜ ↔
      a ≠ root n ∧ a ≠ edgeFlip n (root n) := by
  have hn : a.1 ∉ loopEdgeSet T L := fun ha => hx ((mem_loopEdgeSet T L a).mp ha).choose
  simp only [rootLoopRemoved, Finset.mem_compl, Finset.mem_insert, not_or, hn, not_false_eq_true, and_true]
  constructor
  · intro ha
    exact ⟨fun he => ha (congrArg Prod.fst he), fun he => ha (by simpa only [P70.edgeFlip_apply] using congrArg Prod.fst he)⟩
  · rintro ⟨ha, hb⟩ he
    exact (dart_root_edge a he).elim ha hb

theorem root_cut_retained_label (h : IsDisk p T) (L : TriangleLoop T) (c : Dart n → Bool)
    (a : Dart n) (b : Bool) :
    a.1 ∈ (rootLoopRemoved T L)ᶜ ∧ rootCutLabel T L c a = .inr b ↔
      ((faceOf T.1 a ∈ loopFaceSet T L ∧ a.1 ∉ T.2 ∧ c a = b) ∨
        (faceOf T.1 a = faceOf T.1 (root n) ∧ b = true)) ∧
      a ≠ root n ∧ a ≠ edgeFlip n (root n) := by
  constructor
  · rintro ⟨ha, hl⟩
    have hx := rootCutLabel_uncrossed h L c a ha b hl
    refine ⟨?_, (uncrossed_retained_root_cut T L a hx).mp ha⟩
    rcases (rootCutLabel_eq_inr h L c a b).mp hl with hm | hm
    · exact Or.inl ⟨hm.1, hx, hm.2⟩
    · exact Or.inr hm
  · rintro ⟨ha, hr⟩
    have hx : a.1 ∉ T.2 := by
      rcases ha with ha | ha
      · exact ha.2.1
      · exact fun hx => crossed_not_boundary h hx ha.1
    refine ⟨(uncrossed_retained_root_cut T L a hx).mpr hr,
      (rootCutLabel_eq_inr h L c a b).mpr ?_⟩
    exact ha.elim (fun ha => Or.inl ⟨ha.1, ha.2.2⟩) Or.inr

theorem root_cut_blue_boundary (h : IsDisk p T) {c : Dart n → Bool}
    (hc : IsColoring T c) (hb : c (root n) = true) (L : TriangleLoop T)
    (hL : faceOf T.1 (edgeFlip n (root n)) ∈ loopFaceSet T L) (a : Dart n)
    (ha : rootCutLabel T L c a = .inr true) :
    boundaryRetained T.1.val (rootLoopRemoved T L)ᶜ a =
      (faceDarts T.1 (faceOf T.1 (root n))).erase (root n) ∪
        (ringBaseDarts T L c true).erase (edgeFlip n (root n)) := by
  ext d
  have hn : faceOf T.1 (edgeFlip n (root n)) ≠ faceOf T.1 (root n) :=
    loopFace_ne_boundary h L _ hL
  simp only [boundaryRetained, Finset.mem_filter, Finset.mem_univ, true_and]
  change (d.1 ∈ (rootLoopRemoved T L)ᶜ ∧ (rootLoopCutPerm T L).SameCycle a d) ↔ _
  rw [rootLoopCutPerm_sameCycle h hc hb L hL, ha, eq_comm, root_cut_retained_label h]
  simp only [Finset.mem_union, Finset.mem_erase, faceDarts, ringBaseDarts,
    Finset.mem_filter, Finset.mem_univ, true_and, and_true]
  constructor
  · rintro ⟨hm | hm, hr, hf⟩
    · exact Or.inr ⟨hf, hm⟩
    · exact Or.inl ⟨hr, hm⟩
  · rintro (⟨hr, hm⟩ | ⟨hf, hm⟩)
    · exact ⟨Or.inr hm, hr, fun he => hn (he ▸ hm)⟩
    · exact ⟨Or.inl hm, fun he => boundary_not_loopFaceSet h L (he ▸ hm.1), hf⟩

theorem root_cut_red_boundary (h : IsDisk p T) {c : Dart n → Bool}
    (hc : IsColoring T c) (hb : c (root n) = true) (L : TriangleLoop T)
    (hL : faceOf T.1 (edgeFlip n (root n)) ∈ loopFaceSet T L) (a : Dart n)
    (ha : rootCutLabel T L c a = .inr false) :
    boundaryRetained T.1.val (rootLoopRemoved T L)ᶜ a = ringBaseDarts T L c false := by
  ext d
  simp only [boundaryRetained, Finset.mem_filter, Finset.mem_univ, true_and]
  change (d.1 ∈ (rootLoopRemoved T L)ᶜ ∧ (rootLoopCutPerm T L).SameCycle a d) ↔ _
  rw [rootLoopCutPerm_sameCycle h hc hb L hL, ha, eq_comm, root_cut_retained_label h]
  simp only [Bool.false_eq_true, and_false, or_false, ringBaseDarts,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · exact fun hm => hm.1
  · intro hm
    refine ⟨hm, fun he => ?_, fun he => ?_⟩
    · exact boundary_not_loopFaceSet h L (he ▸ hm.1)
    · have hec := root_base_blue h hc hb
      rw [← he, hm.2.2] at hec
      cases hec

theorem root_cut_boundary_card (h : IsDisk p T) {c : Dart n → Bool}
    (hc : IsColoring T c) (hb : c (root n) = true) (L : TriangleLoop T)
    (hL : faceOf T.1 (edgeFlip n (root n)) ∈ loopFaceSet T L) (a : Dart n) (b : Bool)
    (ha : rootCutLabel T L c a = .inr b) :
    (boundaryRetained T.1.val (rootLoopRemoved T L)ᶜ a).card =
      if b then p + loopBaseCount h c L true - 2 else loopBaseCount h c L false := by
  cases b
  · rw [root_cut_red_boundary h hc hb L hL a ha, ringBaseDarts_card h]
    rfl
  · rw [root_cut_blue_boundary h hc hb L hL a ha, if_pos (show true = true from rfl)]
    have hd : Disjoint ((faceDarts T.1 (faceOf T.1 (root n))).erase (root n))
        ((ringBaseDarts T L c true).erase (edgeFlip n (root n))) := by
      apply Finset.disjoint_left.mpr
      intro d hd he
      have hdf : faceOf T.1 d = faceOf T.1 (root n) := by
        simpa only [faceDarts, Finset.mem_filter, Finset.mem_univ, true_and] using
          Finset.mem_of_mem_erase hd
      have hef := (Finset.mem_filter.mp (Finset.mem_of_mem_erase he)).2.1
      exact boundary_not_loopFaceSet h L (hdf ▸ hef)
    have hr : root n ∈ faceDarts T.1 (faceOf T.1 (root n)) := by simp [faceDarts]
    have hf : edgeFlip n (root n) ∈ ringBaseDarts T L c true := by
      simp only [ringBaseDarts, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hL, root_flip_not_crossed h, root_base_blue h hc hb⟩
    rw [Finset.card_union_of_disjoint hd, Finset.card_erase_of_mem hr,
      Finset.card_erase_of_mem hf, ringBaseDarts_card h]
    have hp := h.2.1
    change (faceDarts T.1 (faceOf T.1 (root n))).card = p at hp
    rw [hp]
    have hk := loopBaseCount_blue_pos h hc hb L hL
    have hp0 := h.1
    omega

#print axioms root_cut_boundary_card
end CriticalFK.P73
