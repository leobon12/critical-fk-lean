import CriticalFK.P73RootCut

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open ST1 S03 Equiv

variable {n : ℕ+} {p : ℕ} {T : Decorated n}

abbrev RootCutFaceLabel (T : Decorated n) (L : TriangleLoop T) :=
  {f : Face T.1.val // f ∉ insert (faceOf T.1 (root n)) (loopFaceSet T L)} ⊕ Bool

def collapseBoundaryLabel (T : Decorated n) (L : TriangleLoop T) :
    LoopCutFaceLabel T L → RootCutFaceLabel T L
  | .inr b => .inr b
  | .inl f => if hf : f.val = faceOf T.1 (root n) then .inr true
    else .inl ⟨f.val, by simp [hf, f.property]⟩

def rootCutLabel (T : Decorated n) (L : TriangleLoop T) (c : Dart n → Bool) :
    Dart n → RootCutFaceLabel T L := collapseBoundaryLabel T L ∘ loopCutLabel T L c

theorem rootCutLabel_ring (T : Decorated n) (L : TriangleLoop T) (c : Dart n → Bool)
    (a : Dart n) (ha : faceOf T.1 a ∈ loopFaceSet T L) :
    rootCutLabel T L c a = .inr (c a) := by
  simp [rootCutLabel, loopCutLabel, ha, collapseBoundaryLabel]

theorem rootCutLabel_boundary (h : IsDisk p T) (L : TriangleLoop T) (c : Dart n → Bool)
    (a : Dart n) (ha : faceOf T.1 a = faceOf T.1 (root n)) :
    rootCutLabel T L c a = .inr true := by
  simp [rootCutLabel, loopCutLabel, ha, boundary_not_loopFaceSet h L, collapseBoundaryLabel]

theorem rootCutLabel_step (h : IsDisk p T) {c : Dart n → Bool}
    (hc : IsColoring T c) (hb : c (root n) = true) (L : TriangleLoop T)
    (hL : faceOf T.1 (edgeFlip n (root n)) ∈ loopFaceSet T L) (a : Dart n) :
    rootCutLabel T L c (rootLoopCutPerm T L a) = rootCutLabel T L c a := by
  have hflip : c (edgeFlip n (root n)) = true := by
    have he : c (edgeFlip n (root n)) = c (root n) := by
      by_contra hn
      exact root_not_crossed h ((hc.2 _).mpr (fun he => hn he.symm))
    exact he.trans hb
  have he : rootCutLabel T L c (root n) = rootCutLabel T L c (edgeFlip n (root n)) := by
    rw [rootCutLabel_boundary h L c _ rfl, rootCutLabel_ring T L c _ hL, hflip]
  rw [rootLoopCutPerm_eq h, Perm.mul_apply]
  change collapseBoundaryLabel T L (loopCutLabel T L c (loopCutPerm T L _)) = _
  rw [loopCutLabel_step hc]
  exact @Equiv.apply_swap_eq_self (Dart n) (RootCutFaceLabel T L) (Classical.decEq _)
    (rootCutLabel T L c) (root n) (edgeFlip n (root n)) he a

theorem collapseBoundaryLabel_surjective (T : Decorated n) (L : TriangleLoop T) :
    Function.Surjective (collapseBoundaryLabel T L) := by
  intro z
  cases z with
  | inr b => exact ⟨.inr b, rfl⟩
  | inl f =>
    have hf : f.val ≠ faceOf T.1 (root n) ∧ f.val ∉ loopFaceSet T L := by
      simpa only [Finset.mem_insert, not_or] using f.property
    exact ⟨.inl ⟨f.val, hf.2⟩, by simp [collapseBoundaryLabel, hf.1]⟩

theorem rootCutLabel_surjective {c : Dart n → Bool} (hc : IsColoring T c)
    (L : TriangleLoop T) : Function.Surjective (rootCutLabel T L c) :=
  (collapseBoundaryLabel_surjective T L).comp (loopCutLabel_surjective hc L)

theorem rootLoopCutPerm_count_label (h : IsDisk p T) (L : TriangleLoop T)
    (hL : faceOf T.1 (edgeFlip n (root n)) ∈ loopFaceSet T L) :
    cycleCount (rootLoopCutPerm T L) = Nat.card (RootCutFaceLabel T L) := by
  have he := rootLoopCutPerm_count h L hL
  have hl := (insert (faceOf T.1 (root n)) (loopFaceSet T L)).card_le_univ
  rw [Finset.card_insert_of_notMem (boundary_not_loopFaceSet h L)] at hl
  simp only [RootCutFaceLabel, Nat.card_eq_fintype_card, Fintype.card_sum,
    Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_bool,
    Finset.card_insert_of_notMem (boundary_not_loopFaceSet h L)]
  omega

theorem rootLoopCutPerm_sameCycle (h : IsDisk p T) {c : Dart n → Bool}
    (hc : IsColoring T c) (hb : c (root n) = true) (L : TriangleLoop T)
    (hL : faceOf T.1 (edgeFlip n (root n)) ∈ loopFaceSet T L) (a b : Dart n) :
    (rootLoopCutPerm T L).SameCycle a b ↔ rootCutLabel T L c a = rootCutLabel T L c b :=
  sameCycle_iff_label_of_card _ _ (rootCutLabel_step h hc hb L hL)
    (rootCutLabel_surjective hc L) (rootLoopCutPerm_count_label h L hL) a b

#print axioms rootLoopCutPerm_sameCycle
end CriticalFK.P73
