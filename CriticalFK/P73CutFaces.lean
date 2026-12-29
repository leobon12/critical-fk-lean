import CriticalFK.P73LoopSides
import CriticalFK.P73SubmapPermutations

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open ST1 S03 Equiv SimpleGraph

def cycleLabelEquivOfCard {α β : Type} [Finite α] [Finite β] (f : Perm α)
    (v : α → β) (hv : ∀ a, v (f a) = v a) (hs : Function.Surjective v)
    (hc : cycleCount f = Nat.card β) : CycleClass f ≃ β := by
  let q : CycleClass f → β := Quot.lift v (fun a b hab =>
    cycle_invariant f v hv ((permGraph_reachable_iff f a b).mp hab))
  letI := Fintype.ofFinite (CycleClass f)
  letI := Fintype.ofFinite β
  apply Equiv.ofBijective q
  apply (Fintype.bijective_iff_surjective_and_card q).mpr
  refine ⟨?_, ?_⟩
  · intro b
    obtain ⟨a, rfl⟩ := hs b
    exact ⟨cycleClass f a, rfl⟩
  · simpa only [cycleCount, Nat.card_eq_fintype_card] using hc

theorem sameCycle_iff_label_of_card {α β : Type} [Finite α] [Finite β] (f : Perm α)
    (v : α → β) (hv : ∀ a, v (f a) = v a) (hs : Function.Surjective v)
    (hc : cycleCount f = Nat.card β) (a b : α) : f.SameCycle a b ↔ v a = v b := by
  rw [← cycleClass_eq_iff]
  exact (cycleLabelEquivOfCard f v hv hs hc).injective.eq_iff.symm

variable {n : ℕ+} {p : ℕ} {T : Decorated n}

def loopCutPerm (T : Decorated n) (L : TriangleLoop T) : Rotation n :=
  faceRotation T.1.val * partialFlip (loopEdgeSet T L)

theorem loopCutPerm_eq (T : Decorated n) (L : TriangleLoop T) :
    loopCutPerm T L = (boundaryPerm T.1.val (loopEdgeSet T L)ᶜ)⁻¹ := by
  apply Equiv.ext
  intro a
  simp only [loopCutPerm, boundaryPerm, mul_inv_rev, partialFlip_inv, faceRotation,
    Perm.mul_apply]
  by_cases ha : a.1 ∈ loopEdgeSet T L <;>
    simp [partialFlip_apply, ha, edgeFlip_involutive']

theorem loopCutPerm_apply (T : Decorated n) (L : TriangleLoop T) (a : Dart n) :
    loopCutPerm T L a = if a.1 ∈ loopEdgeSet T L then
      faceRotation T.1.val (edgeFlip n a) else faceRotation T.1.val a := by
  simp only [loopCutPerm, Perm.mul_apply, partialFlip_apply]
  split_ifs <;> rfl

theorem ring_face_step (T : Decorated n) (a : Dart n) :
    faceOf T.1 (faceRotation T.1.val a) = faceOf T.1 a :=
  (face_eq_iff_sameCycle T.1 _ _).mpr (Perm.SameCycle.apply_left .rfl)

theorem crossed_in_ring_face (T : Decorated n) (L : TriangleLoop T) (a : Dart n)
    (hf : faceOf T.1 a ∈ loopFaceSet T L) (ha : a.1 ∈ T.2) : a.1 ∈ loopEdgeSet T L := by
  obtain ⟨b, hb, hL⟩ := (mem_loopFaceSet T L _).mp hf
  exact (mem_loopEdgeSet T L a).mpr (inTriangleLoop_of_face T L hL ha hb)

abbrev LoopCutFaceLabel (T : Decorated n) (L : TriangleLoop T) :=
  {f : Face T.1.val // f ∉ loopFaceSet T L} ⊕ Bool

def loopCutLabel (T : Decorated n) (L : TriangleLoop T) (c : Dart n → Bool) (a : Dart n) :
    LoopCutFaceLabel T L :=
  if h : faceOf T.1 a ∈ loopFaceSet T L then .inr (c a) else .inl ⟨faceOf T.1 a, h⟩

theorem loopCutLabel_step {c : Dart n → Bool} (hc : IsColoring T c)
    (L : TriangleLoop T) (a : Dart n) :
    loopCutLabel T L c (loopCutPerm T L a) = loopCutLabel T L c a := by
  by_cases ha : a.1 ∈ loopEdgeSet T L
  · have hL := (mem_loopEdgeSet T L a).mp ha
    have hf := (mem_loopFaceSet T L _).mpr ⟨a, rfl, hL⟩
    have hf' := (mem_loopFaceSet T L _).mpr
      ⟨edgeFlip n a, rfl, (inTriangleLoop_flip T L a).mpr hL⟩
    simp only [loopCutPerm_apply, if_pos ha, loopCutLabel, ring_face_step, hf, hf',
      dif_pos, coloring_face_step hc, edgeFlip_involutive']
  · rw [loopCutPerm_apply, if_neg ha]
    by_cases hf : faceOf T.1 a ∈ loopFaceSet T L
    · have hn : a.1 ∉ T.2 := fun hm => ha (crossed_in_ring_face T L a hf hm)
      have he : c (edgeFlip n a) = c a := by
        by_contra hne
        exact hn ((hc.2 a).mpr (Ne.symm hne))
      simp only [loopCutLabel, ring_face_step, dif_pos hf, coloring_face_step hc, he]
    · simp only [loopCutLabel, ring_face_step, dif_neg hf]

theorem loopCutLabel_surjective {c : Dart n → Bool} (hc : IsColoring T c)
    (L : TriangleLoop T) : Function.Surjective (loopCutLabel T L c) := by
  intro z
  cases z with
  | inl f =>
    obtain ⟨a, ha⟩ := Quot.exists_rep f.val
    have hfa : faceOf T.1 a = f.val := ha
    exact ⟨a, by simp [loopCutLabel, hfa, f.property]⟩
  | inr b =>
    obtain ⟨a, ha⟩ := inTriangleLoop_exists T L
    have hf := (mem_loopFaceSet T L _).mpr ⟨a, rfl, ha⟩
    by_cases he : c a = b
    · exact ⟨a, by simp [loopCutLabel, hf, he]⟩
    · have hf' := (mem_loopFaceSet T L _).mpr
        ⟨edgeFlip n a, rfl, (inTriangleLoop_flip T L a).mpr ha⟩
      have hc' := (hc.2 a).mp ha.choose
      have he' : c (edgeFlip n a) = b := by
        cases h1 : c a <;> cases h2 : c (edgeFlip n a) <;> cases b <;> simp_all
      exact ⟨edgeFlip n a, by simp [loopCutLabel, hf', he']⟩

theorem loopCutPerm_count (h : IsDisk p T) (L : TriangleLoop T) :
    cycleCount (loopCutPerm T L) + (loopFaceSet T L).card =
      Fintype.card (Face T.1.val) + 2 := by
  rw [loopCutPerm_eq, cycleCount_inv]
  have he := ribbonEuler T.1 (loopEdgeSet T L)ᶜ
  rw [loop_separates_disk h L] at he
  have hc := Finset.card_add_card_compl (loopEdgeSet T L)
  rw [Fintype.card_fin] at hc
  have hp := T.1.property.2
  rw [loop_faces_edges h L]
  change _ + _ = vertexCount (faceRotation T.1.val) + 2
  omega

theorem loopCutPerm_count_label (h : IsDisk p T) (L : TriangleLoop T) :
    cycleCount (loopCutPerm T L) = Nat.card (LoopCutFaceLabel T L) := by
  have he := loopCutPerm_count h L
  have hl := (loopFaceSet T L).card_le_univ
  simp only [LoopCutFaceLabel, Nat.card_eq_fintype_card, Fintype.card_sum,
    Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_bool]
  omega

theorem loopCutPerm_sameCycle (h : IsDisk p T) {c : Dart n → Bool}
    (hc : IsColoring T c) (L : TriangleLoop T) (a b : Dart n) :
    (loopCutPerm T L).SameCycle a b ↔ loopCutLabel T L c a = loopCutLabel T L c b :=
  sameCycle_iff_label_of_card _ _ (loopCutLabel_step hc L)
    (loopCutLabel_surjective hc L) (loopCutPerm_count_label h L) a b

theorem loopCutPerm_ring_sameCycle (h : IsDisk p T) {c : Dart n → Bool}
    (hc : IsColoring T c) (L : TriangleLoop T) (a b : Dart n)
    (ha : faceOf T.1 a ∈ loopFaceSet T L) (hb : faceOf T.1 b ∈ loopFaceSet T L) :
    (loopCutPerm T L).SameCycle a b ↔ c a = c b := by
  rw [loopCutPerm_sameCycle h hc]
  simp only [loopCutLabel, dif_pos ha, dif_pos hb, Sum.inr.injEq]

#print axioms loopCutPerm_sameCycle
end CriticalFK.P73
