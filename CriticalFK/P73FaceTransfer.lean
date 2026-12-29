import CriticalFK.P73SubdiskData

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open ST1 S03 Equiv

variable {n : ℕ+}

def normalizedFaceFilterEquiv (T : Decorated n) (A : Finset (Edge n)) (r : retainedDarts A)
    (hc : ∀ a b, (submapGraph T.1.val A).Reachable a b) (a : Dart (submapSize A r))
    (f : Face T.1.val)
    (he : ∀ b, faceOf (normalizedMap T.1 A r hc) b = faceOf (normalizedMap T.1 A r hc) a ↔
      faceOf T.1 (submapDartEquiv A r b).val = f)
    (hs : ∀ b, faceOf T.1 b = f → ∃ d, (submapDartEquiv A r d).val = b)
    (P : Dart n → Prop) :
    {b : Dart (submapSize A r) // b ∈
      (faceDarts (normalizedMap T.1 A r hc) (faceOf (normalizedMap T.1 A r hc) a)).filter
        (fun b => P (submapDartEquiv A r b).val)} ≃
    {b : Dart n // b ∈ (faceDarts T.1 f).filter P} :=
  Equiv.ofBijective (fun b => ⟨(submapDartEquiv A r b.val).val, by
    have hb : faceOf (normalizedMap T.1 A r hc) b.val =
        faceOf (normalizedMap T.1 A r hc) a ∧ P (submapDartEquiv A r b.val).val := by
      simpa only [faceDarts, Finset.mem_filter, Finset.mem_univ, true_and] using b.property
    simpa only [faceDarts, Finset.mem_filter, Finset.mem_univ, true_and] using
      And.intro ((he b.val).mp hb.1) hb.2⟩) ⟨by
      intro b d h
      apply Subtype.ext
      apply (submapDartEquiv A r).injective
      exact Subtype.ext (congrArg (Subtype.val
        (p := fun b : Dart n => b ∈ (faceDarts T.1 f).filter P)) h), by
      intro b
      have hb : faceOf T.1 b.val = f ∧ P b.val := by
        simpa only [faceDarts, Finset.mem_filter, Finset.mem_univ, true_and] using b.property
      obtain ⟨d, hd⟩ := hs b.val hb.1
      refine ⟨⟨d, ?_⟩, Subtype.ext hd⟩
      simp only [faceDarts, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [he, hd]
      exact hb⟩

theorem normalized_face_counts (T : Decorated n) (A : Finset (Edge n)) (r : retainedDarts A)
    (hc : ∀ a b, (submapGraph T.1.val A).Reachable a b) (a : Dart (submapSize A r))
    (f : Face T.1.val)
    (he : ∀ b, faceOf (normalizedMap T.1 A r hc) b = faceOf (normalizedMap T.1 A r hc) a ↔
      faceOf T.1 (submapDartEquiv A r b).val = f)
    (hs : ∀ b, faceOf T.1 b = f → ∃ d, (submapDartEquiv A r d).val = b) :
    faceDegree (normalizedMap T.1 A r hc) (faceOf (normalizedMap T.1 A r hc) a) = faceDegree T.1 f ∧
    crossedDegree (normalizedDecoration T A r hc) (faceOf (normalizedMap T.1 A r hc) a) =
      crossedDegree T f := by
  constructor
  · have hh := Fintype.card_congr (normalizedFaceFilterEquiv T A r hc a f he hs (fun _ => True))
    simpa only [Fintype.card_coe, Finset.filter_true, faceDegree] using hh
  · have hh := Fintype.card_congr
      (normalizedFaceFilterEquiv T A r hc a f he hs (fun b => b.1 ∈ T.2))
    simp only [Fintype.card_coe] at hh
    change (Finset.filter (fun b => b.1 ∈ (normalizedDecoration T A r hc).2)
      (faceDarts (normalizedMap T.1 A r hc) (faceOf (normalizedMap T.1 A r hc) a))).card =
      (Finset.filter (fun b => b.1 ∈ T.2) (faceDarts T.1 f)).card
    have hf : (Finset.filter (fun b => b.1 ∈ (normalizedDecoration T A r hc).2)
        (faceDarts (normalizedMap T.1 A r hc) (faceOf (normalizedMap T.1 A r hc) a))) =
      (Finset.filter (fun b => (submapDartEquiv A r b).val.1 ∈ T.2)
        (faceDarts (normalizedMap T.1 A r hc) (faceOf (normalizedMap T.1 A r hc) a))) := by
      apply Finset.filter_congr
      intro b _
      exact normalized_crossed T A r hc b
    rw [hf]
    convert hh using 1 <;> congr 1 <;> ext b <;> simp only [Finset.mem_filter]

#print axioms normalized_face_counts
end CriticalFK.P73
