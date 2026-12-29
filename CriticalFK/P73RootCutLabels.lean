import CriticalFK.P73RootCutFaces

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open ST1 S03 Equiv

variable {n : ℕ+} {p : ℕ} {T : Decorated n}

theorem rootCutLabel_eq_inl (T : Decorated n) (L : TriangleLoop T) (c : Dart n → Bool)
    (a : Dart n) (f : {f : Face T.1.val // f ∉ insert (faceOf T.1 (root n)) (loopFaceSet T L)}) :
    rootCutLabel T L c a = .inl f ↔ faceOf T.1 a = f.val := by
  have hf : f.val ≠ faceOf T.1 (root n) ∧ f.val ∉ loopFaceSet T L := by
    simpa only [Finset.mem_insert, not_or] using f.property
  by_cases ha : faceOf T.1 a ∈ loopFaceSet T L
  · rw [rootCutLabel_ring T L c a ha]
    constructor
    · intro he; cases he
    · intro he; exact (hf.2 (he ▸ ha)).elim
  · by_cases hr : faceOf T.1 a = faceOf T.1 (root n)
    · have ha' : faceOf T.1 (root n) ∉ loopFaceSet T L := hr ▸ ha
      simp [rootCutLabel, loopCutLabel, collapseBoundaryLabel, ha', hr,
        ne_comm.mp hf.1]
    · simp only [rootCutLabel, Function.comp_apply, loopCutLabel, ha, ↓reduceDIte,
        collapseBoundaryLabel, hr, Sum.inl.injEq, Subtype.ext_iff]

theorem dart_root_edge (a : Dart n) (h : a.1 = (root n).1) :
    a = root n ∨ a = edgeFlip n (root n) := by
  rcases a with ⟨i, b⟩
  cases b
  · exact Or.inl (Prod.ext h rfl)
  · exact Or.inr (Prod.ext h rfl)

theorem root_cut_other_face_retained (T : Decorated n) (L : TriangleLoop T)
    (hL : faceOf T.1 (edgeFlip n (root n)) ∈ loopFaceSet T L) (a : Dart n)
    (hf : faceOf T.1 a ∉ insert (faceOf T.1 (root n)) (loopFaceSet T L)) :
    a.1 ∈ (rootLoopRemoved T L)ᶜ := by
  have hf' : faceOf T.1 a ≠ faceOf T.1 (root n) ∧ faceOf T.1 a ∉ loopFaceSet T L := by
    simpa only [Finset.mem_insert, not_or] using hf
  apply Finset.mem_compl.mpr
  intro ha
  rcases Finset.mem_insert.mp ha with ha | ha
  · rcases dart_root_edge a ha with rfl | rfl
    · exact hf'.1 rfl
    · exact hf'.2 hL
  · exact hf'.2 ((mem_loopFaceSet T L _).mpr ⟨a, rfl, (mem_loopEdgeSet T L a).mp ha⟩)

theorem rootCutLabel_uncrossed (h : IsDisk p T) (L : TriangleLoop T) (c : Dart n → Bool)
    (a : Dart n) (ha : a.1 ∈ (rootLoopRemoved T L)ᶜ) (b : Bool)
    (hb : rootCutLabel T L c a = .inr b) : a.1 ∉ T.2 := by
  intro hm
  have hn := crossed_not_boundary h hm
  by_cases hf : faceOf T.1 a ∈ loopFaceSet T L
  · exact (Finset.mem_compl.mp ha) (Finset.mem_insert_of_mem
      (crossed_in_ring_face T L a hf hm))
  · simp [rootCutLabel, loopCutLabel, collapseBoundaryLabel, hf, hn] at hb

theorem rootCutLabel_color (h : IsDisk p T) (L : TriangleLoop T) (c : Dart n → Bool)
    (hc : ∀ a ∈ faceDarts T.1 (faceOf T.1 (root n)), c a = true) (a : Dart n) (b : Bool)
    (hb : rootCutLabel T L c a = .inr b) : c a = b := by
  by_cases hf : faceOf T.1 a ∈ loopFaceSet T L
  · rw [rootCutLabel_ring T L c a hf] at hb
    exact Sum.inr.inj hb
  · by_cases he : faceOf T.1 a = faceOf T.1 (root n)
    · rw [rootCutLabel_boundary h L c a he] at hb
      exact (hc a (by simp [faceDarts, he])).trans (Sum.inr.inj hb)
    · simp [rootCutLabel, loopCutLabel, collapseBoundaryLabel, hf, he] at hb

theorem coloring_not {c : Dart n → Bool} (hc : IsColoring T c) :
    IsColoring T (fun a => !(c a)) := by
  constructor
  · intro a; simp only [hc.1]
  · intro a
    dsimp only
    rw [hc.2 a]
    cases c a <;> cases c (edgeFlip n a) <;> decide

#print axioms rootCutLabel_uncrossed
#print axioms rootCutLabel_color
end CriticalFK.P73
