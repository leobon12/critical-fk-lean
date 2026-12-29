import CriticalFK.P70PairLabels

noncomputable section
open scoped Classical
namespace CriticalFK.P70
open ST1 S03

/-- Normalized occurrence sides; this carrier is available before planarity. -/
abbrev RawSide (n : ℕ+) := Flag n ⊕ Dart n

def rawSeam {n : ℕ+} (A : Finset (Edge n)) (t : Flag n) : Flag n :=
  if t.1.1 ∈ A then (edgeFlip n t.1, !t.2) else (t.1, !t.2)

def rawTriangle {n : ℕ+} (A : Finset (Edge n)) (t : Flag n) : Dart n :=
  if t.1.1 ∈ A then if t.2 then edgeFlip n t.1 else t.1 else t.1

def rawNext {n : ℕ+} (A : Finset (Edge n)) : RawSide n → RawSide n
  | .inl t => if t.2 = decide (t.1.1 ∉ A) then .inl (rawSeam A t) else .inr (rawTriangle A t)
  | .inr d => .inl (d, decide (d.1 ∉ A))

def rawFlip {n : ℕ+} (σ : Rotation n) : RawSide n → RawSide n
  | .inl t => .inl (across σ 1 t)
  | .inr d => .inr (edgeFlip n d)

def rawRotate {n : ℕ+} (σ : Rotation n) (A : Finset (Edge n)) (a : RawSide n) : RawSide n :=
  rawFlip σ (rawNext A (rawNext A a))

theorem rawNext_cube {n : ℕ+} (A : Finset (Edge n)) (a : RawSide n) :
    rawNext A (rawNext A (rawNext A a)) = a := by
  cases a with
  | inl t =>
    rcases t with ⟨d, b⟩
    cases b <;> by_cases he : d.1 ∈ A <;>
      simp [rawNext, rawTriangle, rawSeam, he, edgeFlip_apply]
  | inr d =>
    by_cases he : d.1 ∈ A <;>
      simp [rawNext, rawTriangle, rawSeam, he, edgeFlip_apply]

theorem rawFlip_involutive {n : ℕ+} (σ : Rotation n) : Function.Involutive (rawFlip σ) := by
  intro a
  cases a with
  | inl t => exact congrArg Sum.inl (across_involutive σ 1 t)
  | inr d => simp [rawFlip, edgeFlip_apply]

theorem rawRotate_blue {n : ℕ+} (σ : Rotation n) (A : Finset (Edge n)) (d : Dart n) :
    rawRotate σ A (.inl (d, false)) =
      if d.1 ∈ A then .inr (edgeFlip n d) else .inl (σ.symm d, false) := by
  by_cases hd : d.1 ∈ A <;>
    simp [rawRotate, rawFlip, rawNext, rawTriangle, rawSeam, hd, edgeFlip_apply, across_one]

theorem rawRotate_red {n : ℕ+} (σ : Rotation n) (A : Finset (Edge n)) (d : Dart n) :
    rawRotate σ A (.inl (d, true)) =
      if d.1 ∈ A then .inl (σ (edgeFlip n d), true) else .inr (edgeFlip n d) := by
  by_cases hd : d.1 ∈ A <;>
    simp [rawRotate, rawFlip, rawNext, rawTriangle, rawSeam, hd, edgeFlip_apply, across_one]

theorem rawRotate_base {n : ℕ+} (σ : Rotation n) (A : Finset (Edge n)) (d : Dart n) :
    rawRotate σ A (.inr d) =
      if d.1 ∈ A then .inl (σ.symm (edgeFlip n d), false) else .inl (σ d, true) := by
  by_cases hd : d.1 ∈ A <;>
    simp [rawRotate, rawFlip, rawNext, rawTriangle, rawSeam, hd, edgeFlip_apply, across_one]

def rawVertex {n : ℕ+} (σ : Rotation n) (A : Finset (Edge n)) : RawSide n → Vertex σ ⊕ Face σ
  | .inl t => if t.2 then .inr ((vertexGraph (faceRotation σ)).connectedComponentMk (edgeFlip n t.1))
      else .inl ((vertexGraph σ).connectedComponentMk t.1)
  | .inr d => if d.1 ∈ A then .inl ((vertexGraph σ).connectedComponentMk (edgeFlip n d))
      else .inr ((vertexGraph (faceRotation σ)).connectedComponentMk d)

theorem rawVertex_rotate {n : ℕ+} (σ : Rotation n) (A : Finset (Edge n)) (a : RawSide n) :
    rawVertex σ A (rawRotate σ A a) = rawVertex σ A a := by
  have hred : ∀ d, (vertexGraph (faceRotation σ)).connectedComponentMk (edgeFlip n (σ d)) =
      (vertexGraph (faceRotation σ)).connectedComponentMk d := fun d => vertex_step_symm _ d
  cases a with
  | inl t =>
    rcases t with ⟨d, b⟩
    cases b
    · rw [rawRotate_blue]
      by_cases hd : d.1 ∈ A <;>
        simp only [hd, ↓reduceIte, rawVertex, edgeFlip_apply, Bool.not_not, Prod.eta,
          Bool.false_eq_true, vertex_step_symm]
    · rw [rawRotate_red]
      by_cases hd : d.1 ∈ A
      · simp only [hd, ↓reduceIte, rawVertex]
        exact congrArg Sum.inr (hred (edgeFlip n d))
      · simp only [hd, ↓reduceIte, rawVertex, edgeFlip_apply]
  | inr d =>
    rw [rawRotate_base]
    by_cases hd : d.1 ∈ A
    · simp only [hd, ↓reduceIte, rawVertex, Bool.false_eq_true, vertex_step_symm]
    · simp only [hd, ↓reduceIte, rawVertex]
      exact congrArg Sum.inr (hred d)

def rawVertexGraph {n : ℕ+} (σ : Rotation n) (A : Finset (Edge n)) : SimpleGraph (RawSide n) :=
  relationGraph (fun a b => rawRotate σ A a = b)

theorem rawVertex_step {n : ℕ+} (σ : Rotation n) (A : Finset (Edge n)) (a : RawSide n) :
    (rawVertexGraph σ A).Reachable a (rawRotate σ A a) := by
  by_cases ha : a = rawRotate σ A a
  · rw [← ha]
  · exact SimpleGraph.Adj.reachable ⟨ha, Or.inl rfl⟩

theorem rawVertex_blue_step {n : ℕ+} (σ : Rotation n) (A : Finset (Edge n)) (d : Dart n) :
    (rawVertexGraph σ A).Reachable (.inl (d, false)) (.inl (σ.symm d, false)) := by
  by_cases hd : d.1 ∈ A
  · have h := (rawVertex_step σ A (.inl (d, false))).trans
      (rawVertex_step σ A (rawRotate σ A (.inl (d, false))))
    simpa only [rawRotate_blue, hd, ↓reduceIte, rawRotate_base, edgeFlip_apply,
      Bool.not_not, Prod.eta] using h
  · simpa only [rawRotate_blue, hd, ↓reduceIte] using rawVertex_step σ A (.inl (d, false))

theorem rawVertex_red_step {n : ℕ+} (σ : Rotation n) (A : Finset (Edge n)) (d : Dart n) :
    (rawVertexGraph σ A).Reachable (.inl (d, true)) (.inl (σ (edgeFlip n d), true)) := by
  by_cases hd : d.1 ∈ A
  · simpa only [rawRotate_red, hd, ↓reduceIte] using rawVertex_step σ A (.inl (d, true))
  · have h := (rawVertex_step σ A (.inl (d, true))).trans
      (rawVertex_step σ A (rawRotate σ A (.inl (d, true))))
    simpa only [rawRotate_red, hd, ↓reduceIte, rawRotate_base, edgeFlip_apply] using h

end CriticalFK.P70
