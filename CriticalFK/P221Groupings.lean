import CriticalFK.P221Literature
import CriticalFK.S11DefsCallers

/-! The finite external-grouping step on paper p. 101. This is deterministic:
the common local complement and its finitely many buffered passages must be
established before applying it. No bound on the number of copies is used. -/
noncomputable section
open Set IGBlueprint
open scoped Classical
namespace CriticalFK.P221
open S11

theorem component_mem_iff_eq {X : Type*} [TopologicalSpace X]
    {D : Set X} {x y : X} (hy : y ∈ D) :
    y ∈ connectedComponentIn D x ↔
      connectedComponentIn D x = connectedComponentIn D y := by
  refine ⟨connectedComponentIn_eq, ?_⟩
  intro h
  rw [h]
  exact mem_connectedComponentIn hy

/-- Only the partition of the finite local components can change when their
connections outside the observation region change. The domains need not be
Jordan, and the index set of exterior completions can be arbitrary. -/
theorem finite_connectivity_readers {X T : Type*} [TopologicalSpace X]
    (A B : Set X) (D : T → Set X)
    (hAD : ∀ t, A ⊆ D t)
    (hf : (connectedComponentIn A '' (A ∩ B)).Finite) :
    (range (fun t => fun x y : X =>
      decide (x ∈ A ∩ B ∧ y ∈ A ∩ B ∧ y ∈ connectedComponentIn (D t) x))).Finite := by
  let I := ↥(connectedComponentIn A '' (A ∩ B))
  let : Fintype I := hf.fintype
  have hex : ∀ C : I, ∃ x ∈ A ∩ B, connectedComponentIn A x = C.val :=
    fun C => C.property
  let rep : I → X := fun C => Classical.choose (hex C)
  have hrep (C : I) : rep C ∈ A ∩ B ∧ connectedComponentIn A (rep C) = C.val :=
    Classical.choose_spec (hex C)
  let idx (x : X) (hx : x ∈ A ∩ B) : I := ⟨connectedComponentIn A x, x, hx, rfl⟩
  have hcomp (t : T) (x : X) (hx : x ∈ A ∩ B) :
      connectedComponentIn (D t) x = connectedComponentIn (D t) (rep (idx x hx)) := by
    apply connectedComponentIn_eq
    apply connectedComponentIn_mono x (hAD t)
    have he := (hrep (idx x hx)).2
    change connectedComponentIn A (rep (idx x hx)) = connectedComponentIn A x at he
    rw [← he]
    exact mem_connectedComponentIn (hrep (idx x hx)).1.1
  let read (R : I → I → Bool) (x y : X) : Bool :=
    if hx : x ∈ A ∩ B then
      if hy : y ∈ A ∩ B then R (idx x hx) (idx y hy) else false
    else false
  apply (Set.finite_range read).subset
  rintro f ⟨t, rfl⟩
  refine ⟨fun C E => decide (rep E ∈ connectedComponentIn (D t) (rep C)), ?_⟩
  funext x y
  by_cases hx : x ∈ A ∩ B
  · by_cases hy : y ∈ A ∩ B
    · dsimp only [read]
      rw [dite_eq_left hx, dite_eq_left hy]
      apply Bool.decide_congr
      simp only [hx, hy, true_and]
      rw [component_mem_iff_eq (hAD t (hrep (idx y hy)).1.1),
        component_mem_iff_eq (hAD t hy.1), hcomp t x hx, hcomp t y hy]
    · dsimp only [read]
      rw [dite_eq_left hx, dite_eq_right hy]
      exact (Bool.decide_false (fun h => hy h.2.1)).symm
  · dsimp only [read]
    rw [dite_eq_right hx]
    exact (Bool.decide_false (fun h => hx h.1)).symm

/-- A closed-disk parametrization supplies the finite passage family.
This is the open-component route through thin corridors, including all
possible exterior gluings of those passages. -/
theorem finite_buffered_connectivity {T : Type*} (f : ℂ → ℂ)
    (hf : ContinuousOn f (Metric.closedBall 0 1)) (z : ℂ) (r R : ℝ)
    (hr : r < R) (D : T → Set ℂ)
    (hD : ∀ t, (f '' Metric.ball 0 1) ∩ Metric.ball z R ⊆ D t) :
    let A := (f '' Metric.ball 0 1) ∩ Metric.ball z R
    (range (fun t => fun x y : ℂ =>
      decide (x ∈ A ∩ Metric.closedBall z r ∧
        y ∈ A ∩ Metric.closedBall z r ∧ y ∈ connectedComponentIn (D t) x))).Finite :=
  by
    apply (finite_connectivity_readers _ _ D hD
      (FiniteBufferedComponents_of f hf z r R hr)).subset
    rintro g ⟨t, rfl⟩
    refine ⟨t, ?_⟩
    funext x y
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]

/-- The guards in the S11 reader also work at junk points outside the caller:
membership in a component forces both points into the component's domain. -/
theorem componentGrouping_eq (C : UnroutedCaller) (V : Window)
    (k : Fin 2) (i j : ℕ) :
    componentGrouping C V k i j =
      decide (S10.rationalPoint i ∈ points V ∧ S10.rationalPoint j ∈ points V ∧
        S10.rationalPoint j ∈ connectedComponentIn
          (points C.node.domain \ stageTrace C k) (S10.rationalPoint i)) := by
  unfold componentGrouping
  congr 1
  apply propext
  constructor
  · rintro ⟨hi, hj, hc⟩
    exact ⟨hi.1, hj.1, hc⟩
  · rintro ⟨hi, hj, hc⟩
    have hiD := connectedComponentIn_nonempty_iff.mp ⟨_, hc⟩
    have hjD := connectedComponentIn_subset _ _ hc
    exact ⟨⟨hi, hiD.2⟩, ⟨hj, hjD.2⟩, hc⟩

/-- Apply finite passage partitions to the exact S11 grouping reader, for
both half-layers jointly. Agreement of the local complements is an explicit
premise here; it must not be inferred merely from finite wall-depth arrays. -/
theorem finite_caller_groupings {T : Type*} (C : T → UnroutedCaller)
    (V B : Window) (hVB : points V ⊆ points B) (A : Fin 2 → Set ℂ)
    (hA : ∀ t k, (points (C t).node.domain \ stageTrace (C t) k) ∩ points B = A k)
    (hfin : ∀ k, (connectedComponentIn (A k) '' (A k ∩ points V)).Finite) :
    (range (fun t => componentGrouping (C t) V)).Finite := by
  have hk (k : Fin 2) : (range (fun t => componentGrouping (C t) V k)).Finite := by
    let D (t : T) := points (C t).node.domain \ stageTrace (C t) k
    have hAD (t : T) : A k ⊆ D t := by
      rw [← hA t k]
      exact inter_subset_left
    have hf := finite_connectivity_readers (A k) (points V) D hAD (hfin k)
    have hf' := hf.image (fun f : ℂ → ℂ → Bool =>
      fun i j : ℕ => f (S10.rationalPoint i) (S10.rationalPoint j))
    apply hf'.subset
    rintro f ⟨t, rfl⟩
    refine ⟨_, ⟨t, rfl⟩, ?_⟩
    funext i j
    dsimp only
    rw [componentGrouping_eq]
    apply Bool.decide_congr
    constructor
    · rintro ⟨hi, hj, hc⟩
      exact ⟨hi.2, hj.2, hc⟩
    · rintro ⟨hi, hj, hc⟩
      have hiD : S10.rationalPoint i ∈ D t :=
        connectedComponentIn_nonempty_iff.mp ⟨_, hc⟩
      have hjD := connectedComponentIn_subset _ _ hc
      refine ⟨⟨?_, hi⟩, ⟨?_, hj⟩, hc⟩
      · rw [← hA t k]
        exact ⟨hiD, hVB hi⟩
      · rw [← hA t k]
        exact ⟨hjD, hVB hj⟩
  apply (Set.Finite.pi' hk).subset
  rintro f ⟨t, rfl⟩ k
  exact ⟨t, rfl⟩

end CriticalFK.P221
