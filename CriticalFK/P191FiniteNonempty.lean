import CriticalFK.P70JoinEdge
import CriticalFK.P70PermutationSurgery
import Mathlib.Logic.Equiv.Fin.Rotate

/-! A planar star with every positive number of edges. This supplies the
normalization witness even at small sizes, independently of any asymptotic. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P191
open ST1

def starRotation (n : ℕ+) : Rotation n where
  toFun d := if d.2 then (finRotate n d.1, true) else (d.1, false)
  invFun d := if d.2 then ((finRotate n).symm d.1, true) else (d.1, false)
  left_inv d := by rcases d with ⟨i, b⟩; cases b <;> simp
  right_inv d := by rcases d with ⟨i, b⟩; cases b <;> simp

theorem star_apply_true (n : ℕ+) (i : Fin (n : ℕ)) :
    starRotation n (i, true) = (finRotate n i, true) := rfl

theorem star_apply_false (n : ℕ+) (i : Fin (n : ℕ)) :
    starRotation n (i, false) = (i, false) := rfl

theorem central_reachable {n : ℕ+} (G : SimpleGraph (Dart n))
    (h : ∀ i, G.Reachable (i, true) (finRotate n i, true)) (i j : Fin (n : ℕ)) :
    G.Reachable (i, true) (j, true) := by
  have h0 (k : ℕ) (hk : k < n) :
      G.Reachable (⟨0, n.property⟩, true) (⟨k, hk⟩, true) := by
    induction k with
    | zero => exact SimpleGraph.Reachable.refl _
    | succ k ih =>
      have hk' : k < n := Nat.lt_of_succ_lt hk
      refine (ih hk').trans ?_
      convert h ⟨k, hk'⟩ using 1
      congr 1
      apply Fin.ext
      rw [finRotate_apply]
      exact (Fin.val_add_one_of_lt' (i := ⟨k, hk'⟩) hk).symm
  exact (h0 i.val i.isLt).symm.trans (h0 j.val j.isLt)

def starVertex {n : ℕ+} (d : Dart n) : Option (Fin (n : ℕ)) :=
  if d.2 then none else some d.1

theorem starVertex_step (n : ℕ+) (d : Dart n) :
    starVertex (starRotation n d) = starVertex d := by
  rcases d with ⟨i, b⟩
  cases b <;> rfl

theorem starVertex_iff (n : ℕ+) (x y : Dart n) :
    (vertexGraph (starRotation n)).Reachable x y ↔ starVertex x = starVertex y := by
  constructor
  · apply P70.reachable_invariant
    intro a b hab
    rcases hab.2 with h | h
    · rw [← h]; exact (starVertex_step n a).symm
    · rw [← h]; exact starVertex_step n b
  · rcases x with ⟨i, bi⟩
    rcases y with ⟨j, bj⟩
    cases bi <;> cases bj
    · intro h
      have hij : i = j := Option.some.inj h
      subst j
      exact SimpleGraph.Reachable.refl _
    · simp [starVertex]
    · simp [starVertex]
    · intro _
      exact central_reachable _ (fun k => P70.perm_step (starRotation n) (k, true)) i j

theorem star_vertexCount (n : ℕ+) : vertexCount (starRotation n) = (n : ℕ) + 1 := by
  have hs : Function.Surjective (@starVertex n) := by
    rintro (_ | i)
    · exact ⟨(⟨0, n.property⟩, true), rfl⟩
    · exact ⟨(i, false), rfl⟩
  have h := Fintype.card_congr
    (P70.componentEquivOfReachability _ _ (starVertex_iff n) hs)
  simpa [vertexCount] using h

theorem face_star_true (n : ℕ+) (i : Fin (n : ℕ)) :
    faceRotation (starRotation n) (i, true) = (i, false) := by
  simp [faceRotation, starRotation, edgeFlip]

theorem face_star_false (n : ℕ+) (i : Fin (n : ℕ)) :
    faceRotation (starRotation n) (finRotate n i, false) = (i, true) := by
  simp [faceRotation, starRotation, edgeFlip]

theorem star_face_connected (n : ℕ+) (x y : Dart n) :
    (vertexGraph (faceRotation (starRotation n))).Reachable x y := by
  let G := vertexGraph (faceRotation (starRotation n))
  have hb (i : Fin (n : ℕ)) : G.Reachable (i, true) (i, false) := by
    have h := P70.perm_step (faceRotation (starRotation n)) (i, true)
    change G.Reachable (i, true) (faceRotation (starRotation n) (i, true)) at h
    rw [face_star_true] at h
    exact h
  have hc (i : Fin (n : ℕ)) : G.Reachable (i, true) (finRotate n i, true) := by
    have h := P70.perm_step (faceRotation (starRotation n)) (finRotate n i, false)
    rw [face_star_false] at h
    exact h.symm.trans (hb _).symm
  have hd (d : Dart n) : G.Reachable d (d.1, true) := by
    rcases d with ⟨i, b⟩
    cases b
    · exact (hb i).symm
    · exact SimpleGraph.Reachable.refl _
  exact (hd x).trans ((central_reachable G hc x.1 y.1).trans (hd y).symm)

theorem star_faceCount (n : ℕ+) : vertexCount (faceRotation (starRotation n)) = 1 := by
  let e := P70.componentEquivOfReachability
    (vertexGraph (faceRotation (starRotation n))) (fun _ => ())
    (fun x y => ⟨fun _ => rfl, fun _ => star_face_connected n x y⟩)
    (fun _ => ⟨root n, rfl⟩)
  exact (Fintype.card_congr e).trans (Fintype.card_unit)

theorem star_planar (n : ℕ+) : Planar (starRotation n) := by
  refine ⟨?_, by rw [star_vertexCount, star_faceCount]⟩
  intro x y
  let G := clusterGraph (starRotation n) Finset.univ
  have hr (d : Dart n) : G.Reachable d (starRotation n d) := by
    by_cases h : d = starRotation n d
    · exact h ▸ SimpleGraph.Reachable.refl d
    · exact SimpleGraph.Adj.reachable ⟨h, Or.inl (Or.inl rfl)⟩
  have hb (i : Fin (n : ℕ)) : G.Reachable (i, false) (i, true) := by
    apply SimpleGraph.Adj.reachable
    refine ⟨by simp, Or.inl (Or.inr ⟨Finset.mem_univ _, ?_⟩)⟩
    simp [edgeFlip]
  have hd (d : Dart n) : G.Reachable d (d.1, true) := by
    rcases d with ⟨i, b⟩
    cases b
    · exact hb i
    · exact SimpleGraph.Reachable.refl _
  exact (hd x).trans ((central_reachable G (fun i => hr (i, true)) x.1 y.1).trans (hd y).symm)

def starClass (n : ℕ+) : F n := Quotient.mk _ (⟨starRotation n, star_planar n⟩, ∅)

theorem partitionFunction_pos (n : ℕ+) : 0 < FiniteModel.partitionFunction n := by
  have h : 0 < FiniteModel.classWeight (starClass n) := by
    unfold FiniteModel.classWeight weight
    positivity
  exact h.trans_le (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))

#print axioms star_planar
#print axioms partitionFunction_pos
end CriticalFK.P191
