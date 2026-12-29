import CriticalFK.P73CapSubset
import CriticalFK.P73CapEncoding

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open Equiv ST1 S03

variable {n : ℕ+}

def capSubsetFlip (B : Finset (Edge n)) (r : Dart n) (hr : r.1 ∉ B) :
    Perm (capSubset (retainedDarts B) r) :=
  (capSubsetEquiv (retainedDarts B) r hr).symm.trans
    ((sumCongr (submapFlip B) (Equiv.refl Unit)).trans (capSubsetEquiv (retainedDarts B) r hr))

theorem capSubsetFlip_congr (B : Finset (Edge n)) (r : Dart n) (hr : r.1 ∉ B) :
    Function.Semiconj (capSubsetEquiv (retainedDarts B) r hr)
      (sumCongr (submapFlip B) (Equiv.refl Unit)) (capSubsetFlip B r hr) := by
  intro x
  simp only [capSubsetFlip, Equiv.trans_apply, symm_apply_apply]

theorem capSubsetFlip_root (B : Finset (Edge n)) (r : Dart n) (hr : r.1 ∉ B) :
    capSubsetFlip B r hr (capSubsetRoot _ r) = capSubsetRoot _ r :=
  (capSubsetFlip_congr B r hr (.inr ())).symm

theorem capSubsetFlip_old (B : Finset (Edge n)) (r : Dart n) (hr : r.1 ∉ B)
    (x : capSubset (retainedDarts B) r) (hx : x.val.1 ∈ B) :
    (capSubsetFlip B r hr x).val = edgeFlip n x.val := by
  have he : x = capSubsetEquiv (retainedDarts B) r hr (.inl ⟨x.val,hx⟩) := rfl
  rw [he, ← capSubsetFlip_congr]
  rfl

theorem cap_normalized_encoding (T : Decorated n) (B : Finset (Edge n)) (r : Dart n)
    (hr : r.1 ∉ B) (hcr : r.1 ∉ T.2)
    (hf : returnPerm T.1.val (capSubset (retainedDarts B) r) (capSubsetRoot _ r) ≠ capSubsetRoot _ r)
    (hconn : ∀ a b, (submapGraph T.1.val B).Reachable a b)
    {q : ℕ}
    (hd : IsDisk q (normalizedDecoration T B (capSubsetPred (retainedDarts B) r hr T.1.val hf) hconn)) :
    ∃ D : Disk q, Nonempty (CapEncoding D (returnPerm T.1.val (capSubset (retainedDarts B) r))
      (capSubsetFlip B r hr) (fun x => x.val.1 ∈ T.2) (capSubsetRoot _ r)) := by
  let d := capSubsetPred (retainedDarts B) r hr T.1.val hf
  let C := normalizedDecoration T B d hconn
  let D := diskOfDecorated C hd
  obtain ⟨H⟩ := cap_diskOfDecorated C hd
  let eN := sumCongr (submapDartEquiv B d) (Equiv.refl Unit)
  let eS := capSubsetEquiv (retainedDarts B) r hr
  have hrot : Function.Semiconj eN (pointInsert C.1.val (root _))
      (pointInsert (submapRotation T.1.val B) d) :=
    pointInsert_congr _ _ (submapDartEquiv B d) (normalizedRotation_congr _ _ _) _ _
      (submapDartEquiv_root _ _)
  have hflip : Function.Semiconj eN (sumCongr (edgeFlip _) (Equiv.refl Unit))
      (sumCongr (submapFlip B) (Equiv.refl Unit)) := by
    rintro (x | u)
    · exact congrArg Sum.inl (submapDartEquiv_flip B d x)
    · rfl
  refine ⟨D, ⟨⟨H.e.trans (eN.trans eS), ?_, ?_, ?_, ?_⟩⟩⟩
  · intro x
    change eS (eN (H.e (capRotation D x))) = _
    rw [H.rotation, hrot]
    exact capSubset_rotation (retainedDarts B) r hr T.1.val hf _
  · intro x
    change eS (eN (H.e (capFlip D x))) = _
    rw [H.flip, hflip, capSubsetFlip_congr]
    rfl
  · intro x
    rw [H.crossed]
    change capPredicate (fun a => a.1 ∈ C.2) (H.e x) ↔ (eS (eN (H.e x))).val.1 ∈ T.2
    rcases H.e x with y | u
    · exact normalized_crossed T B d hconn y
    · exact iff_of_false id hcr
  · change eS (eN (H.e (.inr ()))) = _
    rw [H.root]
    rfl

theorem cap_empty_encoding (T : Decorated n) (B : Finset (Edge n)) (r : Dart n)
    (hr : r.1 ∉ B) (hcr : r.1 ∉ T.2) (he : ¬ B.Nonempty) :
    Nonempty (CapEncoding pointDisk (returnPerm T.1.val (capSubset (retainedDarts B) r))
      (capSubsetFlip B r hr) (fun x => x.val.1 ∈ T.2) (capSubsetRoot _ r)) := by
  have hall : ∀ x : capSubset (retainedDarts B) r, x = capSubsetRoot _ r := by
    intro x
    apply Subtype.ext
    exact x.property.resolve_left (fun hx => he ⟨x.val.1,hx⟩)
  let e : CapDart pointDisk ≃ capSubset (retainedDarts B) r :=
    Equiv.ofBijective (fun _ => capSubsetRoot _ r) ⟨by
      rintro (x | u) (y | v) h
      · exact Fin.elim0 x
      · exact Fin.elim0 x
      · exact Fin.elim0 y
      · exact congrArg Sum.inr (Subsingleton.elim _ _), by
      intro x
      exact ⟨.inr (), (hall x).symm⟩⟩
  refine ⟨⟨e, ?_, ?_, ?_, rfl⟩⟩
  · intro x
    exact (hall _).symm
  · intro x
    exact (capSubsetFlip_root B r hr).symm
  · rintro (x | u)
    · exact Fin.elim0 x
    · exact iff_of_false id hcr

variable {p : ℕ} {T : Decorated n} (h : IsDisk p T)
  {c : Dart n → Bool} (hc : IsColoring T c)
  (hb : ∀ a ∈ faceDarts T.1 (faceOf T.1 (root n)), c a = true)
  (L : TriangleLoop T) (hL : faceOf T.1 (edgeFlip n (root n)) ∈ loopFaceSet T L)

include h hc hb hL in
theorem normalized_root_cut_disk (B : Finset (Edge n)) (r : retainedDarts B)
    (ha : r.val.1 ∈ (rootLoopRemoved T L)ᶜ)
    (hB : B = componentEdges T.1.val (rootLoopRemoved T L)ᶜ r.val)
    (hconn : ∀ a b, (submapGraph T.1.val B).Reachable a b)
    (hr : rootCutLabel T L c r.val = .inr true) :
    IsDisk (faceDegree (normalizedDecoration T B r hconn).1
      (faceOf (normalizedDecoration T B r hconn).1 (root _)))
      (normalizedDecoration T B r hconn) := by
  have H := root_cut_component_isDisk h hc hb L hL ⟨r.val,ha⟩ true hr
  have hh : ∀ (B' : Finset (Edge n)) (he : B' = componentEdges T.1.val (rootLoopRemoved T L)ᶜ r.val)
      (r' : retainedDarts B') (he' : r'.val = r.val)
      (hc' : ∀ a b, (submapGraph T.1.val B').Reachable a b),
      IsDisk (faceDegree (normalizedDecoration T B' r' hc').1
        (faceOf (normalizedDecoration T B' r' hc').1 (root _))) (normalizedDecoration T B' r' hc') := by
    intro B' he r' he' hc'
    subst B'
    have he'' : r' = componentRoot T.1.val (rootLoopRemoved T L)ᶜ ⟨r.val,ha⟩ := Subtype.ext he'
    subst r'
    exact H
  exact hh B hB r rfl hconn

include h hc hb hL in
theorem root_cap_encoding :
    ∃ q : ℕ, ∃ D : Disk q, Nonempty (CapEncoding D
      (returnPerm T.1.val (capSubset (retainedDarts (componentEdges T.1.val (rootLoopRemoved T L)ᶜ (root n))) (root n)))
      (capSubsetFlip (componentEdges T.1.val (rootLoopRemoved T L)ᶜ (root n)) (root n)
        (fun hm => (Finset.mem_compl.mp (componentEdges_subset _ _ _ hm)) (Finset.mem_insert_self _ _)))
      (fun x => x.val.1 ∈ T.2) (capSubsetRoot _ (root n))) := by
  let A := (rootLoopRemoved T L)ᶜ
  let B := componentEdges T.1.val A (root n)
  have hr : (root n).1 ∉ A := by simp [A, rootLoopRemoved]
  have hrB : (root n).1 ∉ B := fun hm => hr (componentEdges_subset _ _ _ hm)
  have hcr : (root n).1 ∉ T.2 := fun hx => crossed_not_boundary h hx rfl
  by_cases he : B.Nonempty
  · have hf := component_cap_nonfixed T.1.val A (root n) hr he
    let r := capSubsetPred (retainedDarts B) (root n) hrB T.1.val hf
    have har := component_cap_predecessor_cycle T.1.val A (root n) hr hf
    have hre : (clusterGraph T.1.val A).Reachable (root n) r.val :=
      boundary_cycle_reachable_inv _ _ har
    have hlabel : rootCutLabel T L c r.val = .inr true :=
      ((rootLoopCutPerm_sameCycle h hc (hb _ (by simp [faceDarts])) L hL _ _).mp har).symm.trans
        (rootCutLabel_boundary h L c _ rfl)
    have hconn := componentEdges_connected T.1.val A (root n)
    have hd := normalized_root_cut_disk h hc hb L hL B r (componentEdges_subset _ _ _ r.property)
      (componentEdges_eq_of_reachable _ _ hre) hconn hlabel
    obtain ⟨D, H⟩ := cap_normalized_encoding T B (root n) hrB hcr hf hconn hd
    exact ⟨_, D, H⟩
  · exact ⟨0, pointDisk, cap_empty_encoding T B (root n) hrB hcr he⟩

#print axioms root_cap_encoding
end CriticalFK.P73
