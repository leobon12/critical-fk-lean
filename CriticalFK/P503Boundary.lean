import CriticalFK.P503Isom

noncomputable section
open scoped Classical
namespace CriticalFK.P503
open ST1 S03 Equiv P73

theorem boundary_last {p : ℕ} (D : PositiveDisk p) :
    (faceRotation (representative D.2.val).1.val).symm (root D.1) =
      (faceRotation (representative D.2.val).1.val)^[p-1] (root D.1) := by
  let f := faceRotation (representative D.2.val).1.val
  have hp := (P182.rawD_isDisk D).per
  change Function.minimalPeriod f (root D.1) = p at hp
  apply f.injective
  rw [apply_symm_apply]
  change root D.1 = f (f^[p-1] (root D.1))
  rw [← Function.iterate_succ_apply' (f : Dart D.1 → _) (p-1),
    show (p-1).succ = p from by have := D.2.property.1; omega]
  simpa only [hp] using (Function.iterate_minimalPeriod (f := (f : Dart D.1 → _)) (x := root D.1)).symm

theorem capFace_new {p : ℕ} (D : Disk p) :
    capFace D (.inr ()) = ((boundaryDart D 0).map Sum.inl).getD (.inr ()) := by
  cases D with
  | inl D => rfl
  | inr D =>
    rw [capFace_positive]
    change (pointPrepend (faceRotation (representative D.2.val).1.val) (root D.1)
      (.inr ()) : Dart D.1 ⊕ Unit) = .inl (root D.1)
    rw [pointPrepend_eq,pointInsert_new]
    simp only [apply_symm_apply]

theorem capFace_old {p : ℕ} (D : Disk p) (a : DiskDart D) :
    capFace D (.inl a) = if boundaryDart D (p-1) = some a then .inr ()
      else .inl (diskNext D a) := by
  cases D with
  | inl D => exact Fin.elim0 a
  | inr D =>
    change Dart D.1 at a
    split_ifs with h
    · have ha : (faceRotation (representative D.2.val).1.val)^[p-1] (root D.1) = a :=
        Option.some.inj h
      rw [capFace_positive]
      change (pointPrepend (faceRotation (representative D.2.val).1.val) (root D.1)
        (.inl a) : Dart D.1 ⊕ Unit) = .inr ()
      rw [pointPrepend_eq,boundary_last,ha,pointInsert_at]
    · have ha : a ≠ (faceRotation (representative D.2.val).1.val)^[p-1] (root D.1) :=
        fun he => h (congrArg some he.symm)
      rw [capFace_positive]
      change (pointPrepend (faceRotation (representative D.2.val).1.val) (root D.1)
        (.inl a) : Dart D.1 ⊕ Unit) = .inl (faceRotation (representative D.2.val).1.val a)
      rw [pointPrepend_eq,boundary_last,pointInsert_other _ _ _ ha]

theorem capFace_iter {p : ℕ} (D : Disk p) (n : ℕ) (hn : n < p) :
    some ((capFace D)^[n+1] (.inr ())) = (boundaryDart D n).map Sum.inl := by
  cases D with
  | inl D => have := D.property; omega
  | inr D =>
    let f := faceRotation (representative D.2.val).1.val
    have hp := (P182.rawD_isDisk D).per
    change Function.minimalPeriod f (root D.1) = p at hp
    have hp' : Function.minimalPeriod f (f.symm (root D.1)) = p := by
      rw [← cycleSize_eq_period,cycleSize_sameCycle f
        (Perm.SameCycle.symm_apply_left Perm.SameCycle.rfl),cycleSize_eq_period,hp]
    rw [capFace_positive]
    change (some ((pointPrepend f (root D.1))^[n+1] (.inr ())) : Option (Dart D.1 ⊕ Unit)) =
      some (.inl (f^[n] (root D.1)))
    rw [pointPrepend_eq,pointInsert_iter_new _ _ n (by simpa only [hp'] using hn)]
    change some (Sum.inl (f^[n+1] (f.symm (root D.1)))) = some (Sum.inl (f^[n] (root D.1)))
    rw [Function.iterate_succ_apply,apply_symm_apply]

end CriticalFK.P503
