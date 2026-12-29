import CriticalFK.P73CapFaceSizes
import CriticalFK.P73DiskEncoding

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open ST1 S03 Equiv

theorem capFace_other {p : ℕ} (D : Disk p) (a : CapDart D)
    (ha : ¬ (capFace D).SameCycle (.inr ()) a) :
    cycleSize (capFace D) a = 3 ∧ crossedCycleSize (capFace D) (capCrossed D) a = 2 := by
  rcases a with a | u
  · cases D with
    | inl u => exact Fin.elim0 a
    | inr D =>
      change Dart D.1 at a
      rw [capFace_positive] at ha ⊢
      change ¬ (pointPrepend (faceRotation (representative D.2.val).1.val) (root D.1)).SameCycle
        (.inr ()) (.inl a) at ha
      have hh := isDisk_abstract (identityEnc (representative D.2.val)) D.2.property
      have hn := mt (pointPrepend_root_old (faceRotation (representative D.2.val).1.val)
        (root D.1) a).mpr ha
      have hs := hh.2.2.2.1 a hn
      change cycleSize (pointPrepend (faceRotation (representative D.2.val).1.val) (root D.1)) (.inl a) = 3 ∧
        crossedCycleSize (pointPrepend (faceRotation (representative D.2.val).1.val) (root D.1))
          (capPredicate (fun b => b.1 ∈ (representative D.2.val).2)) (.inl a) = 2
      rw [cycleSize_pointPrepend_other _ _ _ hn, crossedCycleSize_pointPrepend_other]
      exact hs
  · cases u
    exact (ha Perm.SameCycle.rfl).elim

theorem cap_coloring {p : ℕ} (D : Disk p) :
    ∃ c : CapDart D → Bool,
      (∀ a, c (capRotation D a) = c a) ∧
      (∀ a, capCrossed D a ↔ c a ≠ c (capFlip D a)) ∧
      (∀ a, (capFace D).SameCycle (.inr ()) a → c a = true) := by
  cases D with
  | inl u =>
    refine ⟨fun _ => true, fun _ => rfl, ?_, fun _ _ => rfl⟩
    rintro (a | v)
    · exact Fin.elim0 a
    · exact iff_of_false id (fun h => h rfl)
  | inr D =>
    obtain ⟨c, hc, hb⟩ := D.2.property.2.2.2.2
    have hroot : c (root D.1) = true := hb _ (by simp [faceDarts])
    refine ⟨Sum.elim c (fun _ => true), ?_, ?_, ?_⟩
    · rintro (a | u)
      · change Dart D.1 at a
        change Sum.elim c (fun _ => true)
          (pointInsert (representative D.2.val).1.val (root D.1) (.inl a)) = c a
        by_cases ha : a = root D.1
        · subst a
          rw [pointInsert_at]
          exact hroot.symm
        · rw [pointInsert_other _ _ _ ha]
          exact hc.1 a
      · cases u
        change Sum.elim c (fun _ => true)
          (pointInsert (representative D.2.val).1.val (root D.1) (.inr ())) = true
        rw [pointInsert_new]
        exact (hc.1 _).trans hroot
    · rintro (a | u)
      · exact hc.2 a
      · exact iff_of_false id (fun h => h rfl)
    · rintro (a | u) ha
      · change Dart D.1 at a
        rw [capFace_positive] at ha
        have hh := (pointPrepend_root_old (faceRotation (representative D.2.val).1.val)
          (root D.1) a).mp ha
        apply hb
        simp only [faceDarts, Finset.mem_filter, Finset.mem_univ, true_and]
        exact (face_eq_iff_sameCycle _ _ _).mpr hh.symm
      · rfl

#print axioms capFace_other
#print axioms cap_coloring
end CriticalFK.P73
