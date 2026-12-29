import CriticalFK.P73AbstractDisk

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open ST1 S03 Equiv

variable {α : Type} [Finite α] {n : ℕ+} {T : Decorated n}
  {φ ν : Perm α} {P : α → Prop} {r : α}

def identityEnc (T : Decorated n) :
    P72.Enc T (edgeFlip n) (faceRotation T.1.val) (fun a => a.1 ∈ T.2) (root n) :=
  ⟨Equiv.refl _, fun _ => rfl, fun _ => rfl, fun _ => Iff.rfl, rfl⟩

theorem isDisk_abstract {p : ℕ} (e : P72.Enc T φ ν P r) (h : IsDisk p T) :
    AbstractDisk p φ ν P r := by
  refine ⟨h.1, ?_, ?_, ?_, ?_⟩
  · have hh := (enc_face_counts e (root n)).1.symm.trans h.2.1
    simpa only [e.root] using hh
  · have hh := (enc_face_counts e (root n)).2.symm.trans h.2.2.1
    simpa only [e.root] using hh
  · intro a ha
    obtain ⟨a, rfl⟩ := e.e.surjective a
    have hn : faceOf T.1 a ≠ faceOf T.1 (root n) := by
      intro he
      apply ha
      have hh := (enc_face_iff e _ _).mp he.symm
      simpa only [e.root] using hh
    have hh := h.2.2.2.1 _ hn
    exact ⟨(enc_face_counts e a).1.symm.trans hh.1,
      (enc_face_counts e a).2.symm.trans hh.2⟩
  · obtain ⟨c, hc, hb⟩ := h.2.2.2.2
    refine ⟨c ∘ e.e.symm, ?_, ?_, ?_⟩
    · intro a
      obtain ⟨a, rfl⟩ := e.e.surjective a
      simp only [Function.comp_apply, ← enc_rotation e, Equiv.symm_apply_apply]
      exact hc.1 a
    · intro a
      obtain ⟨a, rfl⟩ := e.e.surjective a
      simp only [Function.comp_apply, ← e.flip, Equiv.symm_apply_apply, ← e.crossed]
      exact hc.2 a
    · intro a ha
      obtain ⟨a, rfl⟩ := e.e.surjective a
      change c (e.e.symm (e.e a)) = true
      rw [Equiv.symm_apply_apply]
      apply hb
      simp only [faceDarts, Finset.mem_filter, Finset.mem_univ, true_and]
      apply (enc_face_iff e _ _).mpr
      rw [e.root]
      exact ha.symm

#print axioms isDisk_abstract
end CriticalFK.P73
