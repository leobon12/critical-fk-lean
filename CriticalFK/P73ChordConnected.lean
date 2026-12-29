import CriticalFK.P73ChordPerm

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open Equiv ST1 S03

variable {s : ℕ} (D : Disk s)

theorem chord_connected (k : ℕ) (x y : ChordDart D) :
    Quot.mk (rotationRelation (chordRotation D k) (chordFlip D)) x =
      Quot.mk (rotationRelation (chordRotation D k) (chordFlip D)) y := by
  let R := rotationRelation (chordRotation D k) (chordFlip D)
  let q : Quot (rotationRelation (capRotation D) (capFlip D)) → Quot R :=
    Quot.lift (fun a => Quot.mk R (.inl a)) (by
      rintro a b (rfl | rfl)
      · exact pointInsert_relation_path _ _ R (fun _ => Or.inl rfl) a
      · rcases a with a | ⟨⟩
        · exact Quot.sound (Or.inr (chordFlip_old D a))
        · rfl)
  have hnew : Quot.mk R (.inl (.inr ())) = Quot.mk R (.inr ()) :=
    Quot.sound (Or.inr (chordFlip_root D))
  have h (a : ChordDart D) : Quot.mk R a = Quot.mk R (.inr ()) := by
    rcases a with a | ⟨⟩
    · exact (congrArg q (cap_connected D a (.inr ()))).trans hnew
    · rfl
  exact (h x).trans (h y).symm

theorem chord_planar (k : ℕ) (hk : 0 < k) (hle : k ≤ s + 1) :
    P72.APlanar (chordFlip D) (chordFace D k) (diskEdges D + 1) := by
  refine ⟨rotation_connected_to_faces _ _ (chord_connected D k), ?_⟩
  have hv : P72.vrot (chordFlip D) (chordFace D k) = chordRotation D k := by
    ext a
    change chordFlip D ((chordFlip D).symm (chordRotation D k a)) = _
    exact apply_symm_apply _ _
  rw [hv, ← cycleCount_eq_quot, ← cycleCount_eq_quot]
  exact chord_euler D k hk hle

theorem chord_crossed_flip (a : ChordDart D) :
    chordCrossed D (chordFlip D a) ↔ chordCrossed D a := by
  rcases a with (a | ⟨⟩) | ⟨⟩
  · rw [chordFlip_old]
    exact diskFlipPerm_crossed D a
  · rw [chordFlip_root]; rfl
  · rw [chordFlip_new]; rfl

#print axioms chord_planar
end CriticalFK.P73
