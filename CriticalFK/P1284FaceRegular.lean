import CriticalFK.P1284FaceSub

/-! Full inheritance for a ring whose parent has at least two boundary sides. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1284
open I01 S03 S08 P490 P506

variable {n : ℕ+} {M : ST1.Decorated n}

theorem face_geometry_regular {T D E : EmbeddedDisk M} {s : F14.Side} {runs : List ℕ}
    (hT : DiskGeometry T) (h : EmbeddedFaceModel T D E s runs)
    (hp : 2 ≤ T.filling.1) : DiskGeometry D ∧ DiskGeometry E := by
  obtain ⟨hk, hsum, hper, e, hj, hd, he, hdc, hec, _⟩ := h
  have hj' := active_join hT.injective hj
  have H := run_RW D.filling.2 E.filling.2 s hk hsum.symm (by omega)
  have hper' : E.filling.1 + 2 = T.filling.1 +
      ct (runWord s runs) true (runWord s runs).length := by rwa [run_true]
  have hplaced := geometry_placed hT
  have hD := P656.placed_face_inner hplaced H hj' hper' (by omega) D.anchor
  have hE := P656.placed_face_outer hplaced H hj' hper' (by omega) E.anchor
  refine ⟨geometry_of_sub hT _ (face_sub_inner H hj' hper') hd ?_ ?_,
    geometry_of_sub hT _ (face_sub_outer H hj' hper') he ?_ ?_⟩
  · intro a
    simp only [hd]
    exact hD.vertex a
  · intro a ha
    rw [hd, hdc]
    exact hD.rim a ha
  · intro a
    simp only [he]
    exact hE.vertex a
  · intro a ha
    rw [he, hec]
    exact hE.rim a ha

#print axioms face_geometry_regular
end CriticalFK.P1284
