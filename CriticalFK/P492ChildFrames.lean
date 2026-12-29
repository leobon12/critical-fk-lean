import CriticalFK.S48StatementsLevel
import CriticalFK.S48StatementsFinite

/-! Zero-perimeter children cannot carry capped frames. The repaired family
only asks for frames of positive-perimeter children. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical

namespace CriticalFK.P492
open S48

theorem frame_perimeter_pos {D : S08.Filling} (F : Frame D) : 0 < D.1 := by
  obtain ⟨_, _, _, _, i, _, _⟩ := F.exact
  have hi : i.val < D.1 := i.isLt
  omega

theorem no_frame_zero {D : S08.Filling} (hD : D.1 = 0) : IsEmpty (Frame D) :=
  ⟨fun F => by simpa [hD] using frame_perimeter_pos F⟩

theorem near_perimeter_pos {Ω : Type} [MeasurableSpace Ω]
    {T : TreeSpace Ω} {d : ℕ} {ε : ℝ} {x : FDisk} {ω : Ω}
    (h : Near T d ε x ω) : 0 < x.1.1 := by
  obtain ⟨F, _, _⟩ := h
  exact frame_perimeter_pos F

theorem frame_nonempty_of_capSphere (hcap : S48.CapSphere) (D : S08.Filling)
    (hp : 0 < D.1) : Nonempty (Frame D) := by
  obtain ⟨J, hJ⟩ := (hcap D hp).1
  obtain ⟨F, _, _⟩ := ((hcap D hp).2 J hJ).2.2.2
  exact ⟨F⟩

theorem childFrames_nonempty (hcap : S48.CapSphere) (L : LevelData) :
    Nonempty (ChildFrames L) := by
  exact ⟨fun _ _ P _ hp => Classical.choice
    (frame_nonempty_of_capSphere hcap P.filling hp)⟩


#print axioms frame_perimeter_pos
#print axioms frame_nonempty_of_capSphere
#print axioms childFrames_nonempty

end CriticalFK.P492
