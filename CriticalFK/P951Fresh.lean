import CriticalFK.P951Outline

/-! P951: new survivor boundary occurrences are not inherited eligible slots. -/
noncomputable section
namespace CriticalFK.P951
open I01 S03 S08 S48 P490 P656 P799

theorem replacementFresh_of : ReplacementFresh := by
  intro k x z a ha eligible ho v hv hnew he
  obtain ⟨f, _, hf⟩ := (P659.event_sub ha).2
  obtain ⟨_, _, d, _, hd⟩ := (boundary_mem a.after.disk).mp hv
  have hnumber : sideNumber (z.disk.dart (f d)) = v := by
    rw [← hf d]
    exact hd
  have hslot := ho (f d) (hnumber ▸ he)
  obtain ⟨i, hi, hbd⟩ := hslot.lt
  exact hnew ((boundary_mem z.disk).mpr ⟨i, hi, f d, hbd, hnumber⟩)

end CriticalFK.P951

#print axioms CriticalFK.P951.replacementFresh_of
