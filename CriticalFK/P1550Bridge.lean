import CriticalFK.P1550Plan

/-! P1550: the repaired text against the old one. `SurfaceMixed` is NOT a gap and not a task: nothing in `IsSurface` gives it. It stands here only to show
in Lean that `P1816.MixedPair` is the whole difference between `P1550.PatchPools` and `P1868.PatchPools`. -/
noncomputable section
open MeasureTheory CriticalFK.I01
namespace CriticalFK.P1550

/-- The hypothesis which is missing in `P1868.PatchPools`: the exact law of sphere, central loop and height, for every surface of random size. -/
def SurfaceMixed : Prop := P598.ForSurfaces fun _ _ x _ _ => P1816.MixedPair (I01.inputLaw x)

/-- The old text is stronger: it does not ask for the exact law. -/
theorem patchPools_of_old (h : CriticalFK.P1868.PatchPools) : CriticalFK.P1550.PatchPools :=
  fun Ω m x T F L hb _ => h Ω m x T F L hb

/-- **The only difference.** Under the missing hypothesis the two texts are equivalent. -/
theorem same_texts (hM : CriticalFK.P1550.SurfaceMixed) : CriticalFK.P1550.PatchPools ↔ CriticalFK.P1868.PatchPools :=
  ⟨fun h Ω m x T F L hb => h Ω m x T F L hb (hM Ω m x T F L hb), patchPools_of_old⟩

/-- The old text from the plan and the missing hypothesis `hM`. -/
theorem old_plan (hM : CriticalFK.P1550.SurfaceMixed) (hF : CriticalFK.I01.FieldInputMeasurable) (r2 : CriticalFK.S43.U6_1a_signs) (r3 : CriticalFK.S02.CLE4SphereLaw)
    (r4 : CriticalFK.S10.U6_1c_disk) (r5 : CriticalFK.S10.U6_1c_removal) (r6 : CriticalFK.S10.P6_1) (r8 : CriticalFK.S10.L6_8) (r7 : CriticalFK.S08.P5_9)
    (s1 : CriticalFK.S44.Q13_chart) (s2 : CriticalFK.S44.Q13_fresh) (s3 : CriticalFK.S44.Q13_transport)
    (s4 : CriticalFK.S44.CritMap_exists) (s5 : CriticalFK.S44.Q13_trunk) (s6 : CriticalFK.S44.Q13_loops) (s7 : CriticalFK.S44.Q13_dense)
    (c2 : CriticalFK.P1868.Gap2) (c5 : CriticalFK.P1868.Gap5) (c6 : CriticalFK.P1868.Gap6)
    (g1 : CriticalFK.P1550.Gap1) (g2 : CriticalFK.P1550.Gap2) (g3 : CriticalFK.P1550.Gap3) : CriticalFK.P1868.PatchPools :=
  (same_texts hM).1 (PatchPools_plan hF r2 r3 r4 r5 r6 r8 r7 s1 s2 s3 s4 s5 s6 s7 c2 c5 c6 g1 g2 g3)

end CriticalFK.P1550
#print axioms CriticalFK.P1550.patchPools_of_old
#print axioms CriticalFK.P1550.same_texts
#print axioms CriticalFK.P1550.old_plan
