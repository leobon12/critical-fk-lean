import CriticalFK.P1409Geometry

/-! Scalar readers and nondegeneracy for the ordinary witness. -/
namespace CriticalFK.P1409

/-- No additional hypotheses: completed measurability holds even on junk
metrics, and same-component anchors have positive finite length almost surely. -/
theorem Gap2_of : CriticalFK.P522.Gap2 :=
  Gap2_outline finiteInternal_of

end CriticalFK.P1409
