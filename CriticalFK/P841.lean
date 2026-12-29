import CriticalFK.P841Extract

/-! P841: independent thinning by finite partition tags. -/
noncomputable section
open MeasureTheory
namespace CriticalFK.P841

theorem Gap4_of : CriticalFK.P657.Gap4 := by
  apply Gap4_from
  · intro n r μ tag hμ hp
    letI := hμ
    exact sample_law μ tag hp
  · intro n r μ tag hμ hp
    letI := hμ
    exact joint_extract_law μ tag hp
  · intro n r μ tag hμ hp
    letI := hμ
    exact sample_extract_ae μ tag hp

end CriticalFK.P841

#print axioms CriticalFK.P841.Gap4_of
