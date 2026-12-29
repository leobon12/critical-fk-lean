import CriticalFK.P599Family

/-! The names of this file stay for the other files of P539. -/
noncomputable section
namespace CriticalFK.P539
open I01 P599

/-- `I01.SurfaceFamilyExists`. -/
abbrev StandardFamily : Prop := SurfaceFamilyExists

theorem family_of_standard (h : StandardFamily) : SurfaceFamilyExists := h

theorem StandardFamily_of (h : SharedExtraction) : StandardFamily := SurfaceFamilyExists_of h

end CriticalFK.P539
