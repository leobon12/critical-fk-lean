import CriticalFK.P539Extraction
import CriticalFK.I01TopOrdinary

/-! P539: the two existence statements for ordinary extractions. The only input which is not a named step is
`P539.StandardFamily`: `I01.SurfaceFamilyExists` with a standard Borel sample space. It follows
from `P599.SharedExtraction` (`P599.Gap7`). -/
namespace CriticalFK.P539

theorem OrdinaryStandardExtractionExists_of (h1 : CriticalFK.P539.StandardFamily) (h2 : CriticalFK.I01.P8_5_surface)
    (h3 : CriticalFK.S01.P2_9) (h4 : CriticalFK.S02.CLE4SphereLaw) (h5 : CriticalFK.S08.P5_9) :
    CriticalFK.I01.OrdinaryStandardExtractionExists :=
  standard_of_family h1 h2 h3 h4 h5

theorem OrdinaryExtractionExists_of (h1 : CriticalFK.P539.StandardFamily) (h2 : CriticalFK.I01.P8_5_surface)
    (h3 : CriticalFK.S01.P2_9) (h4 : CriticalFK.S02.CLE4SphereLaw) (h5 : CriticalFK.S08.P5_9) :
    CriticalFK.I01.OrdinaryExtractionExists :=
  I01.OrdinaryExtractionExists_of_standard (standard_of_family h1 h2 h3 h4 h5)

/-- The same from the open piece of P599. -/
theorem OrdinaryStandardExtractionExists_of_shared (h1 : CriticalFK.P599.SharedExtraction)
    (h2 : CriticalFK.I01.P8_5_surface) (h3 : CriticalFK.S01.P2_9) (h4 : CriticalFK.S02.CLE4SphereLaw)
    (h5 : CriticalFK.S08.P5_9) : CriticalFK.I01.OrdinaryStandardExtractionExists :=
  standard_of_family (StandardFamily_of h1) h2 h3 h4 h5

end CriticalFK.P539

#print axioms CriticalFK.P539.OrdinaryStandardExtractionExists_of
#print axioms CriticalFK.P539.OrdinaryExtractionExists_of
#print axioms CriticalFK.P539.StandardFamily_of
#print axioms CriticalFK.P539.OrdinaryStandardExtractionExists_of_shared
