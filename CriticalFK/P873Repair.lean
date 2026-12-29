import CriticalFK.I01DefsRetention

/-! P873: the clause `I01.PrimaryRequests` of a marked extraction. -/
noncomputable section
open MeasureTheory
namespace CriticalFK.P873
open I01

theorem requests_of_marked {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω}
    (hp : IsMarkedPrimaryExtraction p) : PrimaryRequests p :=
  hp.1.2.2.2.2.2.2.2.2.2.2.1

end CriticalFK.P873
