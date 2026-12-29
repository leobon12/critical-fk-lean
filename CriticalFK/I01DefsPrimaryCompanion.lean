import CriticalFK.I01DefsRetention
import CriticalFK.I01DefsExtraction

/-! The freely mixed pair is an auxiliary coordinate, not a replacement for
fixed-size FK sampling. Both live on the common probability space. Transfer
between their laws remains the density/reservoir theorem of Section 7. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace CriticalFK.I01

/-- Early primary coupling obligation. The finite pair law is stated inside
`IsPrimaryExtraction`; equality of probability spaces never identifies it
with the fixed-area FK marginal. The maximum removes the B(1)=0 endpoint. -/
def HasPrimaryCompanion {Ω : Type} [MeasurableSpace Ω] (x : SpatialData Ω) : Prop :=
  ∃ p : PrimaryData Ω, p.law = x.law ∧
    p.scale = (fun j => max 2 (S03.B (x.index j + 1))) ∧ IsMarkedPrimaryExtraction p

/-- An explicit witness selector, available only after the early common
existence obligation has supplied its witness. There is no uncharged fallback. -/
def primaryCompanion {Ω : Type} [MeasurableSpace Ω] (x : SpatialData Ω)
    (h : HasPrimaryCompanion x) : PrimaryData Ω := h.choose

theorem primaryCompanion_law {Ω : Type} [MeasurableSpace Ω] (x : SpatialData Ω)
    (h : HasPrimaryCompanion x) : (primaryCompanion x h).law = x.law :=
  h.choose_spec.1

theorem primaryCompanion_extraction {Ω : Type} [MeasurableSpace Ω]
    (x : SpatialData Ω) (h : HasPrimaryCompanion x) :
    IsPrimaryExtraction (primaryCompanion x h) := h.choose_spec.2.2.1

theorem primaryCompanion_marked {Ω : Type} [MeasurableSpace Ω]
    (x : SpatialData Ω) (h : HasPrimaryCompanion x) :
    IsMarkedPrimaryExtraction (primaryCompanion x h) := h.choose_spec.2.2

end CriticalFK.I01
