import CriticalFK.I01DefsSegments
import CriticalFK.I01StatementsSpine
import CriticalFK.S19StatementsRecurrence
import CriticalFK.S22StatementsAddress

/-! Closed balanced-disk geometry statements. All readers and measures are
fixed before a success event or probability bound is considered. -/
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology Classical
namespace CriticalFK.I01

/-- Finite joined-sphere realization, p.176. from: DiskEncoding,
TutteRealization, S03.P3_1. Zero perimeter has a separate point rule. -/
def JoinedDiskRealization : Prop :=
  ∀ (red : Bool), ∀ p > 0, ∀ D : S03.Disk p, ∃ J,
    Coloured.joinedAt red D = some J ∧ Coloured.ExactAt red J

/-- Chronological geometric realization, pp.173,176. from: D10_2,
JoinedDiskRealization, exact bridge/ring surgery. This checks the total
selectors; no estimate or limiting property is part of their definitions. -/
def SegmentGeometryRealization : Prop :=
  ∀ (red : Bool), ∀ p > 0, ∀ᵐ x ∂ diskLaw p, ∃ J,
    Coloured.joinedAt red x.1 = some J ∧ Coloured.ExactAt red J ∧
    (Coloured.segmentAt red J x.2).length = (S19.balancedSegment (diskCode x.1 x.2)).word.length+1 ∧
    Continuous (Coloured.pointAt red J x.2) ∧
    (∀ i, i+1 < (Coloured.segmentAt red J x.2).length →
      let T := ((Coloured.segmentAt red J x.2)[i]?).getD (Coloured.interiorAt red J)
      let U := ((Coloured.segmentAt red J x.2)[i+1]?).getD T
      DrawsAdvance J ((F14.DiskCode.retained^[i]) (diskCode x.1 x.2)) T U
        (advanceCode J ((F14.DiskCode.retained^[i]) (diskCode x.1 x.2)) T U)) ∧
    range (Coloured.curveAt red J x.2) ⊆ J.place '' (Coloured.interiorAt red J).cell

/-- Good-event measurability, p.177. from: SegmentGeometryRealization,
finite disk/coin-prefix countability, countable polygonal enumeration. -/
def GoodEventMeasurable : Prop :=
  ∀ (red : Bool) (ξ : ℝ), S19.GoodEventMeasurable (Coloured.colouredExperiment red 1 ξ)

/-- D10.8, p.177. from: GoodEventMeasurable; least-index selection. -/
def D10_8 : Prop :=
  ∀ (red : Bool) (ξ : ℝ), S19.D10_8 (Coloured.colouredExperiment red 1 ξ)

/-- U10.10 contact repair, p.177. from: SegmentGeometryRealization,
occurrence collar/contact lemma, LocalPrimalJoins. Half-edge ports can cost one primal edge even at the same geometric point. -/
def U10_10_intersections_real : Prop :=
  ∀ red ell ξ p x e c scale T k N t₁ t₂ j₁ j₂ l₁ r₁ l₂ r₂,
    let g := (Coloured.colouredExperiment red ell ξ).geometry p x
    S19.GoodWitness g e c scale T k N t₁ j₁ →
    S19.GoodWitness g e c scale T k N t₂ j₂ →
    S19.ComponentInterval g j₁ t₁ l₁ r₁ → S19.ComponentInterval g j₂ t₂ l₂ r₂ →
    l₁ < l₂ → l₂ < r₁ → r₁ < r₂ →
    ∃ u ∈ (g.candidates j₁).vertices, ∃ v ∈ (g.candidates j₂).vertices,
      g.distance u v ≤ 1

/-- U10.10 recurrence repair, p.178. from: U10_10_intersections_real,
P10_9,U10_8_parameters,L10_7. The incidence allowance pays the port join.
The constants do not depend on `ell`, the price of an edge which is no primal edge. -/
def U10_10_recurrence_real : Prop :=
  ∀ red ξ e c, e.Admissible ξ → c.Admissible → ∃ C > 0, ∃ J N₀ : ℕ,
    ∀ ell p x scale L k N, 0 < scale → 1 ≤ L → N₀ ≤ N →
    S19.JoinReader ((Coloured.colouredExperiment red ell ξ).geometry p x) L →
    S19.BadTimeSuccess ((Coloured.colouredExperiment red ell ξ).geometry p x) e c scale
      (F14.segmentBudget p) k N →
    S19.Recurrence e C J scale L k N
      (S19.joiningModulus ((Coloured.colouredExperiment red ell ξ).geometry p x) (F14.segmentBudget p))

/-- U10.10 terminal arithmetic, p.178. from: E9_13_actual,U10_8_parameters.
This is a genuine general arithmetic lemma with no experiment reader. -/
def U10_10_terminal : Prop := S19.U10_10_terminal

/-- Address contradiction, pp.209--210. from: E11_19,E11_20,E11_21,
D10_8,L10_4,L11_1,L11_2,L11_3,L11_4,L11_5,L11_7,L11_8,L11_12.
The same finite disk realization and countable separator reader are used. -/
def AddressContradiction : Prop :=
  ∀ ξ : ℝ, S22.AddressContradiction (segmentExperiment ξ)

/-- P11.13, pp.209--210. from: AddressContradiction. -/
def P11_13 : Prop := ∀ ξ : ℝ, S22.P11_13 (segmentExperiment ξ)

/-- P10.9, p.177. from: P11_13. This is literally the same event and law. -/
def P10_9 : Prop := ∀ ξ : ℝ, S19.P10_9 (segmentExperiment ξ)

/-- Fixed-parameter form, p.177. from: P10_9. -/
def BadTimeBound : Prop :=
  ∀ ξ e c B C, e.Admissible ξ → c.Admissible → 0 < B → 0 < C →
    S19.BadTimeBound (segmentExperiment ξ) e c B C

end CriticalFK.I01
