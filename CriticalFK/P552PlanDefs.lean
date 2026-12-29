import CriticalFK.P552Projections
import CriticalFK.P552Support
import CriticalFK.P552Endpoints
import CriticalFK.P552CaseAccounting

/-! Interfaces separating spatial localization, normalized coordinates, and
finite local decoding. None includes a conclusion of P7.9. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P552

/-- The primitive limits used by the already proved affine accounting lemma. -/
def CoordinateLimits {Ω : Type} [MeasurableSpace Ω] (p : I01.PrimaryData Ω)
    (c : I01.FiniteChartCode) (z : Ω × I01.MosaicMarks) : Prop :=
  (∀ i : Fin c.key.schema.first.length,
    Tendsto (fun j => ((I01.chartCoordinates c.key (p.finite j z.1)
      (p.scale j) z.2).Y i : ℝ) / p.scale j) atTop
        (𝓝 (I01.limitCoordinate p c z i))) ∧
  ∀ i : Fin c.key.schema.chunks,
    Tendsto (fun j => ((I01.chartCoordinates c.key (p.finite j z.1)
      (p.scale j) z.2).e i : ℝ) / p.scale j) atTop (𝓝 0)

/-- Geometric region of a block in an arbitrary finite realization. -/
def blockRegion (c : I01.FiniteChartCode) (r : I01.ChartRealization)
    (b : Fin c.blocks) : Set ST1.Sphere :=
  ⋃ i ∈ (c.groups[b.val]?.getD []),
    (((I01.finiteMosaicPieces r.sample r.scale c.key.requests r.marks)[i]?).map
      (fun p => r.placement '' (p.cell ∪ p.star))).getD ∅

/-- Every whole flag that meets an inner compact occurs in the retained raw
side lists. Mere containment in a union of stars is not enough for a decoder. -/
def InnerCovered (c : I01.FiniteChartCode)
    (K : Fin c.blocks → Set ST1.Sphere) (r : I01.ChartRealization) : Prop :=
  ∀ b, ∀ t : ST1.Flag (ST4.size r.sample.1),
    let M := ST1.representative r.sample.2.1.1.1
    let A := Set.range (fun q => r.placement (ST1.flagInclusion M.1.val t q))
    (A ∩ K b).Nonempty →
      ∃ i ∈ (c.groups[b.val]?.getD []), ∃ piece : I01.MosaicPiece r.sample,
        (I01.finiteMosaicPieces r.sample r.scale c.key.requests r.marks)[i]? = some piece ∧
        ∃ a ∈ piece.sides, t = I01.sideFlag M false a ∨ t = I01.sideFlag M true a

abbrev DecoderInput (c : I01.FiniteChartCode) :=
  I01.ChartRaw c × ((b : Fin c.blocks) → F07.IntVec (c.dim b))

abbrev Decoder (c : I01.FiniteChartCode) :=
  DecoderInput c → Fin c.blocks → ℕ → ℝ≥0∞

def decoderInput (c : I01.FiniteChartCode) (r : I01.ChartRealization) : DecoderInput c :=
  (I01.chartRaw c r, (I01.compiledProgram c).eval
    (I01.chartCoordinates c.key r.sample r.scale r.marks).Y
    (I01.chartCoordinates c.key r.sample r.scale r.marks).e)

/-- The two costs are selected by the same test-index convention as buffered. -/
def primalIndex (k : ℕ) : Prop := k.unpair.2.unpair.2 = 0

theorem nearestMatch_owner_eq (u : ℕ) (qs : List (Occurrence × Occurrence)) :
    I01.nearestMatch u qs = nearestMatch u qs := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    simp only [I01.nearestMatch, nearestMatch, ih]
    cases nearestMatch u qs <;> rfl

/-- The installed endpoint reader agrees identically at both occurrences,
including when no match exists. This is equality, not a convergence claim. -/
theorem viableCase_points_eq {Ω : Type} [MeasurableSpace Ω]
    (p : I01.PrimaryData Ω) (c : I01.FiniteChartCode) (b : Fin c.blocks)
    (z : Ω × I01.MosaicMarks) (s t : I01.BoundaryPort) (rev : Bool) (k : ℕ) (u : ℝ) :
    (I01.viableCase p c b z s t rev k).sourcePoint u =
      (I01.viableCase p c b z s t rev k).transportedPoint u := by
  simpa only [I01.viableCase, matchedSourcePoint, matchedConsumerPoint,
    I01.branchMatchAt, branchMatchAt, nearestMatch_owner_eq,
    I01.matchedOccurrences, matchedOccurrences] using matched_points_eq p c z s t rev k u

end CriticalFK.P552
