import CriticalFK.P1998Rel
import CriticalFK.P1856Repair
import CriticalFK.K14Pieces

/-! P1996: corrected text `Places` of `P1998.Gap9` = `P1998.MovedPlaces`.
The part of a chunk between the fractions s and t with t > 1 runs over the end of the chunk, up to the end of the ring, so out of W. Repair: `refinedCell` reads the fraction `min t 1`.
Part B (start of the central ring) is the clause `P1622.SameStart` of `P1622.RoutesAgree`. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1996
open I01 P701 P1621 P1622 P598 P1998

/-- `I01.refinedCell`, the second fraction cut off at 1; `F` is the text of the part (`MosaicPiece.part`, or `P1856.part`). -/
abbrev PartText := ∀ {x : PalmSample}, MosaicPiece x → ℚ → ℚ → Set (ST1.FlagSphere (ST1.representative x.2.1.1.1).1.val)

def refinedCell (F : PartText) (c : FiniteChartCode) (b : Fin c.blocks) (x : PalmSample) (P : ℝ) (m : MosaicMarks) :
    RefineCode → Set (ST1.FlagSphere (ST1.representative x.2.1.1.1).1.val)
  | .inl r => I01.refinedCell c b x P m (.inl r)
  | .inr (k,s,t) => ((blockPiece c b x P m k).map fun p => F p s (min t 1)).getD ∅

section Points
variable {Ω : Type} [MeasurableSpace Ω]

/-- `P701.pieceSet` with this text. -/
def pieceSet (F : PartText) (x : RawSurfaceData Ω) (c : FiniteChartCode) (b : Fin c.blocks) (s : Ω × MosaicMarks) (r : ℕ) : Set ST1.Sphere :=
  spatialUpperLimit fun j => gaugePlacement .marks x s.1 j '' refinedCell F c b (x.primary.finite j s.1) (x.primary.scale j) s.2 (refineCode r)
end Points

/-- New text of `P1998.MovedPlaces`, for a text F of the part. -/
def Places (F : PartText) : Prop := MovedHave fun x y _ _ z a W e e' q =>
  ∀ r, pieceSet F y e'.1 e'.2 q.2 r = affineSphere z a ⁻¹' pieceSet F x e.1 e.2 q.1 r ∧ pieceSet F y e'.1 e'.2 q.2 r ⊆ pt '' closure (points W)

/-- The old piece gives the new one for the present text of the part, up to the cut of the fraction: codes with t ≤ 1 are read as before. -/
theorem pieceSet_old {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω) (c : FiniteChartCode) (b : Fin c.blocks) (s : Ω × MosaicMarks) (r : ℕ) :
    ∃ r', pieceSet MosaicPiece.part x c b s r = P701.pieceSet x c b s r' := by
  cases h : refineCode r with
  | inl q => exact ⟨r, by unfold pieceSet P701.pieceSet; rw [h]; rfl⟩
  | inr q => exact ⟨r, by unfold pieceSet P701.pieceSet; rw [h]; rfl⟩

end CriticalFK.P1996
