import CriticalFK.P1823Close
import CriticalFK.P2046Read
import CriticalFK.P1472Plan

/-! P2047: the places of a part of a piece between two rational fractions are read from the marked input, for one surface and every separable
code (`P1823.Gap5_of` asks for a reservoir, which its proof does not use). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2047
open I01 P1856 P701 P1823
open P591 (placesOf)

variable {κ : SurfaceKind} {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω}

/-- One Borel shape for the part, for all surfaces of the kind κ. -/
theorem shared_shape (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (κ : SurfaceKind) {c : FiniteChartCode}
    (hc : c.Separable) (b : Fin c.blocks) (k : ℕ) (s t : ℚ) : P1472.SharedShape κ c b k s t := by
  by_cases h : ∃ r, pieceRequest c b k = some r ∧ isRing r = true
  · exact P1867.Gap2_of h1 h3 κ c hc b k s t h
  · exact P1866.Gap1_of h1 h3 (P1844.Gap3_of h1 h3) κ c hc b k s t fun r hr => by
      by_contra hn
      exact h ⟨r, hr, by simpa using hn⟩

theorem part_code (i : ℕ) (s t : ℚ) : refineCode (Encodable.encode (Sum.inr (i,s,t) : RefineCode)) = .inr (i,s,t) := by
  unfold refineCode; rw [Encodable.encodek]; rfl

/-- **Places in the chart g of a part between two fractions.** -/
theorem part_read (h : Base) (hx : IsSurface κ x) {c : FiniteChartCode} (hc : c.Separable) (b : Fin c.blocks) (g : ReadChart) (k : ℕ)
    (s t : ℚ) : ∃ W : SurfaceInput × MosaicMarks → ℕ → Bool, Measurable W ∧
      ∀ᵐ z ∂allChartMeasure x.primary c,
        P1856.blockPlaces g x c b z (Encodable.encode (Sum.inr (k,s,t) : RefineCode)) = W (markedInput x z) := by
  obtain ⟨h1, h3, h2, hC, h9⟩ := h
  obtain ⟨W, mW, hW⟩ := P1472.places_of_shape hC (P1842.Gap1_of hC h9) (P1843.Gap2_of h1 h3 h2 hC h9) (P1847.Gap6_of h1 h3)
    (P1848.Gap7_of h1 h3) (shared_shape h1 h3 κ hc b k s t)
  refine ⟨fun q => P591.gaugeRead g (q.1.2.1.1.1,W q), (P591.gaugeRead_measurable g).comp (Measurable.prodMk (by fun_prop) mW), ?_⟩
  filter_upwards [hW Ω x hx] with z hz
  have e1 : P1856.blockPlaces g x c b z (Encodable.encode (Sum.inr (k,s,t) : RefineCode)) =
      placesOf (spatialUpperLimit fun j => gaugePlacement g x z.1 j '' I01.refinedCell c b (x.primary.finite j z.1) (x.primary.scale j) z.2
        (.inr (k,s,t))) := by
    funext l; unfold P1856.blockPlaces placesOf; rw [part_code]
  rw [e1, P591.gaugePlacement_image, P591.gaugeRead_eq, ← hz]
  rfl

end CriticalFK.P2047
#print axioms CriticalFK.P2047.part_read
