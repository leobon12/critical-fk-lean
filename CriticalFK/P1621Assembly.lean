import CriticalFK.P1621Pairs

/-! P1621: `PairReaders` from the readings of one chart. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P1621
open I01 P701
open P591 (uncovered)

/-- Charts which are used: separable, with a reservoir. -/
def Used (c : FiniteChartCode) : Prop := c.Separable ∧ c.HasReservoir

def PairAxes : Prop := ∀ c, Used c → ReadBy Alike (axesReading c)
def PairEvents : Prop := ∀ c, Used c → ReadBy Alike (eventReading c)
def PairCells : Prop := ∀ c, Used c → ∀ (b : Fin c.blocks) (i : ℕ) (a : S12.Address),
  ReadBy Alike (placeReading c fun x P m => refinedCell c b x P m (.inl (i,a)))
def PairParts : Prop := ∀ c, Used c → ∀ (b : Fin c.blocks) (k : ℕ) (s t : ℚ),
  ReadBy Alike (placeReading c fun x P m => refinedCell c b x P m (.inr (k,s,t)))
def PairOutside : Prop := ∀ c, Used c → ∀ b : Fin c.blocks, ReadBy Alike (placeReading c fun x P m => uncovered c b x P m)

def PairPieces : Prop := ∀ c, Used c → ∀ i : ℕ, ReadBy Alike (placeReading c fun x P m => P591.pieceRegion c i x P m)

/-- **Readers for two surfaces from the readings of single charts.** `hC` is used for the law of the height only. -/
theorem pairReaders_of (hC : S02.CLE4SphereLaw) (h1 : PairAxes) (h2 : PairRest) (h3 : PairEvents) (h4 : PairCells)
    (h5 : PairParts) (h6 : PairOutside) (h7 : PairPieces) : PairReaders := by
  intro κ κ' Ω Ω' _ _ x y T T' F F' L N hx hy
  have key : ∀ c, ∃ (S : Set ChartView) (C : ChartView → ChartCut c)
      (W : Fin c.blocks → ChartView → ℕ → ℕ → Bool) (D : Fin c.blocks → Set ℂ → Set ChartView),
      (MeasurableSet S ∧ Measurable C ∧ ∀ b, Measurable (W b) ∧ ∀ K, IsCompact K → MeasurableSet (D b K)) ∧
      (Used c → ((∀ᵐ s ∂x.primary.law.prod mosaicMarkLaw,
          s ∈ (⋃ bound, stableChartEvent x.primary c bound) ↔ chartView x s ∈ S) ∧
        ∀ᵐ s ∂allChartMeasure x.primary c, L.cut c s = C (chartView x s) ∧
          ∀ b, blockPlaces .marks x c b s = W b (chartView x s) ∧
            ∀ K : Set ℂ, IsCompact K → (BlockProtects .marks x c b K s ↔ chartView x s ∈ D b K)) ∧
      (∀ᵐ s ∂y.primary.law.prod mosaicMarkLaw,
          s ∈ (⋃ bound, stableChartEvent y.primary c bound) ↔ chartView y s ∈ S) ∧
        ∀ᵐ s ∂allChartMeasure y.primary c, N.cut c s = C (chartView y s) ∧
          ∀ b, blockPlaces .marks y c b s = W b (chartView y s) ∧
            ∀ K : Set ℂ, IsCompact K → (BlockProtects .marks y c b K s ↔ chartView y s ∈ D b K)) := fun c => by
    by_cases hc : Used c
    · obtain ⟨S,C,W,D,hB,hR⟩ := pair_chart hC h2 hc.1 (h1 c hc) (h3 c hc) (fun b r => by
        rcases refineCode r with ⟨i,a⟩ | ⟨k,s,t⟩
        · exact h4 c hc b i a
        · exact h5 c hc b k s t) (h6 c hc) (h7 c hc) hx hy
      exact ⟨S,C,W,D,hB,fun _ => hR⟩
    · exact ⟨∅,fun _ => Classical.choice (cut_nonempty c),fun _ _ _ _ => false,fun _ _ => ∅,
        ⟨.empty,measurable_const,fun _ => ⟨measurable_const,fun _ _ => .empty⟩⟩,fun h => (hc h).elim⟩
  choose S C W D hB hR using key
  exact ⟨⟨S,C,W,D⟩,hB,fun c hc hr => (hR c ⟨hc,hr⟩).1,fun c hc hr => (hR c ⟨hc,hr⟩).2⟩

end CriticalFK.P1621
