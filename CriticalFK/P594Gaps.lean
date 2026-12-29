import CriticalFK.P594Defs

/-! P594: the pieces from which the repaired P7.19 and `UnitReaders` follow. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P594
open I01

/-- Holes, outside readings and all block readings are Borel on the raw sample. -/
def HoleBorel : Prop :=
  ∀ (c : FiniteChartCode) (bound : ℕ) (P : ℝ) (r : ∀ b, LocalReading c b), 1 < P →
    (∀ b, Measurable (r b)) → ∀ l, MeasurableSet (rawChart c bound P) ∧
      MeasurableSet {w | IsHole c P l w} ∧ Measurable (outRead c P r l) ∧ Measurable (diskSize l) ∧
      Measurable fun w : PalmSample × MosaicMarks =>
        ((finitePrimary w.1 P (pairAreaUnit P),fun b => actualBlockPair c b w.1 P w.2 (r b),
          finiteChartCut c w.1 P w.2) : BlockJoint c)

/-- One hole of the finite map of random size (S03.L3_2 along the address l): given
everything outside, the number of triangles inside has the critical law of its perimeter.
The volumes are nested. -/
def FreshHole : Prop :=
  (∀ (a : S12.Address) (x : PalmSample), diskSize a x ≤ sphereSize x) ∧
  ∀ (c : FiniteChartCode) (bound : ℕ) (P : ℝ) (r : ∀ b, LocalReading c b), 1 < P →
    (∀ b, Measurable (r b)) → ∀ l,
    (∀ w ∈ holeEvent c bound P l, ∀ a, Above a l → diskSize l w.1 ≤ diskSize a w.1) ∧
    ∀ f : OutRead c → ℕ → ℝ≥0∞, (∀ v, Measurable fun o => f o v) →
      ∫⁻ w in holeEvent c bound P l, f (outRead c P r l w) (diskSize l w.1)
          ∂(pairLaw P).prod mosaicMarkLaw =
        ∫⁻ w in holeEvent c bound P l, ∑' v : ℕ, f (outRead c P r l w) v *
          S03.volumeLaw (diskPerimeter l w.1) {(v : ℤ)} ∂(pairLaw P).prod mosaicMarkLaw

/-- The finite holes and perimeters settle at almost every sample; the limiting set of
holes is read from the tree, the places and the marks, and also from (T, axes). -/
def HoleLimits : Prop :=
  ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω) (T : CostUnits)
    (F : LocalReaders) (L : BlockLimits Ω), IsSurfaceBlocks κ x T F L →
    ∀ c : FiniteChartCode, c.Separable → NoOverlap c → ∀ l,
      ∃ (A : Set PrimaryReading) (B : Set ChartInput), MeasurableSet A ∧ MeasurableSet B ∧
        ∀ᵐ z ∂allChartMeasure x.primary c,
          Tendsto (fun j => (diskPerimeter l (x.primary.finite j z.1) : ℝ) / x.primary.scale j) atTop
            (𝓝 ((x.primary.limit z.1).perimeter l)) ∧
          (0 < (x.primary.limit z.1).perimeter l →
            (∀ᶠ j in atTop, (IsHole c (x.primary.scale j) l (x.primary.finite j z.1,z.2) ↔
              primaryReading x.primary z ∈ A)) ∧
            (primaryReading x.primary z ∈ A ↔ ((x.primary.limit z.1).tree,(L.cut c z).1) ∈ B))

/-- A chart which leaves a sweep or a terminal has holes below every finite set of
addresses, in the map with exactly n edges. -/
def HoleExists : Prop :=
  ∀ (n : ℕ → ℕ) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω) (T : CostUnits)
    (F : LocalReaders) (L : BlockLimits Ω), IsSurfaceBlocks (.unit n) x T F L →
    ∀ c : FiniteChartCode, c.Separable → NoOverlap c → HasReservoir c →
      ∀ᵐ z ∂allChartMeasure x.primary c, ∀ E : Finset S12.Address,
        ∃ l, (∀ e ∈ E, ¬ l <+: e) ∧ 0 < (x.primary.limit z.1).perimeter l ∧
          ∀ᶠ j in atTop, IsHole c (x.primary.scale j) l (x.primary.finite j z.1,z.2)

/-- Sizes: the map of random size at the scale of n edges has n edges with probability
at least of order 1/n; its limiting area is the sum of the areas of the two central disks. -/
def SizeLimits : Prop :=
  (∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ᶠ n : ℕ in atTop,
    1 ≤ C * ((n + 1 : ℕ) : ℝ≥0∞) * pairLaw (unitScale n) {w | w.1 = n}) ∧
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsRawChartExtraction x →
    ∀ᵐ ω ∂x.primary.law, ENNReal.ofReal (Real.exp (2 * x.height ω)) =
      (x.primary.limit ω).area [] + (x.primary.limit ω).area [0]

/-- S_b and the continuations of block b, for the maps with n edges, by the same maps. -/
def PairBlockReaders : Prop :=
  ∀ (n : ℕ → ℕ) (Ω Ω' : Type) [MeasurableSpace Ω] [MeasurableSpace Ω'] (x : RawSurfaceData Ω)
    (y : RawSurfaceData Ω') (T T' : CostUnits) (F : LocalReaders) (L : BlockLimits Ω)
    (N : BlockLimits Ω'), IsSurfaceBlocks .free x T F L → IsSurfaceBlocks (.unit n) y T' F N →
    x.primary.scale = y.primary.scale → ∀ c : FiniteChartCode, c.Separable → ∀ b : Fin c.blocks,
      Measurable (scaleParameter c b) ∧ ∃ g : BlockPayload × (ℕ → EntryMode) → TreeArray,
        Measurable g ∧
        (∀ᵐ z ∂allChartMeasure x.primary c, (L.actual c b z).1 = scaleParameter c b (L.cut c z).1 ∧
          g ((L.actual c b z).2,(L.cut c z).2.1 (some b)) = (L.cut c z).2.2 (some b)) ∧
        (c.HasReservoir → ∀ᵐ z ∂allChartMeasure y.primary c, (N.actual c b z).1 = scaleParameter c b (N.cut c z).1 ∧
          g ((N.actual c b z).2,(N.cut c z).2.1 (some b)) = (N.cut c z).2.2 (some b))

/-- One Borel map rebuilds (T, axes) from the outside data and the blocks, for both. -/
def PairReconstruct : Prop :=
  ∀ (n : ℕ → ℕ) (Ω Ω' : Type) [MeasurableSpace Ω] [MeasurableSpace Ω'] (x : RawSurfaceData Ω)
    (y : RawSurfaceData Ω') (T T' : CostUnits) (F : LocalReaders) (L : BlockLimits Ω)
    (N : BlockLimits Ω'), IsSurfaceBlocks .free x T F L → IsSurfaceBlocks (.unit n) y T' F N →
    x.primary.scale = y.primary.scale → ∀ c : FiniteChartCode, c.Separable →
      ∃ g : OutsideData × (Fin c.blocks → TreeArray) → ChartInput, Measurable g ∧
        (∀ᵐ z ∂allChartMeasure x.primary c,
          g (outsideOf c (L.cut c z),fun b => (L.cut c z).2.2 (some b)) =
            ((x.primary.limit z.1).tree,(L.cut c z).1)) ∧
        ∀ᵐ z ∂allChartMeasure y.primary c,
          g (outsideOf c (N.cut c z),fun b => (N.cut c z).2.2 (some b)) =
            ((y.primary.limit z.1).tree,(N.cut c z).1)

/-- One Borel map reads the outside data and the blocks from (T, axes), for both. -/
def PairRead : Prop :=
  ∀ (n : ℕ → ℕ) (Ω Ω' : Type) [MeasurableSpace Ω] [MeasurableSpace Ω'] (x : RawSurfaceData Ω)
    (y : RawSurfaceData Ω') (T T' : CostUnits) (F : LocalReaders) (L : BlockLimits Ω)
    (N : BlockLimits Ω'), IsSurfaceBlocks .free x T F L → IsSurfaceBlocks (.unit n) y T' F N →
    x.primary.scale = y.primary.scale → ∀ c : FiniteChartCode, c.Separable →
      ∃ g : ChartInput → OutsideData × (Fin c.blocks → TreeArray), Measurable g ∧
        (∀ᵐ z ∂allChartMeasure x.primary c, g ((x.primary.limit z.1).tree,(L.cut c z).1) =
          (outsideOf c (L.cut c z),fun b => (L.cut c z).2.2 (some b))) ∧
        ∀ᵐ z ∂allChartMeasure y.primary c, g ((y.primary.limit z.1).tree,(N.cut c z).1) =
          (outsideOf c (N.cut c z),fun b => (N.cut c z).2.2 (some b))

/-- The readers exist, from the three separate maps. -/
theorem UnitReaders_of_pairs (h1 : PairBlockReaders) (h2 : PairReconstruct) (h3 : PairRead) :
    UnitReaders := by
  intro n Ω Ω' _ _ x y T T' F L N hx hy hs
  have a1 : ∀ (c : FiniteChartCode) (b : Fin c.blocks),
      ∃ g : BlockPayload × (ℕ → EntryMode) → TreeArray, c.Separable → _ := fun c b => by
    by_cases hc : c.Separable
    · obtain ⟨hm, g, hg⟩ := h1 n Ω Ω' x y T T' F L N hx hy hs c hc b
      exact ⟨g, fun _ => And.intro hm hg⟩
    · exact ⟨fun _ _ => S12.emptyPrimary, fun h => absurd h hc⟩
  have a2 : ∀ c : FiniteChartCode, ∃ g : OutsideData × (Fin c.blocks → TreeArray) → ChartInput,
      c.Separable → _ := fun c => by
    by_cases hc : c.Separable
    · obtain ⟨g, hg⟩ := h2 n Ω Ω' x y T T' F L N hx hy hs c hc
      exact ⟨g, fun _ => hg⟩
    · exact ⟨fun v => (S12.emptyPrimary, v.1.1), fun h => absurd h hc⟩
  have a3 : ∀ c : FiniteChartCode, ∃ g : ChartInput → OutsideData × (Fin c.blocks → TreeArray),
      c.Separable → _ := fun c => by
    by_cases hc : c.Separable
    · obtain ⟨g, hg⟩ := h3 n Ω Ω' x y T T' F L N hx hy hs c hc
      exact ⟨g, fun _ => hg⟩
    · exact ⟨fun v => ((v.2, fun _ _ => freshMode, fun _ => freshMode,
        fun _ => S12.emptyPrimary), fun _ _ => S12.emptyPrimary), fun h => absurd h hc⟩
  choose g hg using a1
  choose f hf using a2
  choose q hq using a3
  refine ⟨⟨g, f, q⟩, fun c hc => ⟨fun b => (hg c b hc).1, fun b => (hg c b hc).2.1, (hf c hc).1,
    (hq c hc).1, fun k => ?_⟩, fun c hc hr => ⟨fun b => (hg c b hc).1, fun b => (hg c b hc).2.1,
    (hf c hc).1, (hq c hc).1, fun k => ?_⟩⟩
  · filter_upwards [ae_all_iff.2 fun b => (ae_allCharts _ c _).1 (hg c b hc).2.2.1 k,
      (ae_allCharts _ c _).1 (hf c hc).2.1 k, (ae_allCharts _ c _).1 (hq c hc).2.1 k] with z z1 z2 z3
    exact ⟨fun b => (z1 b).1, fun b => (z1 b).2, z2, z3⟩
  · filter_upwards [ae_all_iff.2 fun b => (ae_allCharts _ c _).1 ((hg c b hc).2.2.2 hr) k,
      (ae_allCharts _ c _).1 (hf c hc).2.2 k, (ae_allCharts _ c _).1 (hq c hc).2.2 k] with z z1 z2 z3
    exact ⟨fun b => (z1 b).1, fun b => (z1 b).2, z2, z3⟩

end CriticalFK.P594
