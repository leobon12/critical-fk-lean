import CriticalFK.P865Products
import CriticalFK.P596Kernels

/-! P596, plan for Lemma 7.20, products. The supply of charts is the named step `I01.FiniteChartCompilation`, for random
size and for exactly n edges. The protected sets are chosen clean: supplies and product argument are in
`P865Supply`, `P865Products` (`P596Product` and the supply of `P596Charts` have the old text, without `CleanAt`, and are not
used here). Two pieces for exactly n edges: `Gap2`, which follows from the compiler (`P1629.Gap2_of`), and `Gap3`. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P596
open I01

/-- Exactly n edges, pp.112-118 and p.126 ("leave at least one positive-size unexamined
nuisance terminal"): the same for `IsUnitPrimaryExtraction`, with a free piece, when the
buffers leave room. The sample must be clean (`CleanAt`). PROVED from the
compiler `I01.FiniteChartCompilation`, which covers exactly n edges: `P1629.Gap2_of`. -/
def Gap2 : Prop :=
  ∀ (n : ℕ → ℕ) (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω),
    IsUnitPrimaryExtraction n p → HasMosaicLimits p →
    ∀ (B : ℕ) (b : S12.PrivateBuffers B ST1.Sphere), b.Separated →
      (interior (reserveRegion b)).Nonempty →
        ∀ᵐ ω ∂p.law, CleanAt p b ω → P550.SupportedCharts p b ω fun c =>
          (c.Compilable ∧ P879.Absorbs c) ∧ c.HasReservoir

/-- Exactly n edges, pp.116-118: Lemma 7.11 for the codes of positive retained mass: the exact
lattice splits over the blocks and the retained coordinates are free. For random size these are
`I01.U7_11a` with `L7_11_split_of` and `I01.U7_11a_first` (P553: P553First needs no law; the atoms
of P553Plan are read on finite realizations of the code). The proofs use the law only for
"positive mass gives a realization at every large size". -/
def Gap3 : Prop :=
  ∀ (n : ℕ → ℕ) (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω),
    IsUnitPrimaryExtraction n p → HasMosaicLimits p →
    ∀ (B : ℕ) (b : S12.PrivateBuffers B ST1.Sphere), b.Separated →
      ∀ h, compiledChartLaw p b h ≠ 0 →
        F07.SplitImage (compiledProgram (chartIndex h).1).compile.M ∧
        ∀ (a : Fin (chartIndex h).1.blocks)
          (z : F07.IntVec (firstPositions (chartIndex h).1 a).length),
          ∃ y : F07.IntVec (chartIndex h).1.key.schema.first.length,
            (LinearMap.funLeft ℤ ℤ (fun i => (firstPositions (chartIndex h).1 a)[i]))
              ((compiledProgram (chartIndex h).1).compile.M y a) = z

/-- Lemma 7.20, products, pp.127-128. -/
theorem L7_20_product_actual_plan (g1 : CriticalFK.I01.FiniteChartCompilation) (g2 : Gap2) (g3 : Gap3)
    (h1 : CriticalFK.I01.ChartsFromInput) (h2 : CriticalFK.I01.E7_2_embedded_actual)
    (h3 : CriticalFK.I01.L7_20_readout_actual) (h4 : CriticalFK.I01.SurfaceBlockExtractionExists)
    (h5 : CriticalFK.I01.U7_11a) (h6 : CriticalFK.I01.U7_11a_first) :
    CriticalFK.I01.L7_20_product_actual := by
  refine P865.Products.product_of_supply h1 h2 h3 h4 fun κ Ω _ x hx => ?_
  cases κ with
  | free => exact P865.Products.supply_free g1 h5 h6 x hx
  | unit n => exact P865.Products.supply_unit g2 g3 n x hx

#print axioms L7_20_product_actual_plan
end CriticalFK.P596
