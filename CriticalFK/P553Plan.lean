import CriticalFK.P553First
import CriticalFK.P553Atoms
import CriticalFK.P553Residues

/-! Remaining geometric obligations for P553, split by coordinate family and
by remote columns, local columns, and unbalanced affine accounting. -/
noncomputable section
open Set MeasureTheory Filter CriticalFK.F07
open scoped Classical BigOperators
namespace CriticalFK.P553

def coordinateFamily : S12.CoordinateKey → Fin 4
  | .outer _ => 0
  | .bridge _ => 1
  | .freshMark _ _ => 2
  | .sweepLeft _ | .sweepRight _ => 3

def CoordinateGeneration (family : Fin 4) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : I01.PrimaryData Ω)
    B (buffers : S12.PrivateBuffers B ST1.Sphere), buffers.Separated →
    I01.IsMarkedPrimaryExtraction p → ∃ β : ℕ → ℕ,
      ∀ k, ∀ᵐ _z ∂I01.compiledChartLaw p buffers k,
        ∀ i : Fin (I01.chartIndex k).1.key.schema.first.length,
          coordinateFamily ((I01.chartIndex k).1.key.schema.first[i]) = family →
          Pi.single i (1 : ℤ) ∈
            Submodule.span ℤ (boundedPatchVectors (I01.chartIndex k).1 β)

/-- Outer-chunk coordinate generation (paper p.117, first generator case).
Use paired-circle variations and integer elimination, allowing auxiliary
coordinates to cancel. Use `F07.triangular_unit_generators` in F07Generators.lean and
`I01.compiledRow_unique` to identify the resulting row changes.
The output bound must depend only on local complexity. -/
def Gap1 : Prop := CoordinateGeneration 0

/-- Bridge/loss coordinate generation (paper p.117, threshold case).
Construct variations straddling the loss threshold, then cancel their other
coordinates integrally. Use `I01.slotRowValue`, `I01.compiledRow_unique`, and
the triangular elimination in F07Generators.lean; do not assume Gap1. -/
def Gap2 : Prop := CoordinateGeneration 1

/-- Fresh-mark coordinate generation (paper p.117, marked-point case).
Vary the two sides of the fresh mark on its primitive circle and cancel
inherited coordinates. Use `I01.chartCoordinates`, `I01.compiledRow_unique`,
and F07Generators.lean. Distinct birth labels must be retained throughout. -/
def Gap3 : Prop := CoordinateGeneration 2

/-- Sweep-endpoint coordinate generation (paper p.117, exposed interval case).
Use newly exposed sweep intervals on the left and right and reverse the
counting order when necessary. Apply integer elimination from F07Generators.lean
and identify rows with `I01.compiledRow_unique`. Treat both endpoints together. -/
def Gap4 : Prop := CoordinateGeneration 3

/-- Remote discrepancy columns have zero local quotient class (paper p.118).
Count an atom on the inner side alone and cancel it by paired variations
outside this patch. Identify the column using `I01.compiledRow_unique` and
`S12.LocalProjection.column`. Prove this directly from counting, independently
of the other gaps. Only E7_1_actual is a shared admissible named input
for its two consumers, U7_11b and U7_12a. -/
def Gap5 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : I01.PrimaryData Ω)
    B (buffers : S12.PrivateBuffers B ST1.Sphere), buffers.Separated →
    I01.IsMarkedPrimaryExtraction p →
      ∀ k, ∀ᵐ _z ∂I01.compiledChartLaw p buffers k, ∀ b a,
        let π := (I01.compiledProgram (I01.chartIndex k).1).compile
        a ∉ π.localColumns b → π.column a b ∈ π.lattice b

/-- Local discrepancy columns have uniformly bounded representatives (p.118).
Use inner-side atom counting and cancellation away from the retained pieces.
Bound the remaining occurrences by local row and piece counts, not total
history length. Use `I01.compiledRow_unique` and `I01.FiniteChartCode.localChunks` in the
chart compiler; no splitting assumption is needed. Any named input must be
E7_1_actual, shared by U7_11b and U7_12a. -/
def Gap6 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : I01.PrimaryData Ω)
    B (buffers : S12.PrivateBuffers B ST1.Sphere), buffers.Separated →
    I01.IsMarkedPrimaryExtraction p → ∃ β : ℕ → ℕ,
      ∀ k, ∀ᵐ _z ∂I01.compiledChartLaw p buffers k, ∀ b a,
        let π := (I01.compiledProgram (I01.chartIndex k).1).compile
        a ∈ π.localColumns b → ∃ v ∈ intBox ((I01.chartIndex k).1.dim b)
          (β (π.complexity b)), π.column a b - v ∈ π.lattice b

/-- Unbalanced unit-slot accounting (paper pp.118--119).
Give weight one to the distinguished convention slots and zero elsewhere.
Use the exact row identity `I01.compiledProgram_exact` to bound the resulting
readings and the total absolute LOCAL discrepancy. Remote discrepancies need
no bound. `P553.reduce_origin` supplies the later balancing. -/
def Gap7 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : I01.PrimaryData Ω)
    B (buffers : S12.PrivateBuffers B ST1.Sphere), buffers.Separated →
    I01.IsMarkedPrimaryExtraction p → ∃ β : ℕ → ℕ,
      ∀ k, ∀ᵐ _z ∂I01.compiledChartLaw p buffers k, ∀ b,
        let π := (I01.compiledProgram (I01.chartIndex k).1).compile
        ∃ y δ, (∑ a ∈ π.localColumns b, |δ a|) ≤ (β (π.complexity b) : ℤ) ∧
          π.M y b + π.C δ b + π.c b ∈
            intBox ((I01.chartIndex k).1.dim b) (β (π.complexity b))

theorem U7_11a_plan (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) (h4 : Gap4) :
    I01.U7_11a := by
  intro Ω _ p B buffers hb hp
  obtain ⟨β1, h1⟩ := h1 Ω p B buffers hb hp
  obtain ⟨β2, h2⟩ := h2 Ω p B buffers hb hp
  obtain ⟨β3, h3⟩ := h3 Ω p B buffers hb hp
  obtain ⟨β4, h4⟩ := h4 Ω p B buffers hb hp
  let β := fun n => β1 n + β2 n + β3 n + β4 n
  apply atoms_of_unit_membership p buffers β
  intro k
  filter_upwards [h1 k, h2 k, h3 k, h4 k] with z hz1 hz2 hz3 hz4
  intro i
  have hmono {γ : ℕ → ℕ} (hγ : ∀ n, γ n ≤ β n)
      (hi : Pi.single i (1 : ℤ) ∈
        Submodule.span ℤ (boundedPatchVectors (I01.chartIndex k).1 γ)) :
      Pi.single i (1 : ℤ) ∈
        Submodule.span ℤ (boundedPatchVectors (I01.chartIndex k).1 β) :=
    Submodule.span_mono (boundedPatchVectors_mono _ hγ) hi
  cases he : (I01.chartIndex k).1.key.schema.first[i] with
  | outer j => exact hmono (fun n => by dsimp [β]; omega) (hz1 i (by simp [he, coordinateFamily]))
  | bridge j => exact hmono (fun n => by dsimp [β]; omega) (hz2 i (by simp [he, coordinateFamily]))
  | freshMark j m => exact hmono (fun n => by dsimp [β]; omega) (hz3 i (by simp [he, coordinateFamily]))
  | sweepLeft j => exact hmono (fun n => by dsimp [β]; omega) (hz4 i (by simp [he, coordinateFamily]))
  | sweepRight j => exact hmono (fun n => by dsimp [β]; omega) (hz4 i (by simp [he, coordinateFamily]))

theorem U7_11b_plan (h5 : Gap5) (h6 : Gap6) : I01.U7_11b := by
  intro Ω _ p B buffers A hb hp
  obtain ⟨β, hβ⟩ := h6 Ω p B buffers hb hp
  refine ⟨β, fun k => ?_⟩
  filter_upwards [h5 Ω p B buffers hb hp k, hβ k] with z hz5 hz6
  exact fun b a => ⟨hz5 b a, hz6 b a⟩

theorem U7_12a_plan (h5 : Gap5) (h6 : Gap6) (h7 : Gap7) : I01.U7_12a := by
  intro Ω _ p B buffers hb hp
  obtain ⟨R, hR⟩ := h6 Ω p B buffers hb hp
  obtain ⟨T, hT⟩ := h7 Ω p B buffers hb hp
  apply slots_of_bounded_origin p buffers (fun n => T n + T n * R n)
  intro k
  filter_upwards [h5 Ω p B buffers hb hp k, hR k, hT k] with z hz5 hzR hzT
  intro b
  obtain ⟨y, δ, hδ, hy⟩ := hzT b
  exact reduce_origin _ b _ _ (fun a => ⟨hz5 b a, hzR b a⟩) y δ hδ hy

#print axioms U7_11a_plan
#print axioms U7_11b_plan
#print axioms U7_12a_plan

end CriticalFK.P553
