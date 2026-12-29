import CriticalFK.K13P598
import CriticalFK.H24Defs

/-! P1548: repaired text of `P598.Gap3`. `P598.Alike` does not say where the root point ρ of the central loop is. The central ring is cut from ρ on
(`I01.MosaicTime.start`), so a block near ρ shows ρ, and two inputs which are alike but have different points ρ have block laws which are singular to each other.
New: the points S are inputs WITH their exploration, and two of them are compared only if the root points agree as soon as one of them lies in W (`Twins`); this clause stands in
`K13.SameLocal`, so `K13.Knows` pays for it. And the charts may be chosen (`PartReading`: Borel sets of good charts, not all of them), so that only codes in normal form have to be matched. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1548
open I01
open K13 (Data IsExploration jointInput)
open P598 (ForSurfaces Inside Alike Marked BlockData Good blockData fieldChartKernel below)

/-- Input with added field, and its exploration with root point. -/
abbrev Full := FieldInput × Data

/-- The root points agree if one of them lies in W. -/
def SameRoot (W : Window) (D D' : Data) : Prop := D.2 ∈ onSphere W ∨ D'.2 ∈ onSphere W → D.2 = D'.2

/-- `P598.Alike` with the root point. -/
def Twins (U W : Window) (r r' : Full) : Prop := Alike .marks U (points W) r.1 r'.1 ∧ SameRoot W r.2 r'.2

/-- G is a Borel set of good charts, and f reads their block data. (`P598.IsReading` asks that G contains ALL good charts.) -/
def PartReading {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω) (L : BlockLimits Ω) (K W : Set ℂ) (G : Set Marked) (f : Marked → BlockData) : Prop :=
  MeasurableSet G ∧ Measurable f ∧ ∀ q, ∀ᵐ z ∂x.primary.law.prod mosaicMarkLaw, (surfaceInput x z.1,(q,z.2)) ∈ G →
    Good .marks x K W q z ∧ f (surfaceInput x z.1,(q,z.2)) = blockData .marks x L q z

/-- **Repaired text of `P598.Gap3`** (it contains what `P598.Gap2` was used for: the chosen charts have positive mass). -/
def Gap3 : Prop := ForSurfaces fun _ _ x L _ => ∀ q, IsExploration q (inputLaw x) → ∀ (K : Set ℂ) (U W : Window), IsCompact K → K ⊆ points W → Inside W U →
  ∃ G f, PartReading x L K (points W) G f ∧ (∀ᵐ v ∂fieldInputLaw .marks x, fieldChartKernel G f v ≠ 0) ∧
    ∃ S : Set Full, (∀ᵐ r ∂jointInput x q, r ∈ S) ∧ ∀ r ∈ S, ∀ r' ∈ S, Twins U W r r' → (r.1,r'.1) ∈ below (fieldChartKernel G f).fst

end CriticalFK.P1548
