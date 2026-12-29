import CriticalFK.P537Plan

/-! P874: `P537.Gap3` is not provable (false):
`IsMarkedPrimaryExtraction` controls the cell of each FIXED address only, so a
placement may blow up one point of the trace of the root. Here are the two
missing clauses of the extraction contract and the repaired gap. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P874
open I01

/-- Every nonempty open set contains the whole closed cell of an address, with
positive perimeter and positive finite area. -/
def PrimaryCellsFill {Ω : Type} [MeasurableSpace Ω] (x : PrimaryData Ω) : Prop :=
  ∀ᵐ ω ∂x.law, ∀ U : Set ST1.Sphere, IsOpen U → U.Nonempty →
    ∃ a, (∃ v, (x.limit ω).tree a = .inr v) ∧ closure ((x.limit ω).cell a) ⊆ U ∧
      0 < (x.limit ω).perimeter a ∧ 0 < (x.limit ω).area a ∧ (x.limit ω).area a < ⊤

/-- The step which detaches a fixed child of the limit tree is found by ONE
request (kind, cutoff, rank), from some size on. Address `[0]` is the red root,
not a child. The survivor at the end of a route is excluded by this clause. -/
def PrimaryRequests {Ω : Type} [MeasurableSpace Ω] (x : PrimaryData Ω) : Prop :=
  ∀ᵐ ω ∂x.law, ∀ (a : S12.Address) (i : ℕ), a ++ [i] ≠ [0] →
    (∃ v, (x.limit ω).tree (a ++ [i]) = .inr v) →
    ∃ (face : Bool) (ε : ℚ) (rank : ℕ), 0 < ε ∧ ∀ᶠ j in atTop,
      ∃ s e c, requestJump (x.finite j ω) a (x.scale j) ε face rank = some (s, e) ∧
        0 < s ∧ finiteCaller (x.finite j ω) a = some c ∧
        finiteCaller (x.finite j ω) (a ++ [i]) =
          some (detachedCaller (x.finite j ω).2.1 c e)

/-- `PrimaryRequests` with the jump found in both units: in units of `P`, as the
requests of a mosaic, and in units of the blue perimeter, as the chronological
names of `mosaicCaller`. At one sample neither follows from the other: at a fixed
cutoff the two lists may differ in the jumps next to the cutoff. -/
def PrimaryRequestsBoth {Ω : Type} [MeasurableSpace Ω] (x : PrimaryData Ω) : Prop :=
  ∀ᵐ ω ∂x.law, ∀ (a : S12.Address) (i : ℕ), a ++ [i] ≠ [0] →
    (∃ v, (x.limit ω).tree (a ++ [i]) = .inr v) →
    ∃ (face : Bool) (ε ε' : ℚ) (rank rank' : ℕ), 0 < ε ∧ 0 < ε' ∧ ∀ᶠ j in atTop,
      ∃ s e c, requestJump (x.finite j ω) a (x.scale j) ε face rank = some (s, e) ∧
        requestJump (x.finite j ω) a (palmBlue (x.finite j ω)) ε' face rank' = some (s, e) ∧
        0 < s ∧ finiteCaller (x.finite j ω) a = some c ∧
        finiteCaller (x.finite j ω) (a ++ [i]) =
          some (detachedCaller (x.finite j ω).2.1 c e)

/-- `P537.Gap3` with the clause in both units. The other clauses are in the contract. -/
def Gap3_repaired : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω),
    IsMarkedPrimaryExtraction p → PrimaryRequestsBoth p → ∀ᵐ ω ∂p.law,
      ∀ U : Set ST1.Sphere, IsOpen U → U.Nonempty →
        P537.Supported p ω (fun h m => P537.Reserve p ω h m U)

end CriticalFK.P874
