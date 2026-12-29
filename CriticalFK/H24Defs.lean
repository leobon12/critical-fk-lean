import CriticalFK.P1868Use

/-! H24: **`K13.Knows` only for connected O**, and the texts which use it.

`S10.localField O` is a field modulo ONE integer multiple of the period for all of O. If U has two components, the difference of the heights of J' between
them is a sum of fresh coins of the loops which separate them, and their number is not bounded given both fields on U. So no pool leaves finitely many classes:
the old `K13.Knows` was satisfied by no pool there, and `K13.Gap5`, `P1868.PatchPools` were false. A connected O inside U lies in one component of U; there
`P1895.Gap3'_of` gives finitely many fields (`H24.signed_components`). Nothing in the frozen `I01.P7_23_actual` compares heights of two components.

-/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.H24
open I01
open K13 (Input Data IsExploration jointInput IsJointPools averaged SameLocal)
open P598 (ForSurfaces Inside FinitelyMany localOf onField SameClass Rings Passages Ends)

section Pools
variable {Ω : Type} [MeasurableSpace Ω]

/-- **`K13.Knows`, corrected (now the installed text)**: given both fields on U and the pool, the copies of the exploration fall into finitely many classes with the same data in V,
seen from O, for every CONNECTED O inside U and every V inside O. -/
def Knows (x : RawSurfaceData Ω) (q : Kernel Input Data) (U : Window) (κ : Kernel (FieldInput × Data) Seeds) : Prop :=
  ∀ [IsFiniteMeasure (jointInput x q ⊗ₘ κ)],
  let a : (FieldInput × Data) × Seeds → S15.LocalPair U × Seeds := fun r => (P599.localData .marks U r.1.1,r.2)
  ∀ᵐ l ∂(jointInput x q ⊗ₘ κ).map a, ∀ᵐ ω ∂P598.copies (P598.exterior (jointInput x q ⊗ₘ κ) a l),
    ∀ V O : Window, Inside V O → Inside O U → IsPreconnected (O : Set ℂ) →
      ∃ (m : ℕ) (c : ℕ → Fin m), ∀ s t, c s = c t → SameLocal V O (ω s).2 (ω t).2

end Pools

/-- `K13.FiniteClasses` with the corrected `Knows`. -/
def FiniteClasses (R : ReadChart → Set ℂ → Set (Input × Input)) : Prop :=
  ForSurfaces fun _ _ x _ g => ∀ q, IsExploration q (inputLaw x) →
    ∀ U : Window, LeavesRoom U → ∀ κ, IsJointPools x q seedsLaw κ → Knows x q U κ →
    ∀ W : Window, Inside W U → ∀ [IsFiniteMeasure (fieldInputLaw g x ⊗ₘ averaged q κ)],
      FinitelyMany (fieldInputLaw g x ⊗ₘ averaged q κ) (localOf g U) (onField (SameClass (R g (points W))))

/-- `K13.Gap5` / `P1868.PatchPools` (P1550) with the corrected `Knows`. How to prove it: fix O connected inside U i; it lies in one component C of U i, and C is connected and
leaves room. The directions of the loops in U i are shown by the pool, so those in C are. Apply `P1895.Gap3'_of` (now `P1868.Gap3`) to the window C and the pool
"both fields on U i, and the pool of the patch" (a standard Borel space): finitely many J' on O. The rest is the idea of `K13.Gap5`, always for one component. -/
def PatchPools : Prop := ForSurfaces fun _ _ x _ _ => ∀ q, IsExploration q (inputLaw x) → P1868.IsTidy q (inputLaw x) →
  ∀ (n : ℕ) (K : Fin n → Set ℂ) (U : Fin n → Window), IsPatches K U →
    ∃ κ : Kernel (FieldInput × Data) (Fin n → Seeds),
      IsJointPools x q (Measure.pi fun _ => seedsLaw) κ ∧ ∀ i, Knows x q (U i) (κ.map fun p => p i)

/-- `K13.Gap6`. The idea of `P598.Gap6` for each of the finitely many components of U which meet the closure of W (`H24.split`). A loop which meets two of them
leaves both: its trace in W is a tuple of traces, each from a finite list. So the classes are divided once more, by the finite set of these tuples. -/
def Gap6 : Prop := FiniteClasses Rings
/-- `K13.Gap7`. The trunk of a passage is connected, so it lies in one component. Only `KidMatch` looks at other components: the trace in W of a child which leaves the component. A
type of passages has finitely many such children (they are large), and each trace is from a finite list: divide the classes once more. Targets of the caller in another component are
exterior targets for this one. -/
def Gap7 : Prop := FiniteClasses Passages
/-- `K13.Gap8`. The remaining cell is connected, so it lies in one component, with its rim, its labels and all callers below it. Nothing new. -/
def Gap8 : Prop := FiniteClasses Ends

end CriticalFK.H24
