import CriticalFK.P1830Plan
import CriticalFK.P1832Plan
import CriticalFK.P1823Defs

/-! P1869. Objects for `P1830.Gap9`, with the clause of K13 as a hypothesis: the central loop of a stage and of the
limit, the places of the targets of the blue root, and the law of a point on the central loop which is uniform by length. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P1869
open I01 P704 K13 P1830

/-- **`P1830.Gap9` with the clause of K13**, as in the pieces of P1832. -/
def Repaired : Prop :=
  ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface κ x → MarksNear x → HasExploration (inputLaw x) →
    ∀ q : Label × ST3.Loop → ℝ, Measurable q → (∀ p, 0 ≤ q p) → (∀ᵐ ω ∂x.primary.law, IsChance (P704.label .marks x ω) q) →
      (Along x fun r ω => ChancesTo (x.primary.scale ∘ r) (fun j => bare x (r j) ω) (P704.label .marks x ω) q) →
      ∃ m : Kernel (Label × ST3.Loop) ST1.Sphere, IsMarkovKernel m ∧
        Along x fun r ω => LinksTo (fun j => bare x (r j) ω) (P704.label .marks x ω) q m

section
variable {Ω : Type} [MeasurableSpace Ω]

/-- The central loop of stage j. -/
def centralAt (x : RawSurfaceData Ω) (j : ℕ) (ω : Ω) : Loops (bare x j ω) :=
  loopThrough (bare x j ω) (x.primary.finite j ω).2.2

/-- The central loop of the limit, in the chart `marks`. -/
def centralLimit (x : RawSurfaceData Ω) (ω : Ω) : ST3.Loop := (x.sphere ω).2.1.map (frame (x.sphere ω).1)

/-- The edge of the target n of the blue root at stage j, placed on the limit sphere, in the chart `marks`. -/
def spotAt (x : RawSurfaceData Ω) (j : ℕ) (ω : Ω) (n : ℕ) : Set Sph :=
  frame (x.sphere ω).1 '' (x.primary.placement ω j '' P1823.listEdge (x.primary.finite j ω) [] n)

/-- The sample together with an exploration of its input (E is a measurable version of the input). -/
def drawn (x : RawSurfaceData Ω) (q : Kernel Input Data) {E : Ω → Input} (hE : Measurable E) : Measure (Ω × Data) :=
  x.primary.law ⊗ₘ q.comap E hE
end

/-- The target n of the blue root, on the sphere. -/
def targetPoint (D : Data) (n : ℕ) : Sph :=
  (quantum D.1 (rootCaller D.1 true)).embed (target D.1 (rootCaller D.1 true) n)

/-- A point of the central loop which is uniform by the length of its blue side: the law of the root point in `K13.freshLaw`. -/
def rootSpread (D : Data) : Measure Sph :=
  (S11.seedLaw 0 (rim D.1 (rootCaller D.1 true))).map (quantum D.1 (rootCaller D.1 true)).embed

/-- A statement about all explorations of all surfaces. -/
def ForDrawn (Q : ∀ (Ω : Type) [MeasurableSpace Ω], RawSurfaceData Ω → Measure (Ω × Data) → Prop) : Prop :=
  P1832.ForSurfaces fun Ω _ x => ∀ (q : Kernel Input Data), IsExploration q (inputLaw x) → ∀ (E : Ω → Input) (hE : Measurable E),
    surfaceInput x =ᵐ[x.primary.law] E → Q Ω x (drawn x q hE)

end CriticalFK.P1869
