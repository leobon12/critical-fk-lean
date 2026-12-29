import CriticalFK.ST1Geometry
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

noncomputable section
open Set Topology
open scoped Classical
namespace CriticalFK.ST1

/-- Standard great-circle distance under stereographic projection. -/
def rho (x y : Sphere) : ℝ :=
  let g := fun z : ℂ => Real.sqrt (1 + ‖z‖ ^ 2)
  2 * Real.arcsin (x.elim (y.elim 0 (fun w => 1 / g w))
    (fun z => y.elim (1 / g z) (fun w => ‖z - w‖ / (g z * g w))))

abbrev LoopCircle := AddCircle (1 : ℝ)
abbrev ParametrizedLoop := C(LoopCircle, Sphere)

/-- Both orientations of circle homeomorphisms are included. -/
def rawLoopDistance (η ζ : ParametrizedLoop) : ℝ :=
  sInf (Set.range fun h : LoopCircle ≃ₜ LoopCircle =>
    sSup (Set.range fun t => rho (η t) (ζ (h t))))

/-- Zero-distance quotient includes limiting reparametrizations, not only
exact changes of parametrization. -/
def Loop := Quot (fun η ζ : ParametrizedLoop => rawLoopDistance η ζ = 0)

def loopOf : ParametrizedLoop → Loop := Quot.mk _

def loopDistance (η ζ : Loop) : ℝ := rawLoopDistance (Quot.out η) (Quot.out ζ)

def loopDiameter (η : Loop) : ℝ :=
  sSup (Set.range fun p : LoopCircle × LoopCircle =>
    rho (Quot.out η p.1) (Quot.out η p.2))

instance loopTopology : TopologicalSpace Loop :=
  .generateFrom {U | ∃ η ε, 0 < ε ∧ U = {ζ | loopDistance η ζ < ε}}
instance loopMeasurable : MeasurableSpace Loop := borel Loop
instance loopBorel : BorelSpace Loop := ⟨rfl⟩

abbrev NonconstantLoop := {η : Loop // 0 < loopDiameter η}

/-- The target admits infinitely many small loops. Multiplicities are explicit.
Zero-diameter loops are excluded because epsilon-matchings do not detect them. -/
structure LoopCollection where
  multiplicity : NonconstantLoop → ℕ
  locallyFinite : ∀ ε : ℝ, 0 < ε →
    {η | ε < loopDiameter η.val ∧ multiplicity η ≠ 0}.Finite

def Occurrence (Γ : LoopCollection) :=
  {p : NonconstantLoop × ℕ // p.2 < Γ.multiplicity p.1}

def occurrenceLoop {Γ : LoopCollection} (i : Occurrence Γ) : Loop := i.val.1.val

/-- A bijection of subsets of occurrences, preserving repeated copies. -/
structure PartialMatching (Γ Δ : LoopCollection) where
  source : Set (Occurrence Γ)
  target : Set (Occurrence Δ)
  equiv : source ≃ target

def EpsilonMatching (ε : ℝ) (Γ Δ : LoopCollection) : Prop :=
  ∃ M : PartialMatching Γ Δ,
    (∀ i : M.source,
      loopDistance (occurrenceLoop i.val) (occurrenceLoop (M.equiv i).val) ≤ ε) ∧
    (∀ i, i ∉ M.source → loopDiameter (occurrenceLoop i) ≤ ε) ∧
    (∀ i, i ∉ M.target → loopDiameter (occurrenceLoop i) ≤ ε)

/-- A set is open exactly when every member has an epsilon-matching neighborhood
inside it. The generated topology is used with its Borel sigma algebra. -/
instance collectionTopology : TopologicalSpace LoopCollection :=
  .generateFrom {U | ∀ Γ ∈ U, ∃ ε > 0,
    ∀ Δ, EpsilonMatching ε Γ Δ → Δ ∈ U}
instance collectionMeasurable : MeasurableSpace LoopCollection := borel LoopCollection
instance collectionBorel : BorelSpace LoopCollection := ⟨rfl⟩

/-- The finite collection embeds into the common finite/infinite target. -/
def collectionOfMultiset (m : Multiset NonconstantLoop) : LoopCollection where
  multiplicity η := m.count η
  locallyFinite ε _ := by
    classical
    apply (m.toFinset.finite_toSet).subset
    intro η h
    simpa only [Finset.mem_coe, Multiset.mem_toFinset, Multiset.count_ne_zero] using h.2

end CriticalFK.ST1
