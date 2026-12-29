import CriticalFK.S09DefsPlacements

/-! General comparison presentation used when the upstream recursive
inverse assembly has no canonical global projection. It is data only.
The common compact sphere is the filled auxiliary contour sphere, NOT a
claim that the quantum surface is determined by its paths. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical
namespace CriticalFK.S09

structure ComparisonPresentation (x : ℕ → FiniteSample) where
  quotient : C(ST3.Sphere, ST3.Sphere)
  source : ∀ n, C(ST3.Sphere, Source (x n))
  data : ComparisonData (fun n => Source (x n)) ST3.Sphere
  localPairs : ℕ → List ℕ → Set (ST3.Sphere × ST3.Sphere)

def presentationAssignments {x : ℕ → FiniteSample}
    (p : ComparisonPresentation x) (n : ℕ) (a : Source (x n)) : Set ST3.Sphere :=
  {z | ∃ u, p.source n u = a ∧ p.quotient u = z}

/-- A total choice of continuous approximations to the compact quotient.
Existence of such approximations is U5.16b, not a field of the presentation. -/
def comparisonMaps {x : ℕ → FiniteSample} (p : ComparisonPresentation x) :
    ∀ n, Source (x n) → ST3.Sphere :=
  if h : ∃ G : ∀ n, Source (x n) → ST3.Sphere,
    (∀ n, Continuous (G n)) ∧
      F06.UniformlyNear (fun n u => G n (p.source n u)) (fun _ u => p.quotient u)
  then h.choose else fun _ _ => OnePoint.infty

def LiftedFlagPairs {x : ℕ → FiniteSample} (p : ComparisonPresentation x)
    (n : ℕ) (z w : ST3.Sphere) : Prop :=
  ∃ f : ℕ, p.source n z ∈ p.data.flags n f ∧ p.source n w ∈ p.data.flags n f

example {x : ℕ → FiniteSample} (p : ComparisonPresentation x) (n : ℕ) (u : ST3.Sphere) :
    p.quotient u ∈ presentationAssignments p n (p.source n u) := ⟨u, rfl, rfl⟩

example {x : ℕ → FiniteSample} (p : ComparisonPresentation x)
    (h : ¬ ∃ G : ∀ n, Source (x n) → ST3.Sphere,
      (∀ n, Continuous (G n)) ∧
      F06.UniformlyNear (fun n u => G n (p.source n u)) (fun _ u => p.quotient u)) :
    comparisonMaps p = fun _ _ => OnePoint.infty := by simp [comparisonMaps, h]

end CriticalFK.S09
