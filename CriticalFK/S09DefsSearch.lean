import CriticalFK.S09DefsPlacements

noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.S09

/-- Uniformly dense positive homeomorphisms in a fixed sphere chart.
This is a predicate, not a proof field required to construct the search. -/
def DensePositiveFamily (H : ℕ → ST3.Sphere ≃ₜ ST3.Sphere) : Prop :=
  (∀ k, ContinuousMap.Homotopic (ContinuousMap.id ST3.Sphere) ⟨H k, (H k).continuous⟩) ∧
  ∀ f : ST3.Sphere ≃ₜ ST3.Sphere,
    ContinuousMap.Homotopic (ContinuousMap.id ST3.Sphere) ⟨f, f.continuous⟩ →
    ∀ ε > 0, ∃ k, ∀ x, ST3.rho (H k x) (f x) < ε

/-- Fix the countable search family once, independently of every random
input. The fallback is the identity; existence is a separate obligation. -/
def sphericalSearchFamily : ℕ → ST3.Sphere ≃ₜ ST3.Sphere :=
  if h : ∃ H, DensePositiveFamily H then h.choose
  else fun _ => Homeomorph.refl _

/-- Concrete buffered acceptance test in the uniform topology. Compactness
turns its strict pointwise bound into a positive uniform margin. -/
def comparisonIndex (G : C(ST3.Sphere, ST3.Sphere)) (ε : ℝ) : Option ℕ :=
  firstAccept (fun k => ∀ x, ST3.rho (sphericalSearchFamily k x) (G x) < ε)

def searchedComparison (G : C(ST3.Sphere, ST3.Sphere)) (ε : ℝ) :
    ST3.Sphere ≃ₜ ST3.Sphere :=
  match comparisonIndex G ε with
  | none => Homeomorph.refl _
  | some k => sphericalSearchFamily k

example (G : C(ST3.Sphere, ST3.Sphere)) (ε : ℝ)
    (h : comparisonIndex G ε = none) : searchedComparison G ε = Homeomorph.refl _ := by
  simp [searchedComparison, h]

example (G : C(ST3.Sphere, ST3.Sphere)) (ε : ℝ) (k : ℕ)
    (h : comparisonIndex G ε = some k) :
    ∀ x, ST3.rho (searchedComparison G ε x) (G x) < ε := by
  have hk := firstAccept_sound _ k h
  simpa only [searchedComparison, h] using hk

end CriticalFK.S09
