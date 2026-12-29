import CriticalFK.S10DefsDouble
import CriticalFK.S10DefsSweep

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.S10

def CountableExtensions {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (U : Window) (J : ℕ → Ω → AuxiliaryField) : Prop :=
  (∀ n, Measurable (J n) ∧ P.map (J n) = auxiliaryLaw) ∧
  ∀ m n, m ≠ n → P.map (fun ω => (localField U (J m ω), (J m ω, J n ω))) =
    (auxiliaryLaw.map (localField U)).compProd ((exteriorKernel U).prod (exteriorKernel U))

def restartSign (U : Window) (c t : ℝ) (h : Fld U) (a : List ℕ) : ℝ :=
  if a = [] then t else (sweepNode U c h a.dropLast).mean - c

def sweepPast (U : Window) (c : ℝ) (n : ℕ) : MeasurableSpace (Fld U) :=
  MeasurableSpace.comap (fun h => fun a : List ℕ =>
    if a.length < n ∧ (sweepNode U c h a).active = true then
      halfLayer (sweepNode U c h a).domain (sweepNode U c h a).mean
        (sweepNode U c h a).field else emptyLayer) inferInstance

/-- Joint independence of finitely many surviving fillings, conditional on the
ENTIRE earlier half-layer record. No independence given the whole J is claimed. -/
def SweepFresh (U : Window) (c : ℝ) (n : ℕ) : Prop :=
  ∀ m : ℕ, ∀ a : Fin m → List ℕ, Function.Injective a →
    (∀ i, (a i).length = n) → ∀ E : Set (Fld U),
    MeasurableSet[sweepPast U c n] E → ∀ φ : Fin m → Test U,
    (∀ h ∈ E, ∀ i, (sweepNode U c h (a i)).present = true ∧
      (sweepNode U c h (a i)).active = true ∧
      tsupport (φ i) ⊆ points (sweepNode U c h (a i)).domain) →
    (∫ h in E, cis (∑ i, h (φ i)) ∂gffLaw U (fun _ => c * heightGap)) =
      ∫ h in E, charGaussian
        (∑ i, (sweepNode U c h (a i)).mean * heightGap * mass (φ i))
        (∑ i, greenCov (points (sweepNode U c h (a i)).domain) (φ i) (φ i))
          ∂gffLaw U (fun _ => c * heightGap)

example (U : Window) (c t : ℝ) (h : Fld U) : restartSign U c t h [] = t := by
  simp [restartSign]

end CriticalFK.S10
