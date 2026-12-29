import CriticalFK.ST3Soup
import CriticalFK.S43Defs

/-! Nested CLE4 is defined by the two-valued free-field construction of S43.
The generic soup-history helpers remain available for the subcritical S08
statements; they do not enter the CLE4 predicates or their chosen laws. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical

namespace CriticalFK.ST3

abbrev NestingHistory := ℕ → LoopCollection × LoopCollection
abbrev NestingSample := NestingHistory × LoopCollection

/-- Each stage records (soup, extracted generation). -/
def stageDomain (U : Set Sphere) (H : NestingHistory) : ℕ → Set Sphere
  | 0 => U
  | n + 1 => {z | ∃ i : Occurrence (H n).2, z ∈ loopInterior (occurrenceLoop i)}

def pastEvent (n : ℕ) (A : Set (Fin n → LoopCollection × LoopCollection)) :
    Set NestingSample := {ω | (fun i : Fin n => ω.1 i.val) ∈ A}

/-- The conditional Poisson law, including independence from previous soups,
not just previous extracted loops. A fresh soup in a disconnected domain is
equivalent to independent soups in its components. -/
def HasFreshSoups (U : Set Sphere) (P : ProbabilityMeasure NestingSample) : Prop :=
  ∀ (n : ℕ) (f : Loop → ℝ≥0∞), Measurable f →
    ∀ A : Set (Fin n → LoopCollection × LoopCollection), MeasurableSet A →
      (∫⁻ ω in pastEvent n A, expNeg (loopSum (ω.1 n).1 f)
        ∂(P : Measure NestingSample)) =
      ∫⁻ ω in pastEvent n A,
        expNeg (brownianLoopIntegral (stageDomain U ω.1 n)
          (fun a => 1 - expNeg (f a))) ∂(P : Measure NestingSample)

/-- Equality as extended nonnegative sums forbids infinite multiplicity from
being silently replaced by the default value of a nonconvergent Nat tsum. -/
def IsAllGenerations (H : NestingHistory) (Γ : LoopCollection) : Prop :=
  ∀ a : NonconstantLoop, (Γ.multiplicity a : ℝ≥0∞) =
    ∑' n : ℕ, ((H n).2.multiplicity a : ℝ≥0∞)

abbrev IsNestedCLE4In := S43.IsNestedCLE4In

/-- Chosen among the laws with the property; this definition does not say that there is one. -/
def nestedDiskLaw (R : ℝ) (_hR : 0 < R) : ProbabilityMeasure LoopCollection :=
  Classical.epsilon (IsNestedCLE4In (disk R))

/-- The Kemppainen--Werner law is the weak limit of the nested disk laws, in
the spherical epsilon-matching topology. Integer radii suffice to define it. -/
abbrev IsWholePlaneNestedCLE4 := S43.IsWholePlaneNestedCLE4

/-- Chosen among the laws with the property, as `ST4.cleLaw`, to which it is equal by definition. That there is
exactly one, that it is invariant under Möbius maps, and that its loops are simple and disjoint is `ST4.CLESpecification`,
a part of Theorem 1.1. -/
def cle4Law : ProbabilityMeasure LoopCollection := Classical.epsilon IsWholePlaneNestedCLE4

structure Mobius where
  a : ℂ
  b : ℂ
  c : ℂ
  d : ℂ
  determinant_ne_zero : a * d - b * c ≠ 0

def Mobius.action (M : Mobius) (z : Sphere) : Sphere :=
  z.elim
    (if M.c = 0 then OnePoint.infty else OnePoint.some (M.a / M.c))
    (fun w => if M.c * w + M.d = 0 then OnePoint.infty
      else OnePoint.some ((M.a * w + M.b) / (M.c * w + M.d)))

def Mobius.homeomorph (M : Mobius) : Sphere ≃ₜ Sphere :=
  if h : ∃ f : Sphere ≃ₜ Sphere, ∀ z, f z = M.action z then h.choose else Homeomorph.refl Sphere

end CriticalFK.ST3
