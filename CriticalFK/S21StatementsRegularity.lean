import CriticalFK.S21DefsAuxiliary

/-! Obligations for total definitions: these are goals, never proof fields. -/
noncomputable section
open scoped BigOperators ENNReal Topology Classical
open MeasureTheory Filter
namespace CriticalFK.S21

/-- Fixed signed shifts and integer-rounding negligibility from (11.1).
from: D10.2, D10.8, E9.13, L5.10. This complements the positive exact ratios. -/
def SignedScaleRatios : Prop := ∀ (a : ScaleSequence), a.Admissible →
  ∀ R : ℕ, 2 ≤ R → ∀ (h : ℤ) (H : ℕ) (ε : ℝ), 0 < ε →
  ∀ᶠ n in atTop, ∀ j ≤ (a.scale R n).J + H, 0 ≤ (j : ℤ) + h →
    |(a.scale R n).P ((j : ℤ) + h).toNat / (a.scale R n).P j - (R : ℝ) ^ (-h)| < ε ∧
    1 / (a.scale R n).r j < ε ∧ 1 / (a.scale R n).P j < ε

/-- Discrete product path sigma-algebra and Borel grid shift; every test is
a finite cylinder event. All functions of representative leaves are measurable.
from: the explicit S21 definitions, finite/countable closure of sigma-algebras. -/
def DefinitionMeasurability : Prop :=
  (∀ (t : ℤ) (b : Bit) (r R u : ℝ), MeasurableSet
    {X : ℤ → Fin 2 → ℤ | PositiveBit X t b r R u}) ∧
  (∀ (t : ℤ) (r P : ℝ) (f : Bool), MeasurableSet
    {X : ℤ → Fin 2 → ℤ | Singularity X t r P f}) ∧
  (∀ (a q : ℤ) (P : ℝ), Measurable
    (fun X : ℤ → Fin 2 → ℤ => representative X a q P)) ∧
  (∀ (a b : ℤ) (P : ℝ), Measurable
    (fun X : ℤ → Fin 2 → ℤ => erasureBin (erasureSize X a b P))) ∧
  (∀ (n : ℕ) (F : Leaves n) (replace : Fin n → Bool) (X : ℤ → Fin 2 → ℤ)
    (s : Scales),
    (∀ e, Measurable (fun U => (representativeLeaves F replace X s U).time e)) ∧
    Measurable (fun U => (representativeLeaves F replace X s U).V s U) ∧
    Measurable (fun U => gridExcess (representativeLeaves F replace X s U) s U))

/-- Required normalization, deliberately not assumed by the total F10 masses.
from: E3.3, E5.1. S22.RawWeightCompatibility identifies the owner's coefficients. -/
def RawNormalization : Prop := (∑' z : ℤ, F10.rawWeight z) = 1

/-- Necessary outward-wall transfer, with the same erased range as the row.
from: U11.2-Representatives. No height regularity assumption on the word. -/
def RepresentativeWallTransfer : Prop := ∀ (X : ℤ → Fin 2 → ℤ)
    (a q b t : ℤ) (c : Fin 2) (P w : ℝ),
    a ≤ q → q ≤ b → 0 < P →
    (X q c : ℝ) - w ≤ X t c →
    (X (representative X a q P) c : ℝ) - (w + erasedRange X a b P) ≤ X t c

end CriticalFK.S21
