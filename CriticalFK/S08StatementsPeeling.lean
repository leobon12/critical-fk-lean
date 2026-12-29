import CriticalFK.S08DefsLocalLimits
import CriticalFK.F14Incidence
import CriticalFK.S08DefsIncidence
import Mathlib.Data.Int.Interval

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.S08
open F14

/-- L5.10a, pp.71–72: exact occurrence surgery and endpoint transmission;
stop before including the target, even if source/target vertices coincide.
Zero children and degree-one/two faces are included.
from: S03.L3_2, S03.E3_3. -/
def L5_10a : Prop :=
  (∀ b s j paired c, b.Valid → bridgeSlots b s j paired = some c →
    c.Valid ∧ c.target = b.target ∧ c.active ≠ b.target ∧
    j + 2 ≤ (b.sideList s).length ∧
    c.lengths = b.lengths.set s ((b.sideList s).length - j - 2)) ∧
  (∀ b s k xs coinc c, b.Valid → xs.Nodup →
    (∀ a ∈ xs, a ∉ b.slots) → faceSlots b s k xs coinc = some c →
    c.Valid ∧ c.target = b.target ∧ c.active ≠ b.target ∧
    (c.lengths.get s : ℤ) = (b.lengths.get s : ℤ) + k - 2 ∧
    c.lengths.get s.other = b.lengths.get s.other) ∧
  (∀ b a, b.active = b.target → applySlot b a = none) ∧
  (∀ L R j, j + 2 ≤ L →
    bridgeOccurrence ⟨L, R⟩ .left j ⟨.left, L - j - 1⟩ = some ⟨.right, R⟩ ∧
    (∀ h ≤ L, bridgeOccurrence ⟨L, R⟩ .left j ⟨.left, h⟩ = none ↔ L - j ≤ h) ∧
    (∀ h ≤ L, L - j ≤ h → detachedHeight ⟨L, R⟩ .left h ≤ j)) ∧
  (∀ L R j, j + 2 ≤ R →
    bridgeOccurrence ⟨L, R⟩ .right j ⟨.right, R - j - 1⟩ = some ⟨.left, L⟩) ∧
  (∀ b w v, runLengths b (w ++ v) = (runLengths b w).bind (fun c => runLengths c v))

/-- L5.10b, pp.71–72: exact Boltzmann product fillings for an exposed inverse
assembly, plus the once-per-loop independent orientation construction.
The generic assembly is required because S03 has not published the interior
bridge/face permutation bijection. Its ONLY hypotheses are the explicit
bijection and weight identity of E3.3, not the desired conditional law.
from: S03.L3_2, S03.E3_3, L5_10a. -/
def L5_10b : Prop :=
  (∀ p n (ps : Fin n → ℕ) (a : Assembly p n ps), a.Exact →
    (S03.criticalDisk p).restrict a.event =
      (a.loopMultiplicity * ENNReal.ofReal S03.X ^ a.exposedTriangles *
        (∏ i, S03.diskPartition (ps i) S03.X) / S03.diskPartition p S03.X) •
          (Measure.pi (fun i => S03.criticalDisk (ps i))).map a.parent) ∧
  (∀ n, IsProbabilityMeasure (orientations n) ∧
    ∀ I : Finset (Fin n), ∀ bits : Fin n → Bool,
      orientations n {o | ∀ i ∈ I, o i = bits i} = (1 / 2 : ℝ≥0∞) ^ I.card) ∧
  (∀ b, IsPeelingSequenceLaw b (peelingSequenceLaw b)) ∧
  (∀ b n (F : (Fin n → Step) → ℝ≥0∞), Measurable F →
    ∀ G : Filling → ℝ≥0∞, Measurable G →
    (∫⁻ r, F (fun i => r.word[i]?.getD (.face .left [])) *
      (∏ i : Fin (n + 1), match r.payload i with | none => 0 | some d => G d)
      ∂finiteExplorationLaw b n) =
    ∫⁻ w, F w * ∏ i : Fin (childPerimeters b (List.ofFn w)).length,
      (∫⁻ d, G ⟨(childPerimeters b (List.ofFn w)).get i, d⟩
        ∂S03.criticalDisk ((childPerimeters b (List.ofFn w)).get i)) ∂peelWordLaw b n)

/-- L5.10c, p.72: inverse bridge/face additions identify no old vertices.
The general statement remains valid with repeated boundary occurrences and
with the point disk; exterior attachments are constrained to the boundary.
from: S03.L3_2, S03.E3_3, L5_10a. -/
def L5_10c : Prop :=
  (∀ (A B C : Type) (e : A ⊕ B ↪ C),
    Function.Injective (fun a => e (Sum.inl a)) ∧
    Function.Injective (fun b => e (Sum.inr b)) ∧
    Disjoint (Set.range (fun a => e (Sum.inl a))) (Set.range (fun b => e (Sum.inr b)))) ∧
  (∀ (D : Filling) (E V : Type) (inside : FillingVertex D → V) (outside : E → V),
    (∀ v e, inside v = outside e → IntrinsicBoundary D v) →
    Set.range inside ∩ Set.range outside ⊆ inside '' {v | IntrinsicBoundary D v}) ∧
  (∀ k l (w : S03.RingWord k l) (D : S03.Disk k) (E : S03.Disk l)
    (T : S03.ColoredSphere) (root : ST1.Dart T.1), S03.RingAssembly w D E T root →
    RingIncidence w D E T) ∧
  Nonempty (FillingVertex ⟨0, S03.pointDisk⟩)

/-- E5.1, p.72: side weights, total mass ONE across BOTH sides, and the
finite-word f_end/f_start likelihood. The actual tilted walk is not iid.
from: S03.L3_2, S03.E3_3, S03.L3_6, L5_10a. -/
def E5_1 : Prop :=
  (∀ j : ℕ, sideWeight S03.cStar S03.f S03.gTilde (-(j : ℤ) - 2) =
    S03.cStar⁻¹ ^ 2 * S03.f j) ∧
  (∀ k : ℕ, 1 ≤ k → sideWeight S03.cStar S03.f S03.gTilde ((k : ℤ) - 2) =
    S03.cStar⁻¹ ^ 2 * S03.gTilde k / 2) ∧
  (∑' a : RawMove, ENNReal.ofReal (moveWeight S03.cStar S03.f S03.gTilde a)) = 1 ∧
  (∑' d : ℤ, ENNReal.ofReal (sideWeight S03.cStar S03.f S03.gTilde d)) = 1 / 2 ∧
  (∀ b, peelStepLaw b univ ≤ 1) ∧
  (∀ b n, peelingIncrementLaw b n = weightedWordLaw S03.cStar S03.f S03.gTilde b n) ∧
  ∀ b n (w : Fin n → RawMove), peelingIncrementLaw b n {w} =
    (∏ i, ENNReal.ofReal (moveWeight S03.cStar S03.f S03.gTilde (w i))) *
      wordLikelihood S03.f b w

/-- L5.10, pp.72–73: localized path laws, all matched jump marks and finite
fresh-descendant iteration in the exact Cauchy clock. No area or lifetime
convergence is asserted by this lemma.
from: E5_1, L5_10b, L5_10d, L5_10e, L5_10f, S07.L5_1, S07.P5_3. -/
def L5_10 : Prop := LocalizedLengthConvergence ∧
  (∀ P b z, ConvergingStarts P b z → LocalCoupling P b z) ∧ FreshFiniteCoupling

end CriticalFK.S08
