import CriticalFK.S09DefsBoundary

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.S09

/-- L5.12, pp.74–75: a fresh disk has no macroscopically separated equal
boundary occurrences. Separation is the shorter cyclic distance (repair C1).
from: L3_2, E3_3, U5_12a, L5_10. -/
def L5_12_fresh : Prop :=
  (∀ ε > 0, Tendsto (fun p => S03.criticalDisk p (pinchEvent p ε))
    atTop (𝓝 0)) ∧
  ∀ ε, 0 < ε → ε < 1 / 2 → ∃ C > 0, ∃ p₀ : ℕ, 2 ≤ p₀ ∧
    ∀ p ≥ p₀, (S03.criticalDisk p (pinchEvent p ε)).toReal ≤ C / Real.log p

/-- U5.12a, p.75: cutting two equal occurrences leaves an ordered pair of
fresh rooted colored disks, with exactly the printed weight ratio. The cut
equivalence and additive counts are conclusions, not assumptions.
from: L3_2, E3_3. -/
def U5_12a : Prop :=
  ∀ p i d : ℕ, 2 ≤ p → i < p → 0 < d → d < p →
    let E : Set (S03.Disk p) := {D | boundaryEqual D i ((i + d) % p)}
    S03.criticalDisk p E = ENNReal.ofReal (S03.f d * S03.f (p - d) / S03.f p) ∧
    0 < S03.criticalDisk p E ∧
    ∃ cut : E ≃ S03.Disk d × S03.Disk (p - d),
      (∀ D, S03.diskVolume D.val =
        S03.diskVolume (cut D).1 + S03.diskVolume (cut D).2) ∧
      (∀ D, S03.diskLoops D.val =
        S03.diskLoops (cut D).1 + S03.diskLoops (cut D).2) ∧
      ((S03.criticalDisk p E)⁻¹ • (S03.criticalDisk p).comap Subtype.val).map cut =
        (S03.criticalDisk d).prod (S03.criticalDisk (p - d))

/-- Selected-pinch repair R1: lexicographically first/last selection reads
only the outer cut disk. The interior therefore keeps its full fresh law.
The predicate is supplied on the outer disk, never on the inner filling.
from: L3_2, U5_12a (rotation/noncrossing part). -/
def SelectedPinchExterior : Prop :=
  ∀ p (I J : Finset ℕ), (∀ i ∈ I, ∀ j ∈ J, i < j ∧ j < p) →
    ∀ i ∈ I, ∀ j ∈ J,
      ∃ cut : {D : S03.Disk p // boundaryEqual D i j} ≃
          S03.Disk (j - i) × S03.Disk (p - (j - i)),
        ∃ A : Set (S03.Disk (p - (j - i))),
          (∀ D, ((∀ i' ∈ I, ∀ j' ∈ J, boundaryEqual D.val i' j' → i ≤ i') ∧
            (∀ j' ∈ J, boundaryEqual D.val i j' → j' ≤ j)) ↔ (cut D).2 ∈ A) ∧
          ((S03.criticalDisk p).comap Subtype.val).map cut =
            ENNReal.ofReal (S03.f (j - i) * S03.f (p - (j - i)) / S03.f p) •
              (S03.criticalDisk (j - i)).prod (S03.criticalDisk (p - (j - i)))

/-- U5.12b, p.75: transfer to a tight number of birth-selected fresh frontiers.
The displayed atom identity specifies freshness at selection, including the
selection event and revealed perimeter; later inspection is not conditioned on.
Deterministic surviving times are the special case count≤1. No normalization
by a possibly vanishing survival probability occurs.
from: L5_12_fresh, L5_10, L5_11, L3_2. -/
def U5_12b : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : ℕ → Measure Ω),
    (∀ n, IsProbabilityMeasure (μ n)) →
    ∀ (P : ℕ → ℝ) (count : ℕ → Ω → ℕ)
      (selected : ℕ → Ω → ℕ → Σ p, S03.Disk p),
    Tendsto P atTop atTop →
    (∀ n, Measurable (count n)) →
    (∀ n j, Measurable (fun ω => selected n ω j)) →
    (∀ n j p (A : Set (S03.Disk p)),
      μ n {ω | j < count n ω ∧ selected n ω j ∈ Sigma.mk p '' A} =
      μ n {ω | j < count n ω ∧ (selected n ω j).1 = p} * S03.criticalDisk p A) →
    (∀ η > (0 : ℝ), ∃ K : ℕ, ∀ᶠ n in atTop,
      μ n {ω | K < count n ω} < ENNReal.ofReal η) →
    ∀ a > 0, ∀ ε > 0,
      Tendsto (fun n => μ n {ω | ∃ j, j < count n ω ∧
        a * P n ≤ ((selected n ω j).1 : ℝ) ∧
        (selected n ω j).2 ∈ pinchEvent (selected n ω j).1 ε}) atTop (𝓝 0)

/-- L5.12, pp.74–75: both the fresh-boundary assertion and its stated selected
frontier transfer. from: L5_12_fresh, U5_12b. -/
def L5_12 : Prop := L5_12_fresh ∧ U5_12b

end CriticalFK.S09
