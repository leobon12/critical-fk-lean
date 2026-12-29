import CriticalFK.P469PerimeterLaw
import CriticalFK.P469RootClock
import CriticalFK.P469Reindex
import CriticalFK.P469Readout
import CriticalFK.P469Dense

/-! Interfaces for the independent remaining pieces of P469. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P469
open S44

/-- The bank-length coordinate, in the units of the corner process. -/
def bankParameter (x : Duo) (g : S05.Geometry) (r : ℝ≥0) : ℝ≥0 :=
  (2 / Real.pi * seamClock (initialList .left x) .left
    ((g.clock r : ℝ) / (1 + g.clock r))).toNNReal

/-- Births may lag their discovery at the endpoints of a paused tour.
The two order implications deliberately leave equality undecided. -/
def RawClockCoupling {D : Type} (raw : S05.Offspring D) (v : S07.CornerPath)
    (a : ℝ≥0 → ℝ≥0) : Prop :=
  (∀ r, (a r : ℝ≥0∞) < v.1) ∧
  ∃ q : ℕ → ℝ≥0 × S07.Side,
    (∀ n ch, raw n = some ch →
      0 < ch.time ∧ S07.IsJump v (q n) ∧
      ch.perimeter = |S07.sideJump v (q n).2 (q n).1| ∧
      (ch.positive = true ↔ 0 < S07.sideJump v (q n).2 (q n).1)) ∧
    (∀ n m ch ch', raw n = some ch → raw m = some ch' → q n = q m → n = m) ∧
    (∀ j, S07.IsJump v j → ∃ n ch, raw n = some ch ∧ q n = j) ∧
    ∀ r n ch, raw n = some ch →
      ((q n).1 < a r → ch.time ≤ r) ∧ (ch.time ≤ r → (q n).1 ≤ a r)

/-- Geometric input to the clock comparison. No recovered time or actual
length path is identified here. The last clause records the raw probe slot. -/
def BirthData (c : ℝ) (w : DiskInput) (v : S07.CornerPath) : Prop :=
  let x := duoOf c w
  let g := (signedSample c w).2
  let b := branchInField w.1 c w.2
  RawClockCoupling (S05.rawCut 2 w.1 g) v (bankParameter x g) ∧
  (⨆ r, (bankParameter x g r : ℝ≥0∞)) = v.1 ∧
  ∀ s σ j ch, IsChildOf w.1 b s x σ j → b.exploration.offspring j = some ch →
    ∃ raw, S05.rawCut 2 w.1 g j = some raw ∧
      (bankParameter x g raw.time : ℝ) = 2 / Real.pi * foundAt (nestLens s x) σ ∧
      ch.perimeter = (cellLens s (nestLens s x) σ).1 + (cellLens s (nestLens s x) σ).2

/-- Fixed, distinct, nonroot addresses, with a test of all nested lengths.
The option factors retain the empty-address cases without inventing disks. -/
def RootedCellLaw (c : ℝ) (z : ℝ × ℝ) : Prop :=
  ∀ n : ℕ, ∀ addr : Fin n → Side × List ℕ, Function.Injective addr →
    (∀ i, (addr i).2 ≠ []) →
    ∀ f : Fin n → S05.D → ℝ≥0∞,
      (∀ i, Measurable (f i)) → (∀ i, S05.RootInvariant 2 (f i)) →
      (∀ i d, f i d ≤ 1) →
    ∀ G : (Side → S42.Nest) → ℝ≥0∞, Measurable G →
      (∫⁻ w, G (fun s => nestLens s (duoOf c w)) *
        ∏ i, (cell (addr i).1 (duoOf c w) (addr i).2).elim 1
          (fun v => f i (rootedDisk v.duo.1 (decide (Even (addr i).2.length))))
        ∂S07.signedInputLaw z c) =
      ∫⁻ w, G (fun s => nestLens s (duoOf c w)) *
        ∏ i, (cell (addr i).1 (duoOf c w) (addr i).2).elim 1
          (fun _ => ∫⁻ d, f i d ∂S05.K 2
            ((cellLens (addr i).1 (nestLens (addr i).1 (duoOf c w)) (addr i).2).1 +
             (cellLens (addr i).1 (nestLens (addr i).1 (duoOf c w)) (addr i).2).2))
        ∂S07.signedInputLaw z c

/-- An auxiliary nested-length witness on one side of the trunk. Its clock
is strictly increasing, and every even address gives a first loop contact. -/
def ContactNest (h : HField) : Prop :=
  ∃ (N : S42.Nest) (l T : ℝ) (a : ℝ≥0 → ℝ),
    N [] = some (0, (l, T)) ∧ S42.Fills N ∧ S42.Shrinks N ∧
    StrictMono a ∧ 0 ≤ a 0 ∧ (∀ t, a t ≤ T) ∧
    ∀ σ p, σ ≠ [] → N σ = some p → Even σ.length →
      ∃ n, Met h n ∧ a (contact h n) = foundAt N σ

end CriticalFK.P469
