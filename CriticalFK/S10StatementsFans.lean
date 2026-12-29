import CriticalFK.S10DefsSweep

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal
namespace CriticalFK.S10

/-- D6.2a, p. 92. Half-layers are precisely offsets (-λ,λ), with their
boundary included, and their holes have the corresponding two constants.
from: U6.1a; X-ASW-BTLS. -/
def D6_2a : Prop := ∀ U : Window, IsJordanWindow U → ∀ c : ℝ,
  TwoValuedMap U (c * heightGap) heightGap heightGap (halfLayer U c) ∧
  ∀ᵐ h ∂gffLaw U (fun _ => c * heightGap),
    frontier (points U) ⊆ (halfLayer U c h).trace ∧
    ∀ n, CellIndex U (halfLayer U c h) n →
      (halfLayer U c h).label n = (c - 1) * heightGap ∨
      (halfLayer U c h).label n = (c + 1) * heightGap

/-- U6.2a, p. 92. Selective filling and stopping at c±2 give identities of
the SAME field, including every finite completed even stage. Absolute
continuity transfers these sample identities without asserting fresh kernels
under an arbitrary bias. from: D6.2a, U6.1a; X-ASW-BTLS. -/
def U6_2a : Prop := ∀ U : Window, IsJordanWindow U → ∀ c : ℝ,
  ∀ μ : Measure (Fld U), μ ≪ gffLaw U (fun _ => c * heightGap) →
    ∀ᵐ h ∂μ,
      (∀ t : ℝ, t = -1 ∨ t = 1 →
        selectiveFullTrace U c t h = (asymmetricLayer U c t h).trace) ∧
      (∀ n : ℕ, completedHalfLayers U c h (2 * n) = (fullLayer U c h).trace) ∧
      closure (⋃ n : ℕ, drawnHalfLayers U c h n) = (fullLayer U c h).trace

/-- L6.5 crosscut and branching clause, pp. 92–94. The sources and target lists have
any joint law μ and are independent of the field: Section 6 samples them from the
boundary length. Fixed lists are the Dirac laws (`L6_5_crosscuts.fixed`).
Repair: before, the lists were fixed; the exceptional null sets of
uncountably many lists cannot be put together afterwards.
from: D6.2a, P5.3, P5.7, L5.8; X-WW-Level, X-MSW-CPI. -/
def L6_5_crosscuts : Prop := ∀ U : Window, IsJordanWindow U → ∀ c : ℝ,
  ∀ μ : Measure (ℕ → Sph × (ℕ → Sph)), IsProbabilityMeasure μ →
    (∀ᵐ e ∂μ, ∀ k, OrdinaryTargets U (e k).1 (e k).2) →
    ∀ᵐ w ∂μ.prod (gffLaw U (fun _ => c * heightGap)), ∀ k,
      let x := (w.1 k).1
      let y := (w.1 k).2
      let h := w.2
      FanCrosscuts U (fan U c x y h) ∧
      (∀ i j, MeetsOnlyOnCommonPrefix (branch U c x (y i) h) (branch U c x (y j) h)) ∧
      (∀ i j, i ≠ j → TargetSeparation U (branch U c x (y i) h) (branch U c x (y j) h)) ∧
      (∀ i, FlankMonotone (branch U c x (y i) h) (chordChart U x (y i))) ∧
      DenseBoundaryCrosscuts U (fan U c x y h)

/-- L6.5 identification clause. One countable experiment includes all sources
and all lists, with any joint law independent of the field (as in `L6_5_crosscuts`;
fixed lists: `L6_5_identification.fixed`). Equality of crosscut traces is separate from
equality of their closed union. Last clause: every crosscut faces both signs, a cell of
value c-1 and one of value c+1 along its whole length; p. 94 proves it here ("a
complementary component on each side", "adjacent signs fix crosscut directions") and
D6.6 uses it. from: L6.5 crosscuts, U6.1a; X-ASW-BTLS. -/
def L6_5_identification : Prop := ∀ U : Window, IsJordanWindow U → ∀ c : ℝ,
  ∀ μ : Measure (ℕ → Sph × (ℕ → Sph)), IsProbabilityMeasure μ →
    (∀ᵐ e ∂μ, ∀ k, OrdinaryTargets U (e k).1 (e k).2) →
    ∀ᵐ w ∂μ.prod (gffLaw U (fun _ => c * heightGap)),
      let p := fun k => fan U c (w.1 k).1 (w.1 k).2 w.2
      let A := halfLayer U c w.2
      (∀ k, fanTrace U (p k) = pt '' A.trace) ∧
      (∀ k l, Curve.trace '' fanExcursions U (p k) =
        Curve.trace '' fanExcursions U (p l)) ∧
      (∀ n, CellIndex U A n → IsJordanWindow (cell U A n) ∧
        (closure (points (cell U A n)) ∩ frontier (points U)).Nonempty) ∧
      ∀ k, ∀ b ∈ fanExcursions U (p k), ∀ t : ℝ, t = -1 ∨ t = 1 →
        ∃ n, CellIndex U A n ∧ A.label n = (c + t) * heightGap ∧
          b.trace ⊆ pt '' frontier (points (cell U A n))

/-- An almost sure statement for all laws of the lists gives the one for a fixed list. -/
theorem ae_of_dirac {A B : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace B] (e : A) (Q : Measure B) {p : A × B → Prop}
    (h : ∀ᵐ w ∂(Measure.dirac e).prod Q, p w) : ∀ᵐ b ∂Q, p (e, b) := by
  have h1 : (fun x => Q.map (Prod.mk x)) =ᵐ[Measure.dirac e]
      fun _ => Q.map (Prod.mk e) := by rw [Filter.EventuallyEq, ae_dirac_eq]; rfl
  have h2 : (Measure.dirac e).prod Q = Q.map (Prod.mk e) := by
    rw [Measure.prod, Measure.bind, Measure.map_congr h1, Measure.map_const]
    simp [Measure.join_dirac]
  rw [h2] at h
  exact ae_of_ae_map measurable_prodMk_left.aemeasurable h

/-- The crosscut clause for fixed lists, the text of the paper. -/
theorem L6_5_crosscuts.fixed (H : L6_5_crosscuts) {U : Window} (hU : IsJordanWindow U)
    (c : ℝ) (x : ℕ → Sph) (y : ℕ → ℕ → Sph) (hy : ∀ k, OrdinaryTargets U (x k) (y k)) :
    ∀ᵐ h ∂gffLaw U (fun _ => c * heightGap), ∀ k,
      FanCrosscuts U (fan U c (x k) (y k) h) ∧
      (∀ i j, MeetsOnlyOnCommonPrefix (branch U c (x k) (y k i) h)
        (branch U c (x k) (y k j) h)) ∧
      (∀ i j, i ≠ j → TargetSeparation U (branch U c (x k) (y k i) h)
        (branch U c (x k) (y k j) h)) ∧
      (∀ i, FlankMonotone (branch U c (x k) (y k i) h) (chordChart U (x k) (y k i))) ∧
      DenseBoundaryCrosscuts U (fan U c (x k) (y k) h) :=
  ae_of_dirac (fun k => (x k, y k)) _
    (H U hU c (Measure.dirac fun k => (x k, y k)) inferInstance
      ((ae_dirac_eq (fun k => (x k, y k))).symm ▸ hy))

/-- The identification clause for fixed lists, the text of the paper. -/
theorem L6_5_identification.fixed (H : L6_5_identification) {U : Window}
    (hU : IsJordanWindow U) (c : ℝ) (x : ℕ → Sph) (y : ℕ → ℕ → Sph)
    (hy : ∀ k, OrdinaryTargets U (x k) (y k)) :
    ∀ᵐ h ∂gffLaw U (fun _ => c * heightGap),
      (∀ k, fanTrace U (fan U c (x k) (y k) h) = pt '' (halfLayer U c h).trace) ∧
      (∀ k l, Curve.trace '' fanExcursions U (fan U c (x k) (y k) h) =
        Curve.trace '' fanExcursions U (fan U c (x l) (y l) h)) ∧
      (∀ n, CellIndex U (halfLayer U c h) n →
        IsJordanWindow (cell U (halfLayer U c h) n) ∧
          (closure (points (cell U (halfLayer U c h) n)) ∩ frontier (points U)).Nonempty) ∧
      ∀ k, ∀ b ∈ fanExcursions U (fan U c (x k) (y k) h), ∀ t : ℝ, t = -1 ∨ t = 1 →
        ∃ n, CellIndex U (halfLayer U c h) n ∧
          (halfLayer U c h).label n = (c + t) * heightGap ∧
          b.trace ⊆ pt '' frontier (points (cell U (halfLayer U c h) n)) :=
  ae_of_dirac (fun k => (x k, y k)) _
    (H U hU c (Measure.dirac fun k => (x k, y k)) inferInstance
      ((ae_dirac_eq (fun k => (x k, y k))).symm ▸ hy))

/-- L6.5 ordinary-point clause: point is selected BEFORE the fresh field.
It concerns half-cell closures, not the fan's boundary-containing union.
from: L6.5 crosscuts, L6.5 identification. -/
def L6_5_point : Prop := ∀ U : Window, IsJordanWindow U → ∀ c : ℝ,
  ∀ z : ℂ, z ∈ frontier (points U) →
    ∀ᵐ h ∂gffLaw U (fun _ => c * heightGap), ∀ n,
      CellIndex U (halfLayer U c h) n → z ∉ closure (points (cell U (halfLayer U c h) n))

/-- L6.5, pp. 92–94. Ordinary dense boundary targets generate the canonical,
source-independent half-layer, with full locally finite crosscuts.
from: L6_5_crosscuts, L6_5_identification, L6_5_point. -/
def L6_5 : Prop := L6_5_crosscuts ∧ L6_5_identification ∧ L6_5_point

/-- E6.1, p. 96. The CLOSURE of every return lies in its OPEN caller.
The margin is individual, never uniform over all returns.
from: D6.6, L6.5, P5.3; X-AS-Connectivity (r=λ). -/
def E6_1 : Prop := ∀ U : Window, IsJordanWindow U → ∀ c : ℝ,
  ∀ᵐ h ∂gffLaw U (fun _ => c * heightGap), ReturnContainment U c h

end CriticalFK.S10
