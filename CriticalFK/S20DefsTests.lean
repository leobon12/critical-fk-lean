import CriticalFK.S20DefsScales
import CriticalFK.S20DefsReference
import CriticalFK.S21DefsTests
import CriticalFK.S20DefsNearLink
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.EReal.Lemmas

/-! Finite observations and certificates. S21 owns the actual bit, singularity,
near-link and auxiliary tests; these definitions assemble them into records. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology Classical NNReal
namespace CriticalFK.S20

abbrev IntegerPath := ℤ → Fin 2 → ℤ

/-- Two coordinates of the same fair-side raw word, including zero updates. -/
def integerHeight {n : ℕ} (w : Fin n → S08.RawMove) (t : ℕ) (c : Fin 2) : ℤ :=
  ∑ i : Fin n, if i.val < t ∧
    (if c = 0 then (w i).1 = .left else (w i).1 = .right) then (w i).2 else 0

def ConstrainedOffset {n : ℕ} (w : Fin n → S08.RawMove)
    (P v : ℝ) (shift : Fin 2 → ℝ) (z : Fin 2 → ℤ) : Prop :=
  (∀ c, integerHeight w n c = z c) ∧
    ∀ t ≤ n, ∀ c, |shift c + (integerHeight w t c : ℝ)| < v * P / 5

/-- A finite state-copy observation, not a new underlying path space. -/
structure TangentRecord where
  windows : ℕ → Bool → S08.VectorPath
  offsets : ℕ → Bool → Fin 2 → EReal
  oscillation : ℕ → ℝ≥0∞

instance : MeasurableSpace TangentRecord :=
  MeasurableSpace.comap
    (fun w => (w.windows, w.offsets, w.oscillation)) inferInstance

def windowInner (j : ℕ) : ℝ := 1 / (j + 1 : ℝ)
def windowOuter (j : ℕ) : ℝ := j + 1

/-- Both the right and left state at a jump are retained. -/
def tangentValue (w : TangentRecord) (j : ℕ) (b : S21.Bit)
    (left : Bool) (t : ℝ≥0) : ℝ :=
  (w.offsets j b.forward b.coordinate).toReal +
    if left then Function.leftLim (fun u => w.windows j b.forward u b.coordinate) t
    else w.windows j b.forward t b.coordinate

def TangentRecord.Coherent (w : TangentRecord) : Prop :=
  (∀ j b, w.windows j b 0 = 0) ∧
  ∀ j k (b : S21.Bit) (left : Bool) (t : ℝ),
    windowInner j < t → t < windowOuter j →
    windowInner k < t → t < windowOuter k →
    tangentValue w j b left (Real.toNNReal (t - windowInner j)) =
      tangentValue w k b left (Real.toNNReal (t - windowInner k))

def TangentDip (w : TangentRecord) (b : S21.Bit) : Prop :=
  ∃ (j : ℕ) (t : ℝ≥0) (left : Bool), 0 < t ∧
    (t : ℝ) < windowOuter j - windowInner j ∧ tangentValue w j b left t < 0

def TangentPositive (w : TangentRecord) (b : S21.Bit) : Prop :=
  ∀ (j : ℕ) (a b' : ℝ), 0 < a → a < b' →
    b' < windowOuter j - windowInner j → ∃ ε : ℝ, 0 < ε ∧
      ∀ (t : ℝ≥0), a ≤ t → (t : ℝ) ≤ b' →
        ∀ left : Bool, ε ≤ tangentValue w j b left t

def FiniteCore (w : TangentRecord) : Prop :=
  (∀ j, w.oscillation j < ∞) ∧ Tendsto w.oscillation atTop (𝓝 0)
def SingularCore (w : TangentRecord) : Prop := ∀ j, w.oscillation j = ∞
def FourDips (w : TangentRecord) : Prop := FiniteCore w ∧ ∀ b, TangentDip w b
def ExactlyOnePositive (w : TangentRecord) : Prop :=
  FiniteCore w ∧ ∃ b, TangentPositive w b ∧ ∀ b', b' ≠ b → TangentDip w b'
def HelperTwoDips (w : TangentRecord) : Prop :=
  FiniteCore w ∧ ∀ c, TangentDip w ⟨c, true⟩

/-- Incidence placements are measured at the ORIGINAL helper start. -/
structure HelperObservation (d : ℕ) where
  path : S21.AuxiliaryTag d → IntegerPath
  placement : S21.AuxiliaryTag d → S21.ChargePlacement
  filling : S21.AuxiliaryTag d → ℕ
  position : S21.AuxiliaryTag d → ℝ
  circumference : S21.AuxiliaryTag d → ℝ
  duration : S21.AuxiliaryTag d → ℕ

def LadderHit (X : IntegerPath) (c : Fin 2) (duration : ℕ) (depth width : ℝ) : Prop :=
  ∃ t : ℕ, 0 < t ∧ t ≤ duration ∧
    (∀ u : ℕ, u < t → X t c < X u c) ∧
    |((X 0 c - X t c : ℤ) : ℝ) - depth| ≤ width

/-- Positions (q, helper/filling positions) are not part of the finite tag. -/
def ProbeWitness {d : ℕ} (X : IntegerPath) (H : HelperObservation d)
    (s : S21.Scales) (m omission : ℕ) (L c C : ℝ) (i : ℤ) (t : ℤ)
    (tag : S21.WitnessTag d) (q : ℤ) : Prop :=
  let levels := S21.assignedLevels m omission i
  let pi := s.P i.toNat
  let ri := s.r i.toNat
  let bit := fun b => ∀ j ∈ levels,
    S21.PositiveBit X t b (s.r (j + 1).toNat) (2 * s.r j.toNat) (s.P (j + 1).toNat)
  let singular := ∀ j ∈ levels,
    S21.Singularity X t (s.r (j + 1).toNat) (s.P j.toNat)
  match tag with
  | .singular => singular
  | .twoBits b b' => b ≠ b' ∧ bit b ∧ bit b'
  | .nearLink a b => 0 ≤ q ∧ (q : ℝ) ≤ s.T ∧
      EndpointNearLink X t q a b (Real.exp (2 * L) * ri) (Real.exp (Real.sqrt L) * pi)
  | .auxiliary b a => bit b ∧ (H.placement a).available = true ∧
      (H.placement a).pending = true ∧ (H.placement a).cyclicOrderPreserved = true ∧
      c * Real.exp (2 * L) * pi < (H.placement a).leftMargin ∧
      c * Real.exp (2 * L) * pi < (H.placement a).rightMargin ∧
      match a.kind with
      | .obstruction => S21.LongPlacement (H.placement a) (c * Real.exp (2 * L) * pi) ∧
          LadderHit (H.path a) a.side (H.duration a)
          (if a.side = 0 then (H.placement a).leftDepth else (H.placement a).rightDepth) (C * pi)
      | .origin => a.originBit.forward = true ∧ |(H.placement a).originOffset| ≤ C * pi ∧
          ∀ j ∈ levels, if a.originSingular then
            S21.Singularity (H.path a) 0 (s.r (j + 1).toNat) (s.P j.toNat) true
          else S21.PositiveBit (H.path a) 0 a.originBit
            (s.r (j + 1).toNat) (2 * s.r j.toNat) (s.P (j + 1).toNat)
  | .failed => False

/-- Minimum of the two directed circumferential separations. -/
def cyclicSeparation (p x y : ℝ) : ℝ := min |x - y| (p - |x - y|)

def zeroTangent : TangentRecord :=
  ⟨fun _ _ => GMCTilings.stepPath 1 (fun _ => 0), fun _ _ _ => 0, fun _ => 0⟩

example : Nonempty TangentRecord := ⟨zeroTangent⟩
example : FiniteCore zeroTangent := by
  exact ⟨fun _ => ENNReal.zero_lt_top, tendsto_const_nhds⟩
example (X : IntegerPath) (H : HelperObservation 0) (s : S21.Scales)
    (m o : ℕ) (L c C : ℝ) (i t q : ℤ) :
    ¬ ProbeWitness X H s m o L c C i t .failed q := by
  simp [ProbeWitness]
example (p x : ℝ) (hp : 0 ≤ p) : cyclicSeparation p x x = 0 := by
  simp [cyclicSeparation, hp]

end CriticalFK.S20
