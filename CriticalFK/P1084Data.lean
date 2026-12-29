import CriticalFK.P1024Plan
import CriticalFK.P203SignedConditional

/-! Normalised, counted finite-disk fields for the two-side Palm passage.
The real shift is retained explicitly, so no choice of a global extension
of a disk distribution enters these observations. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1084
open S10 P38 P203

structure Sources : Prop where
  family : S43.U6_1a
  mobius : S43.WholePlaneMobius
  disk : S10.U6_1c_disk
  removal : S10.U6_1c_removal
  locality : P801.JointLocality
  comparison : P801.BoundaryComparison
  crosscut : P801.CrosscutExclusion
  topology : P801.RerootingTopology
  stabilization : P801.DiskStabilization

/-- Spatial localisation and the disk second moment; inherited by subsets. -/
structure DiskWindow (p : Bool) (B : Set S10.Wall) : Prop where
  measurable : MeasurableSet B
  bounded : ∃ n : ℕ, ∀ W ∈ B, W.loop.trace ⊆ S43.disk ((n : ℝ) + 1)
  moment : ∃ C : ℝ≥0∞, C < ∞ ∧
    ∀ R, (∫⁻ x, (wallCounting x.2 B) ^ 2 ∂mixedDiskSamples p R) ≤ C

def Supports (B : Set S10.Wall) (φ ψ : PlaneTest) : Prop :=
  ∀ W ∈ B, tsupport φ ⊆ points (sideWindow W .left) ∧
    tsupport ψ ⊆ points (sideWindow W .right)

/-- Subtract the physical midpoint and add its chosen residue representative. -/
def nodeShift (U : Window) (c : ℝ) (h : Fld U) : List ℕ → ℝ
  | [] => 0
  | i :: s => integerHeight (nodeWall U c h (i :: s)).level -
      ((nodeState U c h s).2 + (nodeState U c h (i :: s)).2) / 2

abbrev DiskPalmSample (R : ℕ) := (Fld (fieldBall R) × ℝ) × S10.Wall

def nodeSample (R : ℕ) (c : ℝ) (s : List ℕ) (h : Fld (fieldBall R)) :
    DiskPalmSample R :=
  ((h, nodeShift (fieldBall R) c h s), nodeWall (fieldBall R) c h s)

def diskPalmPhase (R : ℕ) (c : ℝ) : Measure (DiskPalmSample R) :=
  Measure.sum fun s : List ℕ =>
    ((gffLaw (fieldBall R) (fun _ => c)).restrict
      {h | s ≠ [] ∧ ActiveNode (fieldBall R) c h s}).map (nodeSample R c s)

def diskPalm (p : Bool) (R : ℕ) : Measure (DiskPalmSample R) :=
  (1 / 2 : ℝ≥0∞) • diskPalmPhase R (diskBoundary p false) +
  (1 / 2 : ℝ≥0∞) • diskPalmPhase R (diskBoundary p true)

def diskEval (R : ℕ) (φ : PlaneTest) (x : DiskPalmSample R) : ℝ :=
  x.1.1 (asTest (fieldBall R) φ) + x.1.2 * mass φ

def sideCharacter (s : Side) (φ : PlaneTest) (W : S10.Wall) : ℂ :=
  charGaussian (W.datum s * mass φ) (greenCov (points (sideWindow W s)) φ φ)

def jointCharacter (φ ψ : PlaneTest) (W : S10.Wall) : ℂ :=
  charGaussian (W.datum .left * mass φ + W.datum .right * mass ψ)
    (greenCov (points (sideWindow W .left)) φ φ +
      greenCov (points (sideWindow W .right)) ψ ψ)

def diskJoint (R : ℕ) (φ ψ : PlaneTest) (x : DiskPalmSample R) : ℂ :=
  cis (diskEval R φ x + diskEval R ψ x)

/-- Replace only the bounded side. The other side is still the actual field. -/
def diskInner (R : ℕ) (φ ψ : PlaneTest) (x : DiskPalmSample R) : ℂ :=
  if pole ∈ x.2.side .left then
    cis (diskEval R φ x) * sideCharacter .right ψ x.2
  else sideCharacter .left φ x.2 * cis (diskEval R ψ x)

def jointDefect (p : Bool) (R : ℕ) (B : Set S10.Wall) (φ ψ : PlaneTest) : ℂ :=
  (∫ x in Prod.snd ⁻¹' B, diskJoint R φ ψ x ∂diskPalm p R) -
    ∫ x in Prod.snd ⁻¹' B, jointCharacter φ ψ x.2 ∂diskPalm p R

def innerDefect (p : Bool) (R : ℕ) (B : Set S10.Wall) (φ ψ : PlaneTest) : ℂ :=
  (∫ x in Prod.snd ⁻¹' B, diskInner R φ ψ x ∂diskPalm p R) -
    ∫ x in Prod.snd ⁻¹' B, jointCharacter φ ψ x.2 ∂diskPalm p R

def DiskIdentity (p : Bool) : Prop :=
  ∀ B : Set S10.Wall, DiskWindow p B → ∀ φ ψ : PlaneTest, Supports B φ ψ →
    Tendsto (fun R => jointDefect p R B φ ψ) atTop (𝓝 0)

def sphereJoint (φ ψ : PlaneTest) (x : PalmSample) : ℂ :=
  cis (liftAtWall x.1.1 x.2 φ + liftAtWall x.1.1 x.2 ψ)

def sphereDefect (Q : Measure WallSample) (B : Set S10.Wall)
    (φ ψ : PlaneTest) : ℂ :=
  (∫ x in Prod.snd ⁻¹' B, sphereJoint φ ψ x ∂wallCampbell Q) -
    ∫ x in Prod.snd ⁻¹' B, jointCharacter φ ψ x.2 ∂wallCampbell Q

end CriticalFK.P1084
