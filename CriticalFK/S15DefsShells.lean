import CriticalFK.S15DefsExtremal
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-! S15 owns shells and aligned scales (pp. 139–143). Raw geometric data are
unconstrained; admissibility and probabilistic assertions are separate predicates. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.S15

structure Shell where
  center : ℂ
  radius : ℝ
  label : ℤ
  level : ℕ
  deriving DecidableEq

instance : MeasurableSpace Shell :=
  MeasurableSpace.comap (fun s => (s.center, s.radius, s.label, s.level)) inferInstance

structure ShellGeometry where
  inner : ℝ
  outer : ℝ
  clearance : ℝ
  enlargement : ℝ
  gridMesh : ℝ
  base : ℕ
  outerCircle : ℝ
  displacement : ℝ

def ShellGeometry.Valid (g : ShellGeometry) : Prop :=
  0 < g.clearance ∧ g.clearance < g.inner ∧ g.inner < g.outer ∧
  g.outer < g.enlargement ∧ 0 < g.gridMesh ∧
  g.gridMesh < g.clearance / 10 ∧ 2 ≤ g.base ∧
  4 * g.enlargement + g.outer < g.outerCircle

def labelHeight (d : ℝ) (i : ℤ) : ℝ := (i : ℝ) * Real.log 2 + d

def shellBand (g : ShellGeometry) (s : Shell) : Set ℂ :=
  {z | g.inner * s.radius < dist z s.center ∧ dist z s.center < g.outer * s.radius}

def shellHole (g : ShellGeometry) (s : Shell) : Set ℂ :=
  Metric.ball s.center ((g.inner - g.clearance) * s.radius)

def enlargedDisk (g : ShellGeometry) (s : Shell) : Set ℂ :=
  Metric.ball s.center (g.enlargement * s.radius)

def Aligned (g : ShellGeometry) (H : ℂ → ℝ → ℝ) (U : ℝ) (s : Shell) : Prop :=
  0 < s.radius ∧
  |H s.center (g.outerCircle * s.radius) + 2 * Real.log s.radius +
    labelHeight g.displacement s.label| ≤ U

def OverlapAtMost (g : ShellGeometry) (M : ℕ) (S : Finset Shell) : Prop :=
  ∀ (i : ℤ) (z : ℂ), (S.filter (fun s : Shell => s.label = i ∧ z ∈ enlargedDisk g s)).card ≤ M

def ShellCoverage (g : ShellGeometry) (K : Set ℂ) (β a : ℝ) (N : ℕ)
    (G : Finset ℤ) (success : Shell → Prop) (S : Finset Shell) : Prop :=
  (∀ s ∈ S, s.label ∈ G ∧ 0 < s.radius ∧ s.radius ≤ Real.exp (-a * N) ∧ success s) ∧
  ∀ x ∈ K, β * N ≤ ((S.filter (fun s => x ∈ shellHole g s)).card : ℝ)

def GoodLabels (α : ℝ) (N : ℕ) (G : Finset ℤ) : Prop :=
  (∀ i ∈ G, (N : ℤ) ≤ i ∧ i ≤ 2 * N) ∧ α * N ≤ G.card

/-- The first sampled hit, totalized by the starting index if no hit exists.
All uses of this default must separately require `HitExists`. -/
def HitExists (X : ℕ → ℝ) (j₀ : ℕ) (b : ℝ) : Prop := ∃ j, j₀ ≤ j ∧ b ≤ X j

def firstHit (X : ℕ → ℝ) (j₀ : ℕ) (b : ℝ) : ℕ :=
  if h : HitExists X j₀ b then Nat.find h else j₀

def increment (X : ℕ → ℝ) (j : ℕ) : ℝ := X (j + 1) - X j

def centeredWalk (T : ℝ) (H : ℕ → ℝ) (j : ℕ) : ℝ := 2 * T * j - H j

def DelayedHit (X : ℕ → ℝ) (j₀ L : ℕ) (τ W : ℝ) : Prop :=
  HitExists X j₀ τ ∧ ∀ j, j₀ ≤ j → j + L < firstHit X j₀ τ → X j < τ - W

/-- List the distinct first-hit times, so multiple labels at one jump form one clump. -/
def clumpLeaders (X : ℕ → ℝ) (j₀ : ℕ) (d : ℝ) (G : Finset ℤ) : Finset ℕ :=
  (G.filter (fun i => HitExists X j₀ (labelHeight d i))).image
    (fun i => firstHit X j₀ (labelHeight d i))

def perimeterUnit (j : ℕ) : ℝ := 2 ^ j

def backwardUnit (j i : ℕ) : ℝ := 2 ^ ((j : ℤ) - i)

theorem labelHeight_zero (d : ℝ) : labelHeight d 0 = d := by simp [labelHeight]
theorem perimeterUnit_zero : perimeterUnit 0 = 1 := by simp [perimeterUnit]
theorem centeredWalk_zero (T : ℝ) (H : ℕ → ℝ) : centeredWalk T H 0 = -H 0 := by
  simp [centeredWalk]
theorem firstHit_spec {X : ℕ → ℝ} {j₀ : ℕ} {b : ℝ} (h : HitExists X j₀ b) :
    j₀ ≤ firstHit X j₀ b ∧ b ≤ X (firstHit X j₀ b) := by
  simp only [firstHit, dif_pos h]
  exact Nat.find_spec h

theorem clumpLeaders_empty (X : ℕ → ℝ) (j₀ : ℕ) (d : ℝ) :
    clumpLeaders X j₀ d ∅ = ∅ := by simp [clumpLeaders]
end CriticalFK.S15
