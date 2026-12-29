import CriticalFK.S03DefsTutte
import CriticalFK.S03DefsKernels

/-! Statement ledger in paper order. No declaration in this file is an axiom.
All imports used as objects are total; no unproved probability instance is used. -/
noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology ENNReal Classical
namespace CriticalFK.S03

/-- U3.units, p.27. Critical fugacity and perimeter/volume units, with initial
zero scales excluded from positivity. from: E1.1 (units only). -/
def U3_units : Prop :=
  0 < X ∧ 0 < cStar ∧ X^2 = 1/32 ∧ cStar^2 = 8 ∧ cStar*X = 1/2 ∧
  (∀ n : ℕ, 2 ≤ n → 0 < B n ∧ 0 < v n) ∧
  Tendsto B atTop atTop ∧ Tendsto (fun n : ℕ => B n / n) atTop (𝓝 0) ∧
  Tendsto v atTop (𝓝 0) ∧
  StrictAntiOn (fun p : ℝ => log p ^ 2 / p^2) (Ioi (exp 1))

/-- U3.tutte, pp.27–28. The actual occurrence permutation construction is an
invertible, weight-preserving encoding of ST1 maps. Its loops are the flag
interfaces and every triangle consists of two flags. from: E1.1, U3_units. -/
def U3_tutte : Prop :=
  (∀ n : ℕ+, ∃ e : ST1.F n ≃ {T : ColoredSphere // sphereVolume T = 2*(n:ℕ)},
    ∀ M, TutteRelation (ST1.representative M) (e M).val ∧
      sphereLoops (e M).val = ST1.ell (ST1.representative M).1.val (ST1.representative M).2) ∧
  (∀ (n : ℕ+) (M : ST1.Decorated n),
    ST1.interfaceCount M.1.val M.2 = ST1.ell M.1.val M.2 ∧
    (ST1.ell M.1.val M.2 : ℤ) =
      2*(ST1.k M.1.val M.2 : ℤ) + M.2.card - ST1.vertexCount M.1.val ∧
    ∀ L : ST1.Interface M.1.val M.2,
      0 < bluePerimeter M L + redPerimeter M L ∧
      (Finset.univ.filter (fun t : ST1.Flag n =>
        (ST1.interfaceGraph M.1.val M.2).connectedComponentMk t = L)).card =
        2*(bluePerimeter M L + redPerimeter M L) ∧
      Nonempty (ST1.LoopCircle ≃ₜ ST1.interfaceTrace M.1.val M.2 L))

/-- U3.disk, p.28. The occurrence disk model has finite integer coefficients,
unique prescribed-boundary coloring and the singleton zero disk. Every disk
statistic is discrete measurable. Positivity/finiteness at X is U3_criticalDisk.
from: U3_tutte. -/
def U3_disk : Prop :=
  (∀ p N : ℕ, ∃ a : ℕ, diskCoefficient p N = a) ∧
  (∀ p : ℕ, Countable (Disk p) ∧ Measurable (@diskVolume p) ∧ Measurable (@diskLoops p)) ∧
  (∀ D : Disk 0, D = pointDisk) ∧
  (∀ x : ℝ, diskPartition 0 x = 1 ∧ boltzmannDisk 0 x = Measure.dirac pointDisk) ∧
  (∀ (e : ℕ+) (p : ℕ) (T : ST1.Decorated e), IsDisk p T →
    ∃! col : ST1.Dart e → Bool, IsColoring T col ∧
      ∀ a ∈ faceDarts T.1 (faceOf T.1 (ST1.root e)), col a = true) ∧
  (∀ (e : ℕ+) (p : ℕ) (T U : ST1.Decorated e), ST1.Isom T U →
    (IsDisk p T ↔ IsDisk p U) ∧ (IsColoredSphere T ↔ IsColoredSphere U) ∧
      loopCount T = loopCount U) ∧
  (∀ p : ℕ, ∀ x : ℝ, 0 ≤ x →
    diskPartition p x = ∑' N : ℕ, diskCoefficient p N * ENNReal.ofReal x ^ N)

/-- E3.2, p.28. Slitting the occupied root is a bijection after removing the
bridge-only disk, and the coefficient identity has exactly the factor one half.
from: U3_tutte, U3_disk, E1.1. -/
def E3_2 : Prop :=
  (∃ e : {D : Disk 2 // 0 < diskVolume D} ≃
      (Σ n : ℕ+, {M : ST1.F n //
        (ST1.root n).1 ∈ (ST1.representative M).2}),
    ∀ D, diskVolume D.val = 2*((e D).1 : ℕ) ∧
      diskLoops D.val = ST1.ell (ST1.representative (e D).2.val).1.val
        (ST1.representative (e D).2.val).2) ∧
  diskCoefficient 2 0 = 1 ∧
  (∀ n : ℕ, 0 < n → diskCoefficient 2 (2*n) = ENNReal.ofReal (Z n / 2)) ∧
  (∀ n : ℕ, diskCoefficient 2 (2*n+1) = 0) ∧
  (∀ x : ℝ, 0 ≤ x → x ≤ X →
    F 2 x = 1 + (1/2)*∑' n : ℕ, Z n*x^(2*n))

/-- U3.gasketWeights, pp.28–29. An outer-base-rooted ring has the stars-and-bars
count, loop factor two and an opposite-color disk filling. The root is a base,
not a link; no necklace division or extra disk color factor is present.
from: U3_tutte, U3_disk. -/
def U3_gasketWeights : Prop :=
  (∀ j l : ℕ, 0 < j →
    Nat.card {w : RingWord j l // ∀ i : Fin (j+l), i.val = 0 → w.val i = true} =
      Nat.choose (j+l-1) l) ∧
  (∀ j : ℕ, 0 < j → ∀ x : ℝ, 0 ≤ x → x ≤ X →
    gasketWeight j x ≠ ⊤ ∧
    g j x = 2 * ∑' l : ℕ, (Nat.choose (j+l-1) l : ℝ)*x^(j+l)*F l x)

/-- E3.3, p.29. Exact Tutte recursion with ordered bridge children and all
positive face degrees. Repair: `range (p-1)` is empty at p=1, and p=0 is excluded.
The extended-valued identity also applies before convergence.
from: U3_gasketWeights, U3_disk. -/
def E3_3 : Prop :=
  (∀ p : ℕ, 1 ≤ p → ∀ x : ℝ, 0 ≤ x →
    diskPartition p x =
      (∑ i ∈ Finset.range (p-1), diskPartition i x * diskPartition (p-2-i) x) +
      ∑' j : ℕ, gasketWeight (j+1) x * diskPartition (p+j-1) x) ∧
  (∀ p : ℕ, 1 ≤ p → ∀ x : ℝ, 0 ≤ x → x ≤ X →
    F p x = (∑ i ∈ Finset.range (p-1), F i x * F (p-2-i) x) +
      ∑' j : ℕ, g (j+1) x * F (p+j-1) x)

/-- Additional explicit normalization obligation. No probability proof is stored
in the Boltzmann definition. from: U3_disk, U3_criticalDisk. -/
def boltzmann_probability : Prop := ∀ p : ℕ, ∀ x : ℝ, 0 < x → x ≤ X →
  0 < diskPartition p x ∧ diskPartition p x ≠ ⊤ ∧
  IsProbabilityMeasure (boltzmannDisk p x) ∧
  ∀ D : Disk p, boltzmannDisk p x {D} = diskWeight x D / diskPartition p x
end CriticalFK.S03
