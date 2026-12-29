import CriticalFK.S03DefsKernels

/-! Generic finite-hole conditioning interface. S08 owns the actual adaptive
exploration and its slot operations; this file introduces no second exploration.
Countable skeletons may include the stopping time and exposed random choices. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical
namespace CriticalFK.S03

abbrev Fillings {j : ℕ} (p : Fin j → ℕ) := ∀ i, Disk (p i)

def fillingLaw {j : ℕ} (p : Fin j → ℕ) (x : ℝ) : Measure (Fillings p) :=
  Measure.pi (fun i => boltzmannDisk (p i) x)

def fillingVolume {j : ℕ} {p : Fin j → ℕ} (D : Fillings p) : ℕ :=
  ∑ i, diskVolume (D i)

def exactFillingLaw {j : ℕ} (p : Fin j → ℕ) (x : ℝ) (N : ℤ) : Measure (Fillings p) :=
  let μ := (fillingLaw p x).restrict {D | (fillingVolume D : ℤ) = N}
  (μ univ)⁻¹ • μ

/-- Conditional law on a countable skeleton fiber; no choice on null fibers
is claimed to be uniquely determined by conditioning. -/
def skeletonConditional {S : Type} [MeasurableSpace S]
    {j : S → ℕ} {p : ∀ s, Fin (j s) → ℕ}
    (μ : Measure (Σ s, Fillings (p s))) (s : S) : Measure (Fillings (p s)) :=
  (μ {q | q.1 = s})⁻¹ • μ.comap (Sigma.mk s)

example {j : ℕ} (p : Fin j → ℕ) (x : ℝ) :
    fillingLaw p x = Measure.pi (fun i => boltzmannDisk (p i) x) := rfl
example (D : Fillings (fun i : Fin 0 => i.elim0)) : fillingVolume D = 0 := by
  simp [fillingVolume]
end CriticalFK.S03
