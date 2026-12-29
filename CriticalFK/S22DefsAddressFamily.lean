import CriticalFK.S22DefsIntegrationWeights
import CriticalFK.S21DefsAuxiliary

/-! Data-only interface for the S21 code-to-integral enumeration. It retains
the actual address syntax and actual raw integrals, rather than an arbitrary
function called a probability. There are no bound or convergence fields.
The designated S21 enumeration is an external argument until its reader exists. -/
noncomputable section
open scoped BigOperators ENNReal Classical
namespace CriticalFK.S22

structure AddressFamily where
  d : ℕ
  R : ℕ
  scales : ℕ → S21.Scales
  leaves : ℕ → ℕ
  tags : ℕ → ℕ
  offsets : ℕ → ℕ
  depth : (n : ℕ) → Fin (leaves n) → ℕ
  keep : (n : ℕ) → Finset (S21.AddressCode R (scales n).J (leaves n) (tags n) (offsets n))
  assignments : (n : ℕ) →
    S21.AddressCode R (scales n).J (leaves n) (tags n) (offsets n) → ℕ
  rows : ℕ → ℕ
  chunks : ℕ → ℕ
  windows : ℕ → ℕ
  forced : ℕ → ℕ
  horizon : ℕ → ℕ
  plan : (n : ℕ) → (c : S21.AddressCode R (scales n).J (leaves n) (tags n) (offsets n)) →
    Fin (assignments n c) → IntegrationPlan (leaves n) (rows n) (chunks n)
      (windows n) (forced n) (horizon n)
  auxiliary : (n : ℕ) →
    (c : S21.AddressCode R (scales n).J (leaves n) (tags n) (offsets n)) →
    Fin (assignments n c) → S21.AuxiliarySpecification d
  covered : (n : ℕ) →
    (c : S21.AddressCode R (scales n).J (leaves n) (tags n) (offsets n)) →
    Fin (assignments n c) → ℕ → Fin (leaves n) → Bool

abbrev AddressFamily.Code (F : AddressFamily) (n : ℕ) :=
  S21.AddressCode F.R (F.scales n).J (F.leaves n) (F.tags n) (F.offsets n)

def AddressFamily.V (F : AddressFamily) (n : ℕ) (c : F.Code n) : ℝ :=
  Real.log F.R * c.total (F.depth n)

def AddressFamily.mass (F : AddressFamily) (lambda A a Cpath Cshell : ℝ)
    (n : ℕ) (c : F.Code n) : ℝ≥0∞ :=
  ∑ i, (F.plan n c i).mass A a * S21.auxiliaryBound lambda (Real.log F.R)
    Cpath Cshell (F.auxiliary n c i).entries (F.auxiliary n c i).K

/-- Uniform deterministic lower cost over all exact representatives. Empty
assignment sets are given cost zero; their integrated mass is zero. -/
def AddressFamily.cost (F : AddressFamily) (lambda : ℝ) (n : ℕ) (c : F.Code n) : ℝ :=
  if F.assignments n c = 0 then 0 else sInf (Set.range fun i : Fin (F.assignments n c) =>
    let D := (F.plan n c i).equalities
    let s := F.scales n
    s.g * ∑ j ∈ Finset.range (s.J+1),
      ((D.v (s.r j) j : ℝ)-D.c (s.r j) j+lambda*D.v (s.r j) j+
        (3/2:ℝ)*lambda*(S21.coveredSingletons D s j (F.covered n c i j)).card))

def AddressFamily.countMass (F : AddressFamily) (lambda A a Cpath Cshell : ℝ)
    (n v : ℕ) : ℝ≥0∞ :=
  ∑ c ∈ (F.keep n).filter (fun c => c.total (F.depth n) = v),
    F.mass lambda A a Cpath Cshell n c

def AddressFamily.gain (F : AddressFamily) (lambda θ : ℝ) (n : ℕ) (c : F.Code n) : ℝ :=
  if F.assignments n c = 0 then 0 else sInf (Set.range fun i : Fin (F.assignments n c) =>
    (F.plan n c i).profit + (F.plan n c i).shellProfit lambda θ)

def AddressFamily.mainMass (F : AddressFamily) (A a : ℝ) (n : ℕ) (c : F.Code n) : ℝ≥0∞ :=
  ∑ i, (F.plan n c i).mass A a

example (F : AddressFamily) (n : ℕ) (c : F.Code n) (lambda A a Cp Cs : ℝ)
    (h : F.assignments n c = 0) : F.mass lambda A a Cp Cs n c = 0 := by
  haveI : IsEmpty (Fin (F.assignments n c)) := ⟨fun i => by have := i.isLt; omega⟩
  simp [AddressFamily.mass]
example (F : AddressFamily) (n : ℕ) (c : F.Code n) (lambda : ℝ)
    (h : F.assignments n c = 0) : F.cost lambda n c = 0 := by simp [AddressFamily.cost, h]
example (F : AddressFamily) (n v : ℕ) (lambda A a Cp Cs : ℝ)
    (h : F.keep n = ∅) : F.countMass lambda A a Cp Cs n v = 0 := by
  simp [AddressFamily.countMass, h]

end CriticalFK.S22
