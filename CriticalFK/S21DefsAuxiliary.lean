import CriticalFK.S21DefsCounting

noncomputable section
open scoped BigOperators ENNReal Topology Classical
namespace CriticalFK.S21

def interleaved {n : ℕ} (side : Fin n → Fin 2) (left right : Fin n → ℤ) :
    Fin n → Fin 2 × ℤ := fun i =>
  let k := (Finset.univ.filter fun j : Fin n => j < i ∧ side j = side i).card
  (side i, ((List.ofFn (if side i = 0 then left else right))[k]?).getD 0)

/-- Greedy width-ordered deletion. Equal widths are ordered by label. -/
def greedyDepths {m : ℕ} (x w : Fin m → ℝ) (M : ℝ) : List (Fin m) :=
  ((List.ofFn (fun i : Fin m => i)).mergeSort fun i j =>
    decide (w i < w j ∨ (w i = w j ∧ i ≤ j))).foldl
      (fun kept i => if ∀ k ∈ kept, M * w i < |x i - x k|
        then kept ++ [i] else kept) []
def retainedDepths {m : ℕ} (x w : Fin m → ℝ) (M : ℝ) : Finset (Fin m) :=
  (greedyDepths x w M).toFinset
def precedingGap {m : ℕ} (x : Fin m → ℝ) (S : Finset (Fin m)) (i : Fin m) : ℝ :=
  let A := S.filter fun k => x k < x i
  x i - if h : A.Nonempty then A.sup' h x else 0

/-- Counts by kind and by fixed seed; unavailable starts are not renumbered. -/
def chargesFor {d : ℕ} (c : AuxiliarySpecification d) (seed : Fin (2 * d))
    (path : Fin (2 * d + 1)) (kind : AuxiliaryKind) : List (AuxiliaryCharge d) :=
  c.charges.filter fun q => q.tag.seed = seed ∧ q.tag.path = path ∧ q.tag.kind = kind

def selectedBase {n m : ℕ} (D : EqualityData n m) (s : Scales) (j : ℕ)
    (v : Fin n) (qualifies : Fin n → Bool) : Option (Fin n) :=
  let S := D.bases.filter fun e => qualifies e ∧
    D.component (s.r j) j (D.leaves.node (s.r j) e) = v
  if h : S.Nonempty then some (S.min' h) else none

def coveredSingletons {n m : ℕ} (D : EqualityData n m) (s : Scales)
    (j : ℕ) (covered : Fin n → Bool) : Finset (Fin n) :=
  (D.singletons (s.r j) j).filter fun v => ∃ e ∈ D.bases,
    covered e = true ∧ D.component (s.r j) j (D.leaves.node (s.r j) e) = v

example : interleaved (fun _ : Fin 1 => 0) (fun _ => 7) (fun _ => 11) 0 = (0, 7) := by
  simp [interleaved]
example (M : ℝ) : retainedDepths (Fin.elim0 : Fin 0 → ℝ) Fin.elim0 M = ∅ := by
  simp [retainedDepths, greedyDepths]
example (x : Fin 1 → ℝ) : precedingGap x {0} 0 = x 0 := by
  simp [precedingGap]

end CriticalFK.S21
