import CriticalFK.F14ProductSums
import Mathlib.Analysis.SpecificLimits.Basic

namespace CriticalFK.F14
open scoped ENNReal

/-- Stars and bars, with the final bar omitted. -/
def encodeRuns (x : ℕ × List ℕ) : List Bool :=
  List.replicate x.1 false ++ x.2.flatMap (fun n => true :: List.replicate n false)

def decodeRuns : List Bool → ℕ × List ℕ
  | [] => (0, [])
  | false :: bs => let x := decodeRuns bs; (x.1 + 1, x.2)
  | true :: bs => let x := decodeRuns bs; (0, x.1 :: x.2)

theorem decodeRuns_replicate (n : ℕ) (bs : List Bool) :
    decodeRuns (List.replicate n false ++ bs) =
      (n + (decodeRuns bs).1, (decodeRuns bs).2) := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, decodeRuns, ih, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem decode_encode_runs (x : ℕ × List ℕ) : decodeRuns (encodeRuns x) = x := by
  rcases x with ⟨n, ns⟩
  induction ns generalizing n with
  | nil => simpa [encodeRuns, decodeRuns] using decodeRuns_replicate n []
  | cons j js ih =>
    simp only [encodeRuns, List.flatMap_cons, List.cons_append]
    rw [decodeRuns_replicate]
    change (n + 0, (decodeRuns (encodeRuns (j, js))).1 ::
      (decodeRuns (encodeRuns (j, js))).2) = (n, j :: js)
    rw [ih]
    simp

theorem encode_decode_runs (bs : List Bool) : encodeRuns (decodeRuns bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases b with
    | false =>
      simpa only [decodeRuns, encodeRuns, List.replicate_succ, List.cons_append] using
        congrArg (false :: ·) ih
    | true =>
      simpa only [decodeRuns, encodeRuns, List.replicate_zero, List.nil_append,
        List.flatMap_cons, List.cons_append] using congrArg (true :: ·) ih

def dualRuns (x : ℕ × List ℕ) : ℕ × List ℕ :=
  decodeRuns ((encodeRuns x).map Bool.not)

theorem dualRuns_involutive : Function.Involutive dualRuns := by
  intro x
  simp only [dualRuns, encode_decode_runs, List.map_map]
  simpa [Function.comp_def] using decode_encode_runs x

def dualRunsEquiv : (ℕ × List ℕ) ≃ (ℕ × List ℕ) :=
  ⟨dualRuns, dualRuns, dualRuns_involutive, dualRuns_involutive⟩

theorem decodeRuns_counts (bs : List Bool) :
    (decodeRuns bs).1 + (decodeRuns bs).2.sum = bs.count false ∧
      (decodeRuns bs).2.length = bs.count true := by
  induction bs with
  | nil => simp [decodeRuns]
  | cons b bs ih =>
    cases b <;> simp [decodeRuns, List.count_cons] at * <;> omega

theorem dualRuns_counts (x : ℕ × List ℕ) :
    (dualRuns x).1 + (dualRuns x).2.sum = x.2.length ∧
      (dualRuns x).2.length = x.1 + x.2.sum := by
  have h := decodeRuns_counts ((encodeRuns x).map Bool.not)
  have hx := decodeRuns_counts (encodeRuns x)
  rw [decode_encode_runs] at hx
  have hf (bs : List Bool) : (bs.map Bool.not).count false = bs.count true ∧
      (bs.map Bool.not).count true = bs.count false := by
    induction bs with
    | nil => simp
    | cons b bs ih => cases b <;> simp [List.count_cons, ih]
  rw [(hf _).1, (hf _).2] at h
  exact ⟨h.1.trans hx.2.symm, h.2.trans hx.1.symm⟩

noncomputable def runWeight (runs : List ℕ) : ℝ≥0∞ :=
  (2⁻¹ : ℝ≥0∞) ^ (runs.length + runs.sum)

theorem runWeight_dual (x : ℕ × List ℕ) :
    runWeight ((dualRuns x).1 :: (dualRuns x).2) = runWeight (x.1 :: x.2) := by
  obtain ⟨h₁, h₂⟩ := dualRuns_counts x
  unfold runWeight
  congr 1
  simp only [List.length_cons, List.sum_cons]
  omega

/-- Exchanging stars and bars exchanges inner perimeter and outer length minus one. -/
theorem sum_run_duality (f : ℕ → ℝ≥0∞) :
    (∑' n : ℕ, ∑' ns : List ℕ, runWeight (n :: ns) * f (n + ns.sum)) =
      ∑' n : ℕ, ∑' ns : List ℕ, runWeight (n :: ns) * f ns.length := by
  rw [← ENNReal.tsum_prod, ← ENNReal.tsum_prod]
  have h := dualRunsEquiv.tsum_eq
    (fun x : ℕ × List ℕ => runWeight (x.1 :: x.2) * f (x.1 + x.2.sum))
  calc
    _ = ∑' x : ℕ × List ℕ,
        runWeight ((dualRuns x).1 :: (dualRuns x).2) *
          f ((dualRuns x).1 + (dualRuns x).2.sum) := h.symm
    _ = _ := tsum_congr fun x => by rw [runWeight_dual, (dualRuns_counts x).1]

end CriticalFK.F14
