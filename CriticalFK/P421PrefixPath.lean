import CriticalFK.P421Clock
import CriticalFK.P421WeakMoment
import CriticalFK.P162LiteratureInput

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal Classical
namespace CriticalFK.P421
open S08

def pairCoordinate (z : ℝ × ℝ) (a : Fin 2) : ℝ := if a = 0 then z.1 else z.2

def wordSurvives {n : ℕ} (v : Fin n → RawMove) (b : Finset (Fin 2))
    (σ allowance : ℝ) : Prop :=
  ∀ a ∈ b, ∀ j ≤ n, -allowance ≤ σ*pairCoordinate (wordVector v j) a

lemma pairCoordinate_abs_le (z : ℝ × ℝ) (a : Fin 2) : |pairCoordinate z a| ≤ ‖z‖ := by
  rw [Prod.norm_def]
  simp only [Real.norm_eq_abs, pairCoordinate]
  split_ifs
  · exact le_max_left _ _
  · exact le_max_right _ _

lemma wordVector_prefix (w : RawSequence) {j n : ℕ} (hj : j ≤ n) :
    wordVector (fun i : Fin n => w i) j = ∑ i ∈ Finset.range j, rawVector (w i) := by
  rw [wordVector, Fin.sum_univ_eq_sum_range
    (fun i : ℕ => if i < j then rawVector (w i) else 0) n]
  calc
    _ = ∑ i ∈ Finset.range j, if i < j then rawVector (w i) else 0 :=
      (Finset.sum_subset (Finset.range_mono hj) (by
        intro i hi hij
        simp only [Finset.mem_range, not_lt] at hij
        simp [not_lt.mpr hij])).symm
    _ = _ := Finset.sum_congr rfl fun i hi => if_pos (Finset.mem_range.mp hi)

lemma rawSequencePath_coordinate {P : ℝ} (hP : 1 < P) (w : RawSequence)
    (r : ℝ≥0) (a : Fin 2) :
    rawSequencePath P 0 w r a =
      pairCoordinate (∑ i ∈ Finset.range ⌊r / P162.mesh P⌋₊, rawVector (w i)) a / P := by
  fin_cases a <;>
    simp [rawSequencePath, GMCTilings.stepPath, P33.peelingTime_pos hP, GMCTilings.stepFun,
      pairCoordinate, P162.mesh, one_div]

lemma rawSequencePath_prefix {P : ℝ} (hP : 1 < P) (w : RawSequence)
    (r : ℝ≥0) (a : Fin 2) {n : ℕ} (hn : ⌊r / P162.mesh P⌋₊ ≤ n) :
    rawSequencePath P 0 w r a =
      pairCoordinate (wordVector (fun i : Fin n => w i) ⌊r / P162.mesh P⌋₊) a / P := by
  rw [rawSequencePath_coordinate hP, wordVector_prefix w hn]

lemma wordMaximum_partial {n : ℕ} (v : Fin n → RawMove) {j : ℕ} (hj : j ≤ n) :
    ‖wordVector v j‖ ≤ wordMaximum v :=
  Finset.le_sup' (fun k : Fin (n+1) => ‖wordVector v k‖)
    (Finset.mem_univ (⟨j, by omega⟩ : Fin (n+1)))

lemma pairMaximum_raw_le {P : ℝ} (hP : 1 < P) (w : RawSequence) (t : ℝ≥0) :
    pairMaximum (rawSequencePath P 0 w) t ≤
      2*wordMaximum (fun i : Fin ⌊t / P162.mesh P⌋₊ => w i)/P := by
  have hp : 0 < P := by linarith
  have hcoord a : coordinateMaximum (rawSequencePath P 0 w) a t ≤
      wordMaximum (fun i : Fin ⌊t / P162.mesh P⌋₊ => w i)/P := by
    apply P34.sup_le
    intro r hr
    have hle : ⌊r / P162.mesh P⌋₊ ≤ ⌊t / P162.mesh P⌋₊ :=
      Nat.floor_mono (div_le_div_of_nonneg_right hr zero_le)
    dsimp only
    rw [rawSequencePath_prefix hP w r a hle, abs_div, abs_of_pos hp]
    exact div_le_div_of_nonneg_right ((pairCoordinate_abs_le _ _).trans
      (wordMaximum_partial _ hle)) hp.le
  dsimp [pairMaximum]
  rw [mul_div_assoc]
  linarith [hcoord 0, hcoord 1]

lemma rawSequencePath_at_step {P : ℝ} (hP : 1 < P) (w : RawSequence)
    (j : ℕ) (a : Fin 2) {n : ℕ} (hj : j ≤ n) :
    rawSequencePath P 0 w ((j : ℝ≥0)*P162.mesh P) a =
      pairCoordinate (wordVector (fun i : Fin n => w i) j) a/P := by
  have he : ⌊((j : ℝ≥0)*P162.mesh P)/P162.mesh P⌋₊ = j := by
    rw [mul_div_cancel_right₀ _ (P162.mesh_pos hP).ne', Nat.floor_natCast]
  simpa only [he] using rawSequencePath_prefix hP w ((j : ℝ≥0)*P162.mesh P) a (by rwa [he])

lemma wordMaximum_raw_le {P : ℝ} (hP : 1 < P) (w : RawSequence)
    (n : ℕ) (t : ℝ≥0) (hn : (n : ℝ≥0)*P162.mesh P ≤ t) :
    wordMaximum (fun i : Fin n => w i)/P ≤ pairMaximum (rawSequencePath P 0 w) t := by
  have hp : 0 < P := by linarith
  rw [div_le_iff₀ hp]
  apply Finset.sup'_le
  intro j hj
  have hjn : j.val ≤ n := by omega
  have hjt : (j.val : ℝ≥0)*P162.mesh P ≤ t :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hjn) zero_le).trans hn
  have h0 := abs_coordinate_le_maximum (rawSequencePath P 0 w) 0 hjt
  have h1 := abs_coordinate_le_maximum (rawSequencePath P 0 w) 1 hjt
  rw [rawSequencePath_at_step hP w j.val 0 hjn, abs_div, abs_of_pos hp] at h0
  rw [rawSequencePath_at_step hP w j.val 1 hjn, abs_div, abs_of_pos hp] at h1
  have ha := (div_le_iff₀ hp).mp h0
  have hb := (div_le_iff₀ hp).mp h1
  simp only [pairCoordinate, ite_true, one_ne_zero, ite_false] at ha hb
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  dsimp [pairMaximum]
  have hm0 := coordinateMaximum_nonneg (rawSequencePath P 0 w) 0 t
  have hm1 := coordinateMaximum_nonneg (rawSequencePath P 0 w) 1 t
  exact max_le (by nlinarith) (by nlinarith)

lemma wordSurvives_raw {P : ℝ} (hP : 1 < P) (w : RawSequence) (n : ℕ)
    (b : Finset (Fin 2)) (σ u : ℝ) (s : ℝ≥0)
    (hn : ⌊s/P162.mesh P⌋₊ ≤ n)
    (h : wordSurvives (fun i : Fin n => w i) b σ (u*P)) :
    vectorSurvives (rawSequencePath P 0 w) b σ s u := by
  intro a ha r hr
  have hle : ⌊r/P162.mesh P⌋₊ ≤ n :=
    (Nat.floor_mono (div_le_div_of_nonneg_right hr zero_le)).trans hn
  rw [rawSequencePath_prefix hP w r a hle, ← mul_div_assoc]
  rw [le_div_iff₀ (by linarith : 0<P)]
  simpa only [neg_mul] using h a ha _ hle

end CriticalFK.P421
