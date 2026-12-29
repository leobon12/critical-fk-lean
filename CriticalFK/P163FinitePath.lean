import CriticalFK.P162Adapters
import CriticalFK.S08StatementsPeeling

/-! Exact finite-prefix adapters in the Cauchy clock. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P163
open S08 F14

def clockMesh (P : ℝ) : ℝ≥0 := Real.toNNReal (1 / F05.peelingTime P)

lemma clock_pos {P : ℝ} (hP : 1 < P) : 0 < F05.peelingTime P := by
  have := Real.log_pos hP
  have hP0 : 0 < P := by linarith
  unfold F05.peelingTime
  positivity

lemma clockMesh_pos {P : ℝ} (hP : 1 < P) : 0 < clockMesh P :=
  Real.toNNReal_pos.mpr (one_div_pos.mpr (clock_pos hP))

lemma wordVector_prefix (w : RawSequence) (n j : ℕ) :
    wordVector (fun i : Fin n => w i) j =
      ∑ i ∈ Finset.range (min n j), rawVector (w i) := by
  induction n with
  | zero => simp [wordVector]
  | succ n ih =>
    rw [wordVector, Fin.sum_univ_castSucc]
    change wordVector (fun i : Fin n => w i) j +
      (if n < j then rawVector (w n) else 0) = _
    rw [ih]
    by_cases hn : n < j
    · rw [ite_eq_left hn, min_eq_left hn.le, min_eq_left hn, Finset.sum_range_succ]
    · have hj := le_of_not_gt hn
      rw [ite_eq_right hn, add_zero, min_eq_right hj, min_eq_right (hj.trans (Nat.le_succ n))]

lemma floor_clock {P : ℝ} (hP : 1 < P) (h : ℝ≥0) :
    ⌊h / clockMesh P⌋₊ = ⌊F05.peelingTime P * (h : ℝ)⌋₊ := by
  change ⌊((h / clockMesh P : ℝ≥0) : ℝ)⌋₊ = _
  congr 1
  rw [NNReal.coe_div, clockMesh,
    Real.coe_toNNReal _ (one_div_pos.mpr (clock_pos hP)).le]
  field_simp

lemma floor_min_mesh {P : ℝ} (_hP : 1 < P) (s t : ℝ≥0) :
    ⌊min s t / clockMesh P⌋₊ = min ⌊s / clockMesh P⌋₊ ⌊t / clockMesh P⌋₊ := by
  rcases le_total s t with h | h
  · rw [min_eq_left h, min_eq_left (Nat.floor_mono (div_le_div_of_nonneg_right h zero_le))]
  · rw [min_eq_right h, min_eq_right (Nat.floor_mono (div_le_div_of_nonneg_right h zero_le))]

lemma raw_prefix {P : ℝ} (hP : 1 < P) (z : ℝ × ℝ) (h : ℝ≥0) (w : RawSequence) :
    scaledWordPath P z (fun i : Fin ⌊F05.peelingTime P * (h : ℝ)⌋₊ => w i) =
      stopVector h (rawSequencePath P z w) := by
  ext t i
  rw [P162.stopVector_eval]
  have hm := clockMesh_pos hP
  change 0 < Real.toNNReal (1 / F05.peelingTime P) at hm
  simp only [scaledWordPath, rawSequencePath, GMCTilings.stepPath, dite_eq_left hm,
    GMCTilings.stepFun]
  rw [wordVector_prefix]
  change _ = (WithLp.toLp 2 ![z.1 +
    (∑ k ∈ Finset.range ⌊min t h / clockMesh P⌋₊, rawVector (w k)).1 / P,
    z.2 + (∑ k ∈ Finset.range ⌊min t h / clockMesh P⌋₊, rawVector (w k)).2 / P]) i
  rw [floor_min_mesh hP, floor_clock hP h, min_comm ⌊t / clockMesh P⌋₊]
  rfl

lemma measurable_scaledWordPath (P : ℝ) (z : ℝ × ℝ) (n : ℕ) :
    Measurable (scaledWordPath (n := n) P z) := by
  apply (GMCTilings.CadlagPath.measurable_stepPath _).comp
  apply Measurable.of_eval
  intro j
  have hv : Measurable (fun w : Fin n → RawMove => wordVector w j) := by
    apply Finset.measurable_sum
    intro i hi
    exact Measurable.ite (by measurability)
      ((measurable_of_countable rawVector).comp (measurable_pi_apply i)) measurable_const
  exact P162.continuous_pairVector.measurable.comp
    ((measurable_const.add (hv.fst.div_const P)).prodMk
      (measurable_const.add (hv.snd.div_const P)))

lemma raw_prefix_law (h1 : S08.L5_10e) {P : ℝ} (hP : 1 < P)
    (z : ℝ × ℝ) (h : ℝ≥0) :
    (rawWordLaw S03.cStar S03.f S03.gTilde ⌊F05.peelingTime P * (h : ℝ)⌋₊).map
      (scaledWordPath P z) =
    (rawSequenceLaw.map (rawSequencePath P z)).map (stopVector h) := by
  rw [← h1.2.1, Measure.map_map (measurable_scaledWordPath _ _ _)
      (Measurable.of_eval fun _ => measurable_pi_apply _),
    Measure.map_map (P162.measurable_stopVector _) (P162.measurable_rawSequencePath _ _)]
  congr 1
  funext w
  exact raw_prefix hP z h w

#print axioms raw_prefix_law
end CriticalFK.P163
