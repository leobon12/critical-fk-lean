import CriticalFK.P163SequenceLaws
import CriticalFK.P163WordLengths
import CriticalFK.P160Chain
import CriticalFK.P165Walk

/-! The exact cylinder laws exclude inadmissible surviving words. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P163
open S08 F14

lemma before_eq_run {b : SideLengths} {w : PeelingSequence} {n : ℕ}
    (a : Fin n → Step) (ha : ∀ i : Fin n, w i = some (a i)) :
    beforeLengths b w n = runLengths b (List.ofFn a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      have hl : w n = some (a (Fin.last n)) := ha (Fin.last n)
      rw [P165.before_succ, ih (fun i => a i.castSucc) (fun i => ha i.castSucc),
        hl, List.ofFn_succ_last, runLengths_append]
      simp [runLengths]

lemma valid_cylinders (h : S08.L5_10b) (b : SideLengths) :
    ∀ᵐ w ∂peelingSequenceLaw b, ∀ n (a : Fin n → Step),
      (∀ i : Fin n, w i = some (a i)) → (runLengths b (List.ofFn a)).isSome := by
  have := countable_step
  refine ae_all_iff.mpr fun n => ae_all_iff.mpr fun a => ?_
  by_cases hv : (runLengths b (List.ofFn a)).isSome
  · exact .of_forall fun _ _ => hv
  · have hz := (h.2.2.1 b).2.2 n a
    rw [P160.mass_inadmissible _ _ hv] at hz
    have hc : ∀ᵐ w ∂peelingSequenceLaw b, ¬ (∀ i : Fin n, w i = some (a i)) := by
      rw [ae_iff]
      simpa only [not_not] using hz
    exact hc.mono fun _ hn hh => (hn hh).elim

theorem sequence_valid (h : S08.L5_10b) (b : SideLengths) :
    ∀ᵐ w ∂peelingSequenceLaw b, ∀ i, (w i).isSome →
      ∃ c, beforeLengths b w i = some c := by
  filter_upwards [valid_cylinders h b, (h.2.2.1 b).2.1] with w hv hab
  intro i hi
  have hs : w ∈ survives i := by
    intro j
    cases hj : w j with
    | none => have := hab j i j.isLt.le hj; simp [this] at hi
    | some a => simp [hj]
  have ha : ∀ j : Fin i, w j = some (wordRead i w j) := by
    intro j
    have hj := hs j
    cases hw : w j with
    | none => simp [hw] at hj
    | some a => simp [wordRead, hw]
  have hh := hv i (wordRead i w) ha
  rw [← before_eq_run _ ha] at hh
  cases he : beforeLengths b w i with
  | none => simp [he] at hh
  | some c => exact ⟨c, rfl⟩

#print axioms sequence_valid
end CriticalFK.P163
