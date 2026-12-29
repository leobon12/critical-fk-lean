import CriticalFK.P578Sums
import CriticalFK.P393
import CriticalFK.P509Words

/-! Words of marked moves and words of raw moves: masses, heights, and forgetting the end
of a word. -/
noncomputable section
open MeasureTheory Set
open scoped Classical BigOperators ENNReal
namespace CriticalFK.P1500
open CriticalFK.I01 CriticalFK.P578

def raw (m : Move) : S08.RawMove := S08.forgetStep m.1

/-- Forgetting marks and fillings gives the raw move law. -/
theorem forget_law : S20.markedContentLaw.map raw = P33.moveLaw P33.rawWeight := by
  refine Measure.ext_of_singleton fun a => ?_
  have hm : Measurable raw := measurable_of_countable _
  have h := tsum_moves (fun m => if raw m = a then 1 else 0)
  have h1 : ∑' m, moveMass m * (if raw m = a then 1 else 0) =
      S20.markedContentLaw (raw ⁻¹' {a}) := by
    rw [← Measure.tsum_indicator_apply_singleton _ _ (.of_discrete)]
    refine tsum_congr fun m => ?_
    by_cases hh : raw m = a
    · rw [ite_eq_left hh, mul_one, indicator_of_mem (by exact hh)]; rfl
    · rw [ite_eq_right hh, mul_zero, indicator_of_notMem (by exact hh)]
  rw [Measure.map_apply hm (measurableSet_singleton a), ← h1, h, P33.moveLaw_singleton]
  refine Eq.trans (tsum_congr fun g => ?_) (P509.marks_sum a)
  have hg : ∀ D, raw (g,⟨g.child,D⟩) = S08.forgetStep g := fun _ => rfl
  simp only [hg]
  have := P397.disk_probability g.child
  by_cases hh : S08.forgetStep g = a
  · simp only [hh, ite_true, lintegral_const, measure_univ, mul_one]; rfl
  · simp only [hh, ite_false, lintegral_const, zero_mul, mul_zero]

/-- A sum over the marked words of one length is a mass of independent marked moves. -/
theorem sum_words (n : ℕ) (Q : List Move → Prop) :
    ∑' w : List Move, (if w.length = n ∧ Q w then wordMass w else 0) =
      Measure.pi (fun _ : Fin n => S20.markedContentLaw) {v | Q (List.ofFn v)} := by
  have hsupp : Function.support (fun w : List Move =>
      if w.length = n ∧ Q w then wordMass w else 0) ⊆
      Set.range (List.ofFn : (Fin n → Move) → List Move) := by
    intro u hu
    have h : u.length = n := by
      by_contra h; exact hu (ite_eq_right fun h' => h h'.1)
    subst h
    exact ⟨u.get, List.ofFn_get u⟩
  rw [← List.ofFn_injective.tsum_eq hsupp,
    ← Measure.tsum_indicator_apply_singleton _ _ (.of_discrete)]
  refine tsum_congr fun v => ?_
  by_cases h : Q (List.ofFn v)
  · rw [ite_eq_left ⟨List.length_ofFn, h⟩, indicator_of_mem (by exact h), Measure.pi_singleton,
      wordMass, List.map_ofFn, List.prod_ofFn]
    rfl
  · rw [ite_eq_right (fun h' => h h'.2), indicator_of_notMem (by exact h)]

theorem sum_length (n : ℕ) :
    ∑' w : List Move, (if w.length = n then wordMass w else 0) = 1 := by
  have h := sum_words n (fun _ => True)
  simp only [and_true] at h
  rw [h]
  exact measure_univ

theorem take_sum {M : Type*} [AddCommMonoid M] {X : Type*} (h : X → M) (n : ℕ) (v : Fin n → X)
    (j : ℕ) : (((List.ofFn v).take j).map h).sum = ∑ i : Fin n, if i.val < j then h (v i) else 0 := by
  induction n generalizing j with
  | zero => simp
  | succ n ih =>
    cases j with
    | zero => simp
    | succ j =>
      rw [List.ofFn_succ, List.take_succ_cons, List.map_cons, List.sum_cons, ih, Fin.sum_univ_succ]
      simp

theorem wsum_eq {n : ℕ} (v : Fin n → Move) (j : ℕ) (a : Fin 2) :
    wsum ((List.ofFn v).take j) a = S20.integerHeight (fun i => raw (v i)) j a := by
  unfold wsum S20.integerHeight
  rw [take_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i.val < j <;> by_cases ha : a = 0 <;> simp [hi, ha, raw]

/-- The raw words in a box have the mass of the marked words in this box. -/
theorem raw_le (n : ℕ) (K : ℝ) :
    P33.wordLaw P33.rawWeight n {u | ∀ j ≤ n, ‖S08.wordVector u j‖ ≤ K} ≤
      ∑' w : List Move, if w.length = n ∧ Stays w K then wordMass w else 0 := by
  have hm : ∀ _ : Fin n, AEMeasurable raw S20.markedContentLaw :=
    fun _ => (measurable_of_countable _).aemeasurable
  have : IsProbabilityMeasure (S20.markedContentLaw.map raw) := P397.map_probability
    (measurable_of_countable _).aemeasurable
  rw [sum_words, P33.wordLaw, ← forget_law, ← Measure.pi_map_pi hm,
    Measure.map_apply (measurable_of_countable _) (.of_discrete)]
  refine measure_mono fun v hv j hj a => ?_
  rw [List.length_ofFn] at hj
  have h := hv j hj
  rw [P393.vector_eq_height, norm_prod_le_iff] at h
  rw [wsum_eq]
  fin_cases a
  · exact h.1
  · exact h.2

/-- Forgetting the end of a word. -/
theorem shorter {n N : ℕ} (h : n ≤ N) (K : ℝ) :
    ∑' w : List Move, (if w.length = N ∧ Stays w K then wordMass w else 0) ≤
      ∑' w : List Move, if w.length = n ∧ Stays w K then wordMass w else 0 := by
  let F : List Move × List Move → ℝ≥0∞ := fun q =>
    (if q.1.length = n ∧ Stays q.1 K then wordMass q.1 else 0) *
      (if q.2.length = N - n then wordMass q.2 else 0)
  have h1 : ∑' q, F q = ∑' w : List Move, if w.length = n ∧ Stays w K then wordMass w else 0 := by
    rw [ENNReal.tsum_prod']
    simp only [F, ENNReal.tsum_mul_left, sum_length, mul_one]
  rw [← h1]
  have hinj : Function.Injective fun w : List Move => (w.take n, w.drop n) := by
    intro u v huv
    simp only [Prod.mk.injEq] at huv
    rw [← List.take_append_drop n u, huv.1, huv.2, List.take_append_drop]
  refine le_trans (ENNReal.tsum_le_tsum fun w => ?_) (ENNReal.tsum_comp_le_tsum_of_injective hinj F)
  by_cases hw : w.length = N ∧ Stays w K
  · have a1 : (w.take n).length = n := by rw [List.length_take]; omega
    have a2 : Stays (w.take n) K := by
      intro j hj a
      rw [a1] at hj
      rw [List.take_take, min_eq_left hj]
      exact hw.2 j (by omega) a
    have a3 : (w.drop n).length = N - n := by rw [List.length_drop, hw.1]
    rw [ite_eq_left hw]
    simp only [F]
    rw [ite_eq_left ⟨a1,a2⟩, ite_eq_left a3, ← wordMass_append, List.take_append_drop]
  · rw [ite_eq_right hw]; exact zero_le

end CriticalFK.P1500
