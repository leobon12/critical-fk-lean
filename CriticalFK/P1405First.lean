import CriticalFK.P1431Short
import CriticalFK.P1430First

/-! Marginals of the first stage of a reference block: the word of one retained sweep, the count of
one retained chunk. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1405
open I01 P1298

/-- Undecorated word of a sweep in a first stage. -/
def rawWord {s t : ℕ} (a : ReferenceRaw s t) (i : Fin s) : List S08.RawMove :=
  List.ofFn fun k => (a.1.2 i k).1

/-- Decorated words of one sweep, weighted by a function of the undecorated word. -/
theorem word_marginal (g : List S08.RawMove → ℝ≥0∞) :
    (∑' n : ℕ, ∑' w : Fin n → S08.RawMove × StepDecoration,
      g (List.ofFn fun k => (w k).1) * ∏ k, P1430.stepW (w k)) =
      ∑' w : List S08.RawMove, g w * P1297.rawWordWeight w := by
  rw [← (List.equivSigmaTuple (α := S08.RawMove)).symm.tsum_eq, ENNReal.tsum_sigma']
  refine tsum_congr fun n => ?_
  rw [← (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => S08.RawMove)
    (fun _ => StepDecoration)).symm.tsum_eq, ENNReal.tsum_prod']
  refine tsum_congr fun u => ?_
  change (∑' e : Fin n → StepDecoration, g (List.ofFn u) * ∏ k, P1430.stepW (u k, e k)) =
    g (List.ofFn u) * P1297.rawWordWeight (List.ofFn u)
  rw [ENNReal.tsum_mul_left, P309.tsum_fin_prod n (fun k e => P1430.stepW (u k, e)),
    P1297.rawWordWeight, List.map_ofFn, List.prod_ofFn]
  exact congrArg _ (Finset.prod_congr rfl fun k _ => P1430.stepW_sum _)

theorem words_product (s : ℕ) (T : ℝ) (g : Fin s → List S08.RawMove → ℝ≥0∞) :
    (∑' a : Σ lengths : Fin s → ℕ, ∀ i, Fin (lengths i) → S08.RawMove × StepDecoration,
      ∏ i, g i (List.ofFn fun k => (a.2 i k).1) *
        (S13.positiveCountMass T (a.1 i) * ∏ k, P1430.stepW (a.2 i k))) =
      ∏ i, ∑' w : List S08.RawMove,
        g i w * (S13.positiveCountMass T w.length * P1297.rawWordWeight w) := by
  rw [ENNReal.tsum_sigma']
  have h1 : ∀ l : Fin s → ℕ, (∑' w : ∀ i, Fin (l i) → S08.RawMove × StepDecoration,
      ∏ i, g i (List.ofFn fun k => (w i k).1) *
        (S13.positiveCountMass T (l i) * ∏ k, P1430.stepW (w i k))) =
      ∏ i, ∑' w : Fin (l i) → S08.RawMove × StepDecoration,
        g i (List.ofFn fun k => (w k).1) *
          (S13.positiveCountMass T (l i) * ∏ k, P1430.stepW (w k)) := fun l =>
    P562.tsum_fin_dependent_prod fun i (w : Fin (l i) → S08.RawMove × StepDecoration) =>
      g i (List.ofFn fun k => (w k).1) *
        (S13.positiveCountMass T (l i) * ∏ k, P1430.stepW (w k))
  refine (tsum_congr h1).trans ?_
  rw [P309.tsum_fin_prod s fun i n => ∑' w : Fin n → S08.RawMove × StepDecoration,
    g i (List.ofFn fun k => (w k).1) * (S13.positiveCountMass T n * ∏ k, P1430.stepW (w k))]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h2 := word_marginal fun w => g i w * S13.positiveCountMass T w.length
  simp only [List.length_ofFn] at h2
  simp only [← mul_assoc]
  exact h2

theorem runs_product (t : ℕ) (P : ℝ) (g : Fin t → ℕ → ℝ≥0∞) :
    (∑' a : Σ _ : Fin t → ℕ, Fin t → List ℕ,
      ∏ j, g j (a.1 j) * (S13.positiveCountMass P (a.1 j) * S13.chunkMass (a.1 j) (a.2 j))) =
      ∏ j, ∑' n, g j n * S13.positiveCountMass P n := by
  rw [ENNReal.tsum_sigma', ← P309.tsum_fin_prod]
  refine tsum_congr fun l => ?_
  rw [P309.tsum_fin_prod t fun j w =>
    g j (l j) * (S13.positiveCountMass P (l j) * S13.chunkMass (l j) w)]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, P309.D7_14_raw_of.1, mul_one]

theorem tsum_two {X Y : Type*} (F : X → ℝ≥0∞) (G : Y → ℝ≥0∞) :
    ∑' x, ∑' y, F x * G y = (∑' x, F x) * ∑' y, G y := by
  simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]

/-- The first-stage mass of a product test. -/
theorem raw_product (s t : ℕ) (P : ℝ) (g : Fin s → List S08.RawMove → ℝ≥0∞)
    (g' : Fin t → ℕ → ℝ≥0∞) :
    ∑' a : ReferenceRaw s t, ((∏ i, g i (rawWord a i)) * ∏ j, g' j (a.2.1 j)) *
        S13.rawReferenceMass stepDecorationMass P a =
      (∏ i, ∑' w : List S08.RawMove, g i w *
        (S13.positiveCountMass (F05.peelingTime P) w.length * P1297.rawWordWeight w)) *
      ∏ j, ∑' n, g' j n * S13.positiveCountMass P n := by
  rw [← words_product, ← runs_product]
  have e : ∀ a : ReferenceRaw s t, ((∏ i, g i (rawWord a i)) * ∏ j, g' j (a.2.1 j)) *
        S13.rawReferenceMass stepDecorationMass P a =
      (∏ i, g i (List.ofFn fun k => (a.1.2 i k).1) *
        (S13.positiveCountMass (F05.peelingTime P) (a.1.1 i) * ∏ k, P1430.stepW (a.1.2 i k))) *
      ∏ j, g' j (a.2.1 j) * (S13.positiveCountMass P (a.2.1 j) *
        S13.chunkMass (a.2.1 j) (a.2.2 j)) := by
    intro a
    have hm : S13.rawReferenceMass stepDecorationMass P a =
        (∏ i, S13.positiveCountMass (F05.peelingTime P) (a.1.1 i) * ∏ k, P1430.stepW (a.1.2 i k)) *
          ∏ j, S13.positiveCountMass P (a.2.1 j) * S13.chunkMass (a.2.1 j) (a.2.2 j) := rfl
    rw [hm, mul_mul_mul_comm, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    rfl
  rw [tsum_congr e, ENNReal.tsum_prod']
  exact tsum_two
    (fun a : Σ lengths : Fin s → ℕ, ∀ i, Fin (lengths i) → S08.RawMove × StepDecoration =>
      ∏ i, g i (List.ofFn fun k => (a.2 i k).1) *
        (S13.positiveCountMass (F05.peelingTime P) (a.1 i) * ∏ k, P1430.stepW (a.2 i k)))
    (fun a : Σ _ : Fin t → ℕ, Fin t → List ℕ =>
      ∏ j, g' j (a.1 j) * (S13.positiveCountMass P (a.1 j) * S13.chunkMass (a.1 j) (a.2 j)))

theorem word_total (T : ℝ) : (∑' w : List S08.RawMove,
    S13.positiveCountMass T w.length * P1297.rawWordWeight w) =
      ∑' n, S13.positiveCountMass T n := P1431.word_sum _

/-- An event of mass at most x times the total has first-stage probability at most x. -/
theorem first_event (c : FiniteChartCode) (b : Fin c.blocks) (P : ℝ) (hP : 1 < P)
    (S : Set (ReferenceRaw (compiledLayout c b).sweeps.length
      (compiledLayout c b).chunks.length)) (x : ℝ≥0∞)
    (hS : ∀ a a', a.1 = a'.1 → a.2.1 = a'.2.1 → a ∈ S → a' ∈ S)
    (h : ∑' a, (if a ∈ S then S13.rawReferenceMass stepDecorationMass P a else 0) ≤
      x * ∑' a : ReferenceRaw (compiledLayout c b).sweeps.length
        (compiledLayout c b).chunks.length, S13.rawReferenceMass stepDecorationMass P a) :
    referenceBlockLaw c b P {z | z.1.1 ∈ S} ≤ x := by
  let mass := S13.rawReferenceMass (sweeps := (compiledLayout c b).sweeps.length)
    (chunks := (compiledLayout c b).chunks.length) stepDecorationMass P
  let M := S13.atomicLaw (P1402.blockMass (compiledLayout c b) P)
  have htop : M univ ≠ ∞ := (P562.block_total_lt_top raw_law _ P hP).ne
  have hsum : M univ = ∑' a, mass a := (P1402.block_total _ P).trans (P309.atomicLaw_univ _)
  have hbig : M S ≤ x * M univ := by
    rw [hsum]
    refine le_trans (le_of_eq ?_) h
    refine (P1402.block_sees _ P S hS).trans ?_
    change S13.atomicLaw mass _ = _
    rw [S13.atomicLaw, Measure.sum_apply _ (Set.to_countable _).measurableSet]
    refine tsum_congr fun a => ?_
    rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply]
    by_cases ha : a ∈ S
    · rw [indicator_of_mem ha, ite_eq_left ha, Pi.one_apply, mul_one]
    · rw [indicator_of_notMem ha, ite_eq_right ha, mul_zero]
  have h0 : M univ ≠ 0 := block_mass_ne_zero c b P hP
  refine (le_of_eq (reference_first (chartReferenceRecipe c b) P S)).trans ?_
  change S13.normalizeOr _ M _ ≤ _
  rw [S13.normalizeOr, ite_eq_right (not_or.2 ⟨h0, htop⟩), Measure.smul_apply, smul_eq_mul]
  calc _ ≤ (M univ)⁻¹ * (x * M univ) := mul_le_mul_right hbig _
    _ = x * ((M univ)⁻¹ * M univ) := by ring
    _ = _ := by rw [ENNReal.inv_mul_cancel h0 htop, mul_one]

theorem one_le_count {T : ℝ} (hT : 1 < T) :
    1 ≤ ENNReal.ofReal (2 * Real.exp 1 / T) * ∑' n, S13.positiveCountMass T n := by
  refine le_trans ?_ (mul_le_mul_right (P1431.count_lower T hT) _)
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have h : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
  field_simp
  linarith

theorem single_product {s : ℕ} (i : Fin s) {X : Type*} (E : Set X) (x : Fin s → X) :
    (∏ j, if j = i then (if x j ∈ E then (1:ℝ≥0∞) else 0) else 1) = if x i ∈ E then 1 else 0 := by
  rw [Finset.prod_ite_eq' Finset.univ i (fun j => if x j ∈ E then (1:ℝ≥0∞) else 0),
    ite_eq_left (Finset.mem_univ _)]

/-- One factor of a product is changed. -/
theorem prod_change {s : ℕ} (i : Fin s) (f g : Fin s → ℝ≥0∞) (x : ℝ≥0∞) (h : ∀ j ≠ i, f j = g j)
    (hi : f i ≤ x * g i) : ∏ j, f j ≤ x * ∏ j, g j := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ g (Finset.mem_univ i), ← mul_assoc]
  exact mul_le_mul' hi (Finset.prod_congr rfl fun j hj => h j (Finset.ne_of_mem_erase hj)).le

/-- **Law of one retained word.** -/
theorem sweep_event (c : FiniteChartCode) (b : Fin c.blocks) (P : ℝ) (hP : 1 < P)
    (i : Fin (compiledLayout c b).sweeps.length) (E : Set (List S08.RawMove)) :
    referenceBlockLaw c b P {z | rawWord z.1.1 i ∈ E} ≤
      ENNReal.ofReal (2 * Real.exp 1 / F05.peelingTime P) * ∑' w : List S08.RawMove,
        if w ∈ E then S13.positiveCountMass (F05.peelingTime P) w.length *
          P1297.rawWordWeight w else 0 := by
  have hT := P1431.one_lt_peeling hP
  refine first_event c b P hP {a | rawWord a i ∈ E} _ (fun a a' h _ ha => by
    have e : rawWord a' i = rawWord a i := by unfold rawWord; rw [h]
    change rawWord a' i ∈ E; rw [e]; exact ha) ?_
  have h1 := raw_product (compiledLayout c b).sweeps.length (compiledLayout c b).chunks.length P
    (fun j w => if j = i then (if w ∈ E then 1 else 0) else 1) (fun _ _ => 1)
  have h2 := raw_product (compiledLayout c b).sweeps.length (compiledLayout c b).chunks.length P
    (fun _ _ => 1) (fun _ _ => 1)
  simp only [Finset.prod_const_one, one_mul] at h2
  rw [h2]
  have h3 : ∀ a : ReferenceRaw (compiledLayout c b).sweeps.length
      (compiledLayout c b).chunks.length, (if a ∈ {a | rawWord a i ∈ E} then
        S13.rawReferenceMass stepDecorationMass P a else 0) =
      ((∏ j, if j = i then (if rawWord a j ∈ E then (1:ℝ≥0∞) else 0) else 1) *
        ∏ _j : Fin (compiledLayout c b).chunks.length, (1:ℝ≥0∞)) *
        S13.rawReferenceMass stepDecorationMass P a := by
    intro a
    rw [single_product i E (rawWord a), Finset.prod_const_one, mul_one]
    simp only [mem_ofPred_eq]
    split_ifs <;> simp
  rw [tsum_congr h3, h1, ← mul_assoc]
  simp only [one_mul]
  refine mul_le_mul_left (prod_change i _ _ _ (fun j hj => by simp [hj]) ?_) _
  simp only [ite_true, ite_mul, one_mul, zero_mul]
  rw [word_total]
  refine le_trans (le_of_eq (mul_one _).symm) ((mul_le_mul_right (one_le_count hT) _).trans
    (le_of_eq ?_))
  ring

/-- **Law of one retained count.** -/
theorem chunk_event (c : FiniteChartCode) (b : Fin c.blocks) (P : ℝ) (hP : 1 < P)
    (i : Fin (compiledLayout c b).chunks.length) (E : Set ℕ) :
    referenceBlockLaw c b P {z | z.1.1.2.1 i ∈ E} ≤
      ENNReal.ofReal (2 * Real.exp 1 / P) * ∑' n : ℕ,
        if n ∈ E then S13.positiveCountMass P n else 0 := by
  refine first_event c b P hP {a | a.2.1 i ∈ E} _ (fun a a' _ h ha => by
    change a'.2.1 i ∈ E; rw [← h]; exact ha) ?_
  have h1 := raw_product (compiledLayout c b).sweeps.length (compiledLayout c b).chunks.length P
    (fun _ _ => 1) (fun j n => if j = i then (if n ∈ E then 1 else 0) else 1)
  have h2 := raw_product (compiledLayout c b).sweeps.length (compiledLayout c b).chunks.length P
    (fun _ _ => 1) (fun _ _ => 1)
  simp only [Finset.prod_const_one, one_mul] at h2
  rw [h2]
  have h3 : ∀ a : ReferenceRaw (compiledLayout c b).sweeps.length
      (compiledLayout c b).chunks.length, (if a ∈ {a | a.2.1 i ∈ E} then
        S13.rawReferenceMass stepDecorationMass P a else 0) =
      ((∏ _j : Fin (compiledLayout c b).sweeps.length, (1:ℝ≥0∞)) *
        ∏ j, if j = i then (if a.2.1 j ∈ E then (1:ℝ≥0∞) else 0) else 1) *
        S13.rawReferenceMass stepDecorationMass P a := by
    intro a
    rw [single_product i E a.2.1, Finset.prod_const_one, one_mul]
    simp only [mem_ofPred_eq]
    split_ifs <;> simp
  rw [tsum_congr h3, h1, mul_left_comm]
  simp only [one_mul]
  refine mul_le_mul_right (prod_change i _ _ _ (fun j hj => by simp [hj]) ?_) _
  simp only [ite_true, ite_mul, one_mul, zero_mul]
  refine le_trans (le_of_eq (mul_one _).symm) ((mul_le_mul_right (one_le_count hP) _).trans
    (le_of_eq ?_))
  ring

end CriticalFK.P1405
