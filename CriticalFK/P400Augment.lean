import CriticalFK.P400Projection
import CriticalFK.P385StepLaw
import CriticalFK.P386Domination

noncomputable section
open scoped BigOperators ENNReal Classical
namespace CriticalFK.P400
open F14 S19 S21

def prepend (a : Fin 2 × ℤ) : {n : ℕ} → (Fin n → Fin 2 × ℤ) → Fin n → Fin 2 × ℤ
  | 0, _ => Fin.elim0
  | _ + 1, z => Fin.cons a (Fin.init z)

lemma augment_nil {n : ℕ} (z : Fin n → Fin 2 × ℤ) : augmentWord [] z = z := by
  funext i
  simp [augmentWord, markedMoves]

lemma augment_cons {n : ℕ} (a : Step) (w : Word) (z : Fin n → Fin 2 × ℤ) :
    augmentWord (a :: w) z = prepend (move a) (augmentWord w z) := by
  cases n with
  | zero => funext i; exact Fin.elim0 i
  | succ n =>
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [augmentWord, markedMoves, prepend, move]
    · simp [augmentWord, markedMoves, prepend, Fin.init]

lemma raw_zero (F : (Fin 0 → Fin 2 × ℤ) → ℝ≥0∞) :
    rawIntegral 0 F = F Fin.elim0 := by
  rw [rawIntegral, tsum_fintype, Fintype.sum_unique]
  simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
  congr 1

lemma raw_cons (n : ℕ) (F : (Fin (n + 1) → Fin 2 × ℤ) → ℝ≥0∞) :
    rawIntegral (n + 1) F = ∑' a, P419.stepWeight a *
      rawIntegral n (fun z => F (Fin.cons a z)) := by
  unfold rawIntegral
  rw [← (Fin.consEquiv (fun _ => Fin 2 × ℤ)).tsum_eq, ENNReal.tsum_prod']
  refine tsum_congr fun a => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun z => ?_
  simp [Fin.consEquiv, Fin.prod_univ_succ, P419.stepWeight, mul_assoc]

lemma raw_init (n : ℕ) (F : (Fin n → Fin 2 × ℤ) → ℝ≥0∞) :
    rawIntegral (n + 1) (fun z => F (Fin.init z)) = rawIntegral n F := by
  unfold rawIntegral
  rw [← (Fin.snocEquiv (fun _ => Fin 2 × ℤ)).tsum_eq, ENNReal.tsum_prod']
  simp only [Fin.snocEquiv_apply, Fin.prod_univ_castSucc, Fin.snoc_castSucc,
    Fin.snoc_last, Fin.init_snoc]
  calc
    _ = ∑' a, P419.stepWeight a *
        ∑' z : Fin n → Fin 2 × ℤ, (∏ i, (1 / 2 : ℝ≥0∞) * F10.rawWeight (z i).2) * F z := by
      refine tsum_congr fun a => ?_
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun z => ?_
      simp only [Fin.snocEquiv, Equiv.coe_fn_mk, Fin.init_snoc, P419.stepWeight]
      ac_rfl
    _ = _ := by rw [ENNReal.tsum_mul_right, P419.stepWeight_sum, one_mul]

lemma raw_prepend (n : ℕ) (F : (Fin n → Fin 2 × ℤ) → ℝ≥0∞) :
    (∑' a : Step, rawAtom a * rawIntegral n (fun z => F (prepend (move a) z))) =
      rawIntegral n F := by
  rw [marked_projection (fun a => rawIntegral n (fun z => F (prepend a z)))]
  cases n with
  | zero => simp only [raw_zero, prepend, ENNReal.tsum_mul_right, P419.stepWeight_sum, one_mul]
  | succ n =>
    calc
      _ = ∑' a, P419.stepWeight a * rawIntegral n (fun z => F (Fin.cons a z)) := by
        refine tsum_congr fun a => congrArg (fun v => P419.stepWeight a * v) ?_
        exact raw_init n (fun z => F (Fin.cons a z))
      _ = _ := (raw_cons n F).symm

def killed (p t s : ℕ) (w : Word) : ℝ≥0∞ :=
  if IsSegmentFrom p t s w then (w.map rawAtom).prod else 0

lemma killed_integral (p t s n : ℕ) (F : (Fin n → Fin 2 × ℤ) → ℝ≥0∞) :
    (∑' w, killed p t s w * rawIntegral n (fun z => F (augmentWord w z))) ≤
      rawIntegral n F := by
  induction t generalizing s F with
  | zero =>
    rw [tsum_eq_single []]
    · simp [killed, IsSegmentFrom, augment_nil]
    · intro w hw
      simp [killed, IsSegmentFrom, hw]
  | succ t ih =>
    by_cases hs : InBand p s
    · rw [P161.tsum_list_cons _ (by simp [killed, IsSegmentFrom, hs])]
      have ht (a : Step) (w : Word) : killed p (t + 1) s (a :: w) =
          if a.Valid s then rawAtom a * killed p t (a.next s) w else 0 := by
        simp only [killed, IsSegmentFrom, hs, true_and, List.map_cons, List.prod_cons]
        split_ifs <;> simp_all
      simp only [ht, augment_cons]
      calc
        _ ≤ ∑' a : Step, rawAtom a * rawIntegral n (fun z => F (prepend (move a) z)) := by
          refine ENNReal.tsum_le_tsum fun a => ?_
          by_cases ha : a.Valid s
          · simp only [ite_eq_left ha, mul_assoc, ENNReal.tsum_mul_left]
            exact mul_le_mul_of_nonneg_left (ih (a.next s) (fun z => F (prepend (move a) z))) zero_le
          · simp [ha]
        _ = _ := raw_prepend n F
    · have he : ∀ w : Word, killed p (t + 1) s w = if w = [] then 1 else 0 := by
        intro w
        cases w <;> simp [killed, IsSegmentFrom, hs]
      simp [he, augment_nil]

lemma augmented_mono {p n : ℕ} {F G : (Fin n → Fin 2 × ℤ) → ℝ≥0∞}
    (h : ∀ w, F w ≤ G w) : augmentedIntegral p n F ≤ augmentedIntegral p n G := by
  refine ENNReal.tsum_le_tsum fun w => mul_le_mul_of_nonneg_left ?_ zero_le
  exact ENNReal.tsum_le_tsum fun z => mul_le_mul_of_nonneg_left (h _) zero_le

lemma raw_one (n : ℕ) : rawIntegral n (fun _ => 1) = 1 := by
  unfold rawIntegral
  simp only [mul_one]
  rw [F10.tsum_prod_fin n (fun _ => Fin 2 × ℤ) (fun _ a => (1 / 2 : ℝ≥0∞) * F10.rawWeight a.2)]
  simp only [show (∑' a : Fin 2 × ℤ, (1 / 2 : ℝ≥0∞) * F10.rawWeight a.2) = 1
    from P419.stepWeight_sum, Finset.prod_const_one]

lemma augmented_one (p n : ℕ) : augmentedIntegral p n (fun _ => 1) = 1 := by
  simp [augmentedIntegral, raw_one, P385.wordMass_sum]

lemma augmented_domination : ∃ D : ℝ, 1 ≤ D ∧ ∃ p₀ : ℕ, 0 < p₀ ∧
    ∀ p ≥ p₀, ∀ n (F : (Fin n → Fin 2 × ℤ) → ℝ≥0∞),
      augmentedIntegral p n F ≤ ENNReal.ofReal D * rawIntegral n F := by
  obtain ⟨D, hD, p₀, hd⟩ := P386.StoppedDomination_of
  refine ⟨max 1 D, le_max_left _ _, max 1 p₀, by omega, ?_⟩
  intro p hp n F
  have hp0 : 0 < p := by omega
  have eq (w : Word) : rawStoppedAtom p w = killed p (segmentBudget p) p w := by
    simp only [rawStoppedAtom, IsSegment, hp0, segmentBudget_pos, true_and, killed]
  calc
    _ ≤ ENNReal.ofReal D * ∑' w, killed p (segmentBudget p) p w *
        rawIntegral n (fun z => F (augmentWord w z)) := by
      rw [← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum fun w => ?_
      rw [← mul_assoc, ← eq]
      exact mul_le_mul_of_nonneg_right (hd p (by omega) w) zero_le
    _ ≤ ENNReal.ofReal D * rawIntegral n F := mul_le_mul_of_nonneg_left (killed_integral _ _ _ _ _) zero_le
    _ ≤ _ := mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (le_max_right _ _)) zero_le

end CriticalFK.P400
