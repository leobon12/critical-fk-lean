import CriticalFK.P1925Defs
import CriticalFK.P1598Sum

/-! P1925: lists of slots, sorted by the words of their cells. -/
noncomputable section
open Set
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1925

/-- One list: the slots with prescribed cells. -/
theorem fibre {A : Type} {N : ℕ} (κ : ℕ → A) : ∀ w : List A,
    ∑' l : List ℕ, (if (∀ v ∈ l, v < N) ∧ l.map κ = w then ((N : ℝ≥0∞)⁻¹) ^ l.length else 0) =
      (w.map fun a => ((((Finset.range N).filter fun v => κ v = a).card : ℕ) : ℝ≥0∞) * (N : ℝ≥0∞)⁻¹).prod := by
  intro w
  induction w with
  | nil =>
    rw [tsum_eq_single []]
    · simp
    · intro l hl; simp [hl]
  | cons a w ih =>
    have hinj : Function.Injective fun q : ℕ × List ℕ => q.1 :: q.2 := fun p q h => by
      have := List.cons.inj h; exact Prod.ext this.1 this.2
    rw [← hinj.tsum_eq]
    swap
    · intro l hl
      cases l with
      | nil => simp at hl
      | cons v l => exact ⟨(v, l), rfl⟩
    have e : ∀ q : ℕ × List ℕ, (if (∀ v ∈ q.1 :: q.2, v < N) ∧ (q.1 :: q.2).map κ = a :: w then ((N : ℝ≥0∞)⁻¹) ^ (q.1 :: q.2).length else 0) =
        (if q.1 < N ∧ κ q.1 = a then (N : ℝ≥0∞)⁻¹ else 0) *
          if (∀ v ∈ q.2, v < N) ∧ q.2.map κ = w then ((N : ℝ≥0∞)⁻¹) ^ q.2.length else 0 := by
      rintro ⟨v, l⟩
      by_cases h1 : v < N ∧ κ v = a <;> by_cases h2 : (∀ v ∈ l, v < N) ∧ l.map κ = w
      · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left]
        · rw [List.length_cons, pow_succ, mul_comm]
        · exact ⟨by simpa using ⟨h1.1, h2.1⟩, by simp [h1.2, h2.2]⟩
      · rw [ite_eq_right h2, mul_zero, ite_eq_right]
        rintro ⟨h3, h4⟩
        exact h2 ⟨fun v hv => h3 v (List.mem_cons_of_mem _ hv), (List.cons.inj h4).2⟩
      · rw [ite_eq_right h1, zero_mul, ite_eq_right]
        rintro ⟨h3, h4⟩
        exact h1 ⟨h3 v List.mem_cons_self, (List.cons.inj h4).1⟩
      · rw [ite_eq_right h1, zero_mul, ite_eq_right]
        rintro ⟨h3, h4⟩
        exact h1 ⟨h3 v List.mem_cons_self, (List.cons.inj h4).1⟩
    rw [tsum_congr e, ENNReal.tsum_prod', List.map_cons, List.prod_cons, ← ih]
    dsimp only
    have h (v : ℕ) := ENNReal.tsum_mul_left (a := if v < N ∧ κ v = a then (N : ℝ≥0∞)⁻¹ else 0)
      (f := fun l : List ℕ => if (∀ v ∈ l, v < N) ∧ l.map κ = w then ((N : ℝ≥0∞)⁻¹) ^ l.length else 0)
    rw [tsum_congr h, ENNReal.tsum_mul_right]
    congr 1
    rw [tsum_eq_sum (s := (Finset.range N).filter fun v => κ v = a)]
    · rw [Finset.sum_congr rfl fun v hv => ite_eq_left (by simpa using hv), Finset.sum_const, nsmul_eq_mul]
    · intro v hv
      exact ite_eq_right (by simpa using hv)

theorem regroup : Regroup := by
  intro ι A _ _ N hN κ L
  have h1 : ∀ w : ι → List A, ENNReal.ofReal (wordMass (fun b a => (((Finset.range (N b)).filter fun v => κ b v = a).card : ℝ) / N b) w) =
      ∏ b, ((w b).map fun a => ((((Finset.range (N b)).filter fun v => κ b v = a).card : ℕ) : ℝ≥0∞) * (N b : ℝ≥0∞)⁻¹).prod := by
    intro w
    unfold wordMass
    rw [ENNReal.ofReal_prod_of_nonneg fun b _ => List.prod_nonneg fun r hr => by
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 hr; positivity]
    refine Finset.prod_congr rfl fun b _ => ?_
    induction w b with
    | nil => simp
    | cons a l ih =>
      rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, ← ih, ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hN b), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, div_eq_mul_inv]
  simp_rw [h1]
  rw [tsum_subtype {l : ι → List ℕ | (∀ b, ∀ v ∈ l b, v < N b) ∧ (fun b => (l b).map (κ b)) ∈ L} fun l => ∏ b, ((N b : ℝ≥0∞)⁻¹) ^ (l b).length,
    tsum_subtype L fun w => ∏ b, ((w b).map fun a => ((((Finset.range (N b)).filter fun v => κ b v = a).card : ℕ) : ℝ≥0∞) * (N b : ℝ≥0∞)⁻¹).prod]
  have h2 : ∀ l : ι → List ℕ, ({l : ι → List ℕ | (∀ b, ∀ v ∈ l b, v < N b) ∧ (fun b => (l b).map (κ b)) ∈ L}.indicator
      (fun l => ∏ b, ((N b : ℝ≥0∞)⁻¹) ^ (l b).length) l) =
      ∑' w : ι → List A, L.indicator (fun w => ∏ b, if (∀ v ∈ l b, v < N b) ∧ (l b).map (κ b) = w b then ((N b : ℝ≥0∞)⁻¹) ^ (l b).length else 0) w := by
    intro l
    rw [tsum_eq_single fun b => (l b).map (κ b)]
    · by_cases h3 : ∀ b, ∀ v ∈ l b, v < N b
      · by_cases h4 : (fun b => (l b).map (κ b)) ∈ L
        · rw [indicator_of_mem (show l ∈ {l : ι → List ℕ | (∀ b, ∀ v ∈ l b, v < N b) ∧ (fun b => (l b).map (κ b)) ∈ L} from ⟨h3, h4⟩), indicator_of_mem h4]
          exact Finset.prod_congr rfl fun b _ => (ite_eq_left ⟨h3 b, rfl⟩).symm
        · rw [indicator_of_notMem h4, indicator_of_notMem fun h => h4 h.2]
      · rw [indicator_of_notMem fun h => h3 h.1]
        push Not at h3
        obtain ⟨b, v, hv, hN⟩ := h3
        by_cases h4 : (fun b => (l b).map (κ b)) ∈ L
        · rw [indicator_of_mem h4]
          exact (Finset.prod_eq_zero (Finset.mem_univ b) (ite_eq_right fun h => absurd (h.1 v hv) (not_lt.2 hN))).symm
        · rw [indicator_of_notMem h4]
    · intro w hw
      obtain ⟨b, hb⟩ := Function.ne_iff.1 hw
      by_cases h4 : w ∈ L
      · rw [indicator_of_mem h4]
        exact Finset.prod_eq_zero (Finset.mem_univ b) (ite_eq_right fun h => hb h.2.symm)
      · rw [indicator_of_notMem h4]
  rw [tsum_congr h2, ENNReal.tsum_comm]
  refine tsum_congr fun w => ?_
  by_cases h4 : w ∈ L
  · simp only [indicator_of_mem h4]
    rw [P1598.tsum_pi fun b (l : List ℕ) => if (∀ v ∈ l, v < N b) ∧ l.map (κ b) = w b then ((N b : ℝ≥0∞)⁻¹) ^ l.length else 0]
    exact Finset.prod_congr rfl fun b _ => fibre (κ b) (w b)
  · simp only [indicator_of_notMem h4, tsum_zero]

end CriticalFK.P1925
#print axioms CriticalFK.P1925.regroup
