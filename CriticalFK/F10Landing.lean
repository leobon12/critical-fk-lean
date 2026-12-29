import CriticalFK.F10RecordReduction
import CriticalFK.F10LargeMove

/-! The killed kernel in `F10RecordReduction` is the actual finite-word
first-descent event, when the increment weights are normalized. -/
noncomputable section
open scoped ENNReal BigOperators
namespace CriticalFK.F10

/-- Nonnegative first entry into the half-line `(-∞,b]`, by time `n`. -/
def LandingEvent {n : ℕ} (v : Fin n → ℤ) (s b : ℤ) : Prop :=
  ∃ t : ℕ, t ≤ n ∧ 0 ≤ s + partialSum v t ∧ s + partialSum v t ≤ b ∧
    ∀ u : ℕ, u < t → b < s + partialSum v u

@[simp] theorem partialSum_cons_succ {n : ℕ} (z : ℤ) (v : Fin n → ℤ) (t : ℕ) :
    partialSum (Fin.cons z v) (t + 1) = z + partialSum v t := by
  simp [partialSum, Fin.sum_univ_succ]

theorem landingEvent_of_le {n : ℕ} (v : Fin n → ℤ) (s b : ℤ) (hsb : s ≤ b) :
    LandingEvent v s b ↔ 0 ≤ s := by
  constructor
  · rintro ⟨t, ht, h0, hb, hbefore⟩
    cases t with
    | zero => simpa using h0
    | succ t =>
      have := hbefore 0 (Nat.zero_lt_succ t)
      simp at this
      omega
  · intro hs
    exact ⟨0, Nat.zero_le _, by simpa using hs, by simpa using hsb, by omega⟩

theorem landingEvent_cons_of_gt {n : ℕ} (z : ℤ) (v : Fin n → ℤ)
    (s b : ℤ) (hsb : b < s) :
    LandingEvent (Fin.cons z v) s b ↔ LandingEvent v (s + z) b := by
  constructor
  · rintro ⟨t, ht, h0, hb, hbefore⟩
    cases t with
    | zero => simp at hb; omega
    | succ t =>
      refine ⟨t, by omega, ?_, ?_, ?_⟩
      · simpa [add_assoc] using h0
      · simpa [add_assoc] using hb
      · intro u hu
        simpa [add_assoc] using hbefore (u + 1) (by omega)
  · rintro ⟨t, ht, h0, hb, hbefore⟩
    refine ⟨t + 1, by omega, ?_, ?_, ?_⟩
    · simpa [add_assoc] using h0
    · simpa [add_assoc] using hb
    · intro u hu
      cases u with
      | zero => simpa using hsb
      | succ u => simpa [add_assoc] using hbefore u (by omega)

theorem wordMass_const (q : ℤ → ℝ≥0∞) (hq : (∑' z, q z) = 1) (n : ℕ)
    (P : Prop) [Decidable P] :
    wordMass q n (fun _ => P) = if P then 1 else 0 := by
  classical
  by_cases h : P
  · simp [wordMass, h, wordWeight_sum q hq]
  · simp [wordMass, h]

/-- Product-law recursion, before any stopping or conditioning. -/
theorem wordMass_cons (q : ℤ → ℝ≥0∞) (n : ℕ) (E : (Fin (n + 1) → ℤ) → Prop) :
    wordMass q (n + 1) E =
      ∑' z : ℤ, q z * wordMass q n (fun v => E (Fin.cons z v)) := by
  classical
  unfold wordMass
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => ℤ)).tsum_eq]
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, wordWeight, Fin.prod_univ_succ,
    Fin.cons_zero, Fin.cons_succ]
  rw [ENNReal.tsum_prod']
  apply tsum_congr
  intro z
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro v
  split_ifs <;> simp

/-- Exact identification of the stopped-kernel mass with its word event. -/
theorem wordMass_landingEvent (q : ℤ → ℝ≥0∞) (hq : (∑' z, q z) = 1)
    (n : ℕ) (s b : ℤ) :
    wordMass q n (fun v => LandingEvent v s b) = firstLandingMass q b n s := by
  classical
  induction n generalizing s with
  | zero =>
    have h : ∀ v : Fin 0 → ℤ, LandingEvent v s b ↔ s ≤ b ∧ 0 ≤ s := by
      intro v
      simp [LandingEvent, and_comm]
    simp only [wordMass, h]
    split_ifs <;> simp [firstLandingMass, wordWeight, *]
  | succ n ih =>
    by_cases hsb : s ≤ b
    · have h : ∀ v : Fin (n + 1) → ℤ, LandingEvent v s b ↔ 0 ≤ s :=
        fun v => landingEvent_of_le v s b hsb
      by_cases hs : 0 ≤ s <;>
        simp [wordMass, h, firstLandingMass, hsb, hs, wordWeight_sum q hq]
    · rw [wordMass_cons]
      simp only [firstLandingMass, if_neg hsb]
      apply tsum_congr
      intro z
      congr 1
      rw [← ih (s + z)]
      unfold wordMass
      apply tsum_congr
      intro v
      simp only [landingEvent_cons_of_gt z v s b (lt_of_not_ge hsb)]

/-- Optional sampling for the genuine finite-word first-descent probabilities. -/
theorem landingEvent_barrier_bound (q F : ℤ → ℝ≥0∞)
    (hq : (∑' z, q z) = 1) (b : ℤ) (c : ℝ≥0∞)
    (hboundary : ∀ s : ℤ, 0 ≤ s → s ≤ b → c ≤ F s)
    (hsuper : ∀ s : ℤ, b < s → (∑' z : ℤ, q z * F (s + z)) ≤ F s)
    (s : ℤ) :
    c * (⨆ n, wordMass q n (fun v => LandingEvent v s b)) ≤ F s := by
  simp_rw [wordMass_landingEvent q hq]
  exact firstLandingMass_iSup_barrier_bound q F b c hboundary hsuper s

#print axioms wordMass_landingEvent
#print axioms landingEvent_barrier_bound
end CriticalFK.F10
