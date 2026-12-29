import CriticalFK.P395Lift
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Changing the measure to the biased lift, and counting the exceptional scales. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical
namespace CriticalFK.P574

/-- The biased lift costs at most the inverse mass of the event and the number of
tuples of candidates. -/
lemma lift_le {X A : Type*} [MeasurableSpace X] [MeasurableSpace A] [Countable A]
    [MeasurableSingletonClass A] (P : Measure X) [IsProbabilityMeasure P] {E : Set X}
    {bad : X → Finset A} (candidates : Finset A) (d : ℕ) (hE : MeasurableSet E)
    (hbad : ∀ a, MeasurableSet {x | a ∈ bad x}) (hc : ∀ x, bad x ⊆ candidates)
    (hne : ∀ x ∈ E, (bad x).Nonempty) (hPE : P E ≠ 0) {B : Set (X × (Fin d → A))} (hB : MeasurableSet B)
    {β : ℝ≥0∞} (hβ : ∀ t, P {x | (x,t) ∈ B} ≤ β) :
    S20.badAddressLift P E bad d B ≤ (P E)⁻¹ * (candidates.card : ℝ≥0∞)^d * β := by
  rw [P395.lift_eq_withDensity hE hbad hPE, withDensity_apply _ hB, ← lintegral_indicator hB,
    lintegral_prod_symm' _ ((P395.measurable_liftDensity hE hbad).indicator hB),
    lintegral_count]
  have hz : ∀ t : Fin d → A, ∫⁻ x, B.indicator (S20.liftDensity P E bad d) (x,t) ∂P ≤
      if t ∈ Fintype.piFinset (fun _ : Fin d => candidates) then (P E)⁻¹ * β else 0 := by
    intro t
    have hBt : MeasurableSet {x | (x,t) ∈ B} := measurable_prodMk_right hB
    split_ifs with ht
    · calc _ ≤ ∫⁻ x, {x | (x,t) ∈ B}.indicator (fun _ => (P E)⁻¹) x ∂P := by
            refine lintegral_mono fun x => ?_
            by_cases hx : (x,t) ∈ B
            · rw [indicator_of_mem hx, indicator_of_mem (show x ∈ {x | (x,t) ∈ B} from hx)]
              unfold S20.liftDensity
              split_ifs with h
              · refine ENNReal.inv_le_inv.mpr (le_mul_of_one_le_right (zero_le) ?_)
                refine one_le_pow₀ ?_
                exact_mod_cast Finset.card_pos.mpr (hne x h.1)
              · exact zero_le
            · rw [indicator_of_notMem hx]; exact zero_le
        _ = (P E)⁻¹ * P {x | (x,t) ∈ B} := by
            rw [lintegral_indicator hBt, setLIntegral_const]
        _ ≤ _ := mul_le_mul_right (hβ t) _
    · refine le_of_eq ((lintegral_congr fun x => ?_).trans lintegral_zero)
      by_cases hx : (x,t) ∈ B
      · rw [indicator_of_mem hx]
        unfold S20.liftDensity
        rw [if_neg]
        rintro ⟨-,h⟩
        exact ht (Fintype.mem_piFinset.mpr fun i => hc x (h i))
      · exact indicator_of_notMem hx _
  refine (ENNReal.tsum_le_tsum hz).trans ?_
  rw [tsum_eq_sum (s := Fintype.piFinset (fun _ : Fin d => candidates))
    (fun t ht => by simp only [ht, ite_false])]
  rw [Finset.sum_congr rfl (g := fun _ => (P E)⁻¹ * β) (fun t ht => by simp only [ht, ite_true]),
    Finset.sum_const, Fintype.card_piFinset_const, nsmul_eq_mul]
  push_cast
  exact le_of_eq (by ring)

/-- If each family of events costs `e^{-K}` per member, up to one factor `e^A`, then the
expected number of events is at most `(A + n log 2 + 1)/K`. -/
lemma count_events {X I : Type*} [MeasurableSpace X] (Q : Measure X) [IsProbabilityMeasure Q]
    (S : Finset I) (B : I → Set X) (hB : ∀ i, MeasurableSet (B i)) {A K : ℝ} (hK : 0 < K)
    (h : ∀ S' ⊆ S, Q {x | ∀ i ∈ S', x ∈ B i} ≤
      ENNReal.ofReal (Real.exp A) * ENNReal.ofReal (Real.exp (-K)) ^ S'.card) :
    ∑ i ∈ S, Q.real (B i) ≤ (A + S.card * Real.log 2 + 1) / K := by
  set M := A + S.card * Real.log 2
  have hreal : ∀ S' ⊆ S, Q.real {x | ∀ i ∈ S', x ∈ B i} ≤ Real.exp A * Real.exp (-K) ^ S'.card := by
    intro S' hS'
    have := ENNReal.toReal_mono (by finiteness) (h S' hS')
    rwa [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (Real.exp_pos _).le,
      ENNReal.toReal_ofReal (Real.exp_pos _).le] at this
  have hmS : ∀ S' : Finset I, MeasurableSet {x | ∀ i ∈ S', x ∈ B i} := fun S' => by
    have : {x | ∀ i ∈ S', x ∈ B i} = ⋂ i ∈ S', B i := by ext x; simp
    rw [this]; exact Finset.measurableSet_biInter _ fun i _ => hB i
  let F : X → ℝ := fun x => ∑ i ∈ S, (B i).indicator (fun _ => K) x
  let G : X → ℝ := fun x => M + ∑ S' ∈ S.powerset,
    ({x | ∀ i ∈ S', x ∈ B i}).indicator (fun _ => Real.exp (-M) * Real.exp K ^ S'.card) x
  have hFG : ∀ x, F x ≤ G x := by
    intro x
    let S₀ := S.filter fun i => x ∈ B i
    have h1 : F x = K * S₀.card := by
      simp only [F, indicator_apply]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have h2 : Real.exp (-M) * Real.exp K ^ S₀.card ≤ ∑ S' ∈ S.powerset,
        ({x | ∀ i ∈ S', x ∈ B i}).indicator (fun _ => Real.exp (-M) * Real.exp K ^ S'.card) x := by
      have hx : x ∈ {x | ∀ i ∈ S₀, x ∈ B i} := fun i hi => (Finset.mem_filter.mp hi).2
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun S' : Finset I =>
        ({x | ∀ i ∈ S', x ∈ B i}).indicator (fun _ => Real.exp (-M) * Real.exp K ^ S'.card) x)
        (fun S' _ => indicator_nonneg (fun _ _ => by positivity) _)
        (Finset.mem_powerset.mpr (Finset.filter_subset _ S) : S₀ ∈ S.powerset))
      exact (indicator_of_mem hx (fun _ => Real.exp (-M) * Real.exp K ^ S₀.card)).symm
    have h3 : Real.exp (-M) * Real.exp K ^ S₀.card = Real.exp (K * S₀.card - M) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    have h4 := Real.add_one_le_exp (K * S₀.card - M)
    simp only [G, h1]
    linarith
  have hiF : Integrable F Q := integrable_finset_sum _ fun i _ =>
    (integrable_const K).indicator (hB i)
  have hiG' : ∀ S' ∈ S.powerset, Integrable (({x | ∀ i ∈ S', x ∈ B i}).indicator
      (fun _ => Real.exp (-M) * Real.exp K ^ S'.card)) Q := fun S' _ =>
    (integrable_const _).indicator (hmS S')
  have hiG : Integrable G Q := (integrable_const M).add (integrable_finset_sum _ hiG')
  have hint := integral_mono hiF hiG hFG
  have hF : ∫ x, F x ∂Q = K * ∑ i ∈ S, Q.real (B i) := by
    simp only [F]
    rw [integral_finset_sum _ fun i _ => (integrable_const K).indicator (hB i), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_indicator_const _ (hB i), smul_eq_mul, mul_comm]
  have hG : ∫ x, G x ∂Q ≤ M + 1 := by
    simp only [G]
    rw [integral_add (integrable_const M) (integrable_finset_sum _ hiG'),
      integral_finset_sum _ hiG', integral_const, probReal_univ, one_smul]
    refine add_le_add_right ?_ M
    calc _ ≤ ∑ S' ∈ S.powerset, Real.exp (-M) * Real.exp A := by
          refine Finset.sum_le_sum fun S' hS' => ?_
          rw [integral_indicator_const _ (hmS S'), smul_eq_mul]
          have h5 := hreal S' (Finset.mem_powerset.mp hS')
          calc _ ≤ (Real.exp A * Real.exp (-K) ^ S'.card) *
                (Real.exp (-M) * Real.exp K ^ S'.card) :=
                mul_le_mul_of_nonneg_right h5 (by positivity)
            _ = Real.exp (-M) * Real.exp A * (Real.exp (-K) * Real.exp K) ^ S'.card := by
                rw [mul_pow]; ring
            _ = _ := by
                have : Real.exp (-K) * Real.exp K = 1 := by
                  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
                rw [this, one_pow, mul_one]
      _ = 1 := by
          rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, ← Real.exp_add]
          have : ((2 ^ S.card : ℕ) : ℝ) = Real.exp (S.card * Real.log 2) := by
            rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]; push_cast; ring
          rw [this, ← Real.exp_add]
          simp [M]
  rw [le_div_iff₀ hK]
  rw [hF] at hint
  linarith

end CriticalFK.P574
