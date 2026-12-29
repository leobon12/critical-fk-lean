import CriticalFK.P1302Plan
import CriticalFK.P659
import CriticalFK.P85Concentration

/-! P1596: the normalizing constant of the mixed code is bounded below. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P1596
open S03 P659

theorem ring_window : ∃ K : ℕ, ∀ k ≥ K, 1 ≤ ∑' l : ℕ, if centralWindow k l then ENNReal.ofReal (ringKernel k l) else 0 := by
  obtain ⟨c, C, K, hc, h⟩ : ∃ c C : ℝ, ∃ K : ℕ, 0 < c ∧ ∀ k : ℕ, K ≤ k →
      (∑' l : ℕ, if ¬centralWindow k l then ENNReal.ofReal (ringKernel k l) else 0) ≤
        ENNReal.ofReal (C * Real.exp (-c * Real.sqrt k)) :=
    ⟨1/16, 12, 1, by norm_num, P85.tail_ennreal⟩
  have ht : Tendsto (fun k : ℕ => C * Real.exp (-c * Real.sqrt k)) atTop (𝓝 (C * 0)) := by
    refine Tendsto.const_mul C (Real.tendsto_exp_atBot.comp ?_)
    exact (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop_of_neg (by linarith)
  rw [mul_zero] at ht
  obtain ⟨K', hK'⟩ := eventually_atTop.1 (ht.eventually_le_const (show (0:ℝ) < 1 by norm_num))
  refine ⟨max K K', fun k hk => ?_⟩
  have h1 := (h k ((le_max_left _ _).trans hk)).trans (ENNReal.ofReal_le_ofReal (hK' k ((le_max_right _ _).trans hk)))
  rw [ENNReal.ofReal_one] at h1
  have h2 : (∑' l : ℕ, if centralWindow k l then ENNReal.ofReal (ringKernel k l) else 0) +
      (∑' l : ℕ, if ¬centralWindow k l then ENNReal.ofReal (ringKernel k l) else 0) = 2 := by
    rw [← ring_mass k, ← ENNReal.tsum_add]
    refine tsum_congr fun l => ?_
    by_cases hw : centralWindow k l <;> simp [hw]
  by_contra hn
  have := ENNReal.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top ENNReal.one_ne_top h1) (not_le.1 hn) h1
  rw [h2] at this
  norm_num at this

/-- The mass of the mixed code before normalization is bounded below. -/
theorem code_floor : ∃ P₀ : ℝ, 1 ≤ P₀ ∧ ∀ P ≥ P₀, ENNReal.ofReal (Real.exp (-3) / 2) ≤ codeIntensity P univ := by
  obtain ⟨K, hK⟩ := ring_window
  have hr : U3_ring := P84.U3_ring_of P70.U3_tutte_of P73.U3_gasketWeights_of P73.E3_3_of
  refine ⟨max K 4, le_trans (by norm_num) (le_max_right _ _), fun P hP => ?_⟩
  have h1 : (K:ℝ) ≤ P := (le_max_left _ _).trans hP
  have h4 : (4:ℝ) ≤ P := (le_max_right _ _).trans hP
  have hP0 : 0 < P := by linarith
  set S := Finset.Icc ⌈P⌉₊ ⌊2*P⌋₊ with hS
  have hcard : P / 2 ≤ S.card := by
    have a1 : (⌈P⌉₊ : ℝ) < P + 1 := Nat.ceil_lt_add_one hP0.le
    have a2 : 2*P < ⌊2*P⌋₊ + 1 := Nat.lt_floor_add_one _
    have a3 : ⌈P⌉₊ ≤ ⌊2*P⌋₊ + 1 := by
      have : (⌈P⌉₊ : ℝ) ≤ (⌊2*P⌋₊ + 1 : ℕ) := by push_cast; linarith
      exact_mod_cast this
    rw [hS, Nat.card_Icc, Nat.cast_sub a3]
    push_cast; linarith
  have hd : ∀ k ∈ S, ENNReal.ofReal (Real.exp (-3) / P) ≤
      ∑' l, if 0 < k ∧ centralWindow k l then ENNReal.ofReal (I01.perimeterDensity P k * ringKernel k l) else 0 := by
    intro k hk
    obtain ⟨b1, b2⟩ := Finset.mem_Icc.1 hk
    have b1 : P ≤ k := Nat.ceil_le.1 b1
    have b2 : (k:ℝ) ≤ 2*P := (Nat.le_floor_iff (by linarith)).1 b2
    have k0 : 0 < k := by have : (0:ℝ) < k := by linarith
                          exact_mod_cast this
    have kK : K ≤ k := by exact_mod_cast h1.trans b1
    have e : ∀ l, (if 0 < k ∧ centralWindow k l then ENNReal.ofReal (I01.perimeterDensity P k * ringKernel k l) else 0) =
        ENNReal.ofReal (I01.perimeterDensity P k) * if centralWindow k l then ENNReal.ofReal (ringKernel k l) else 0 := by
      intro l
      by_cases hw : centralWindow k l
      · simp only [k0, hw, and_true, ite_true]; exact ENNReal.ofReal_mul (density_nonneg P k)
      · simp [hw]
    simp only [e]
    rw [ENNReal.tsum_mul_left]
    refine le_trans ?_ (mul_le_mul_right (hK k kK) _)
    rw [mul_one]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [I01.perimeterDensity, ite_eq_left (show 0 < P ∧ 0 < k from ⟨hP0, k0⟩)]
    refine div_le_div_of_nonneg_right (Real.exp_le_exp.2 ?_) hP0.le
    have c1 : (k:ℝ)/P ≤ 2 := (div_le_iff₀ hP0).2 b2
    have c2 : P/(k:ℝ) ≤ 1 := (div_le_one (by exact_mod_cast k0)).2 b1
    linarith
  rw [codeIntensity_mass hr, ENNReal.tsum_prod']
  calc _ ≤ ENNReal.ofReal (S.card * (Real.exp (-3) / P)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [mul_div_assoc', le_div_iff₀ hP0]
        nlinarith [Real.exp_pos (-3)]
    _ = ∑ k ∈ S, ENNReal.ofReal (Real.exp (-3) / P) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ _ := (Finset.sum_le_sum hd).trans (ENNReal.sum_le_tsum S)

end CriticalFK.P1596
