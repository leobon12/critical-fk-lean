import CriticalFK.P494Couple

/-! P494: the couplings of the pairs of perimeters of one cell of scales are glued with the base weights. Pure measure theory. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P494

theorem frac_loss {X K D m ζ : ℝ≥0∞} (h1 : X ≤ K * D) (h2 : D ≤ m + ζ) (h0 : D ≠ 0) (h3 : D ≠ ⊤) : X ≤ X * (m / D) + K * ζ := by
  calc X = X * (D / D) := by rw [ENNReal.div_self h0 h3, mul_one]
    _ ≤ X * ((m + ζ) / D) := by gcongr
    _ = X * (m / D) + X / D * ζ := by rw [ENNReal.add_div, mul_add]; simp only [div_eq_mul_inv]; ring
    _ ≤ X * (m / D) + K * ζ := by gcongr; exact ENNReal.div_le_of_le_mul h1

variable {ι E F : Type} [Countable ι] [MeasurableSpace E] [MeasurableSpace F]

theorem glue_cell {b : ι → ℝ≥0∞} {κ : ι → Measure E} {V : Measure F} {S : ι → Measure (E × F)} {p : E → F → Prop} {m e ζ K : ℝ≥0∞}
    (hm : m ≠ 0) (hm' : m ≠ ⊤) (hζ : ζ ≠ ⊤) (hT1 : ∑' i, b i ≤ m + ζ) (hT2 : m ≤ (∑' i, b i) + ζ)
    (h : ∀ i, b i ≠ 0 → (S i).map Prod.fst ≤ m • κ i ∧ (S i).map Prod.snd ≤ V ∧ S i {z | ¬ p z.1 z.2} ≤ m * e ∧
      m * κ i univ ≤ S i univ + m * e ∧ V univ ≤ S i univ + m * e ∧ κ i univ ≤ K) (hV : V univ ≤ K * m) :
    ∃ R : Measure (E × F), R.map Prod.fst ≤ Measure.sum (fun i => b i • κ i) ∧ R.map Prod.snd ≤ V ∧ R {z | ¬ p z.1 z.2} ≤ m * e ∧
      Measure.sum (fun i => b i • κ i) univ ≤ R univ + (m * e + K * ζ) ∧ V univ ≤ R univ + (m * e + K * ζ) := by
  set T := ∑' i, b i with hT
  set D := max T m with hD
  have D0 : D ≠ 0 := fun h0 => hm (le_zero_iff.1 (h0 ▸ le_max_right _ _))
  have D1 : D ≠ ⊤ := (max_lt (hT1.trans_lt (ENNReal.add_lt_top.2 ⟨hm'.lt_top, hζ.lt_top⟩)) hm'.lt_top).ne
  have D2 : D ≤ m + ζ := max_le hT1 le_self_add
  have D3 : D ≤ T + ζ := max_le le_self_add hT2
  have q1 : m / D ≤ 1 := ENNReal.div_le_of_le_mul (by rw [one_mul]; exact le_max_right _ _)
  have q2 : T / D ≤ 1 := ENNReal.div_le_of_le_mul (by rw [one_mul]; exact le_max_left _ _)
  have qs : ∑' i, b i / D = T / D := by simp only [div_eq_mul_inv]; rw [ENNReal.tsum_mul_right]
  -- the inequalities also hold where the weight is zero
  have key : ∀ (i : ι) (x y : ℝ≥0∞), (b i ≠ 0 → x ≤ y) → b i / D * x ≤ b i / D * y := fun i x y hxy => by
    by_cases h0 : b i = 0
    · rw [h0, ENNReal.zero_div, zero_mul, zero_mul]
    · gcongr; exact hxy h0
  have err : ∑' i, b i / D * (m * e) ≤ m * e := by
    rw [ENNReal.tsum_mul_right, qs]
    calc _ ≤ 1 * (m * e) := by gcongr
      _ = _ := one_mul _
  refine ⟨Measure.sum fun i => (b i / D) • S i, ?_, ?_, ?_, ?_, ?_⟩
  · refine Measure.le_iff.2 fun A hA => ?_
    rw [Measure.map_apply measurable_fst hA, Measure.sum_apply _ (measurable_fst hA), Measure.sum_apply _ hA]
    refine ENNReal.tsum_le_tsum fun i => ?_
    rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
    calc _ ≤ b i / D * (m * κ i A) := key i _ _ fun h0 => by
            have := (h i h0).1 A
            rwa [Measure.map_apply measurable_fst hA] at this
      _ = b i * (m / D) * κ i A := by simp only [div_eq_mul_inv]; ring
      _ ≤ b i * 1 * κ i A := by gcongr
      _ = _ := by rw [mul_one]
  · refine Measure.le_iff.2 fun A hA => ?_
    rw [Measure.map_apply measurable_snd hA, Measure.sum_apply _ (measurable_snd hA)]
    calc _ ≤ ∑' i, b i / D * V A := by
            refine ENNReal.tsum_le_tsum fun i => ?_
            rw [Measure.smul_apply, smul_eq_mul]
            refine key i _ _ fun h0 => ?_
            have := (h i h0).2.1 A
            rwa [Measure.map_apply measurable_snd hA] at this
      _ = T / D * V A := by rw [ENNReal.tsum_mul_right, qs]
      _ ≤ 1 * V A := by gcongr
      _ = _ := one_mul _
  · rw [Measure.sum_apply_of_countable]
    refine le_trans (ENNReal.tsum_le_tsum fun i => ?_) err
    rw [Measure.smul_apply, smul_eq_mul]
    exact key i _ _ fun h0 => (h i h0).2.2.1
  · rw [Measure.sum_apply _ .univ, Measure.sum_apply _ .univ]
    set X := ∑' i, (b i • κ i) univ with hX
    have X1 : X ≤ K * D := by
      calc X ≤ ∑' i, b i * K := by
              refine ENNReal.tsum_le_tsum fun i => ?_
              rw [Measure.smul_apply, smul_eq_mul]
              by_cases h0 : b i = 0
              · rw [h0, zero_mul, zero_mul]
              · gcongr; exact (h i h0).2.2.2.2.2
        _ = T * K := ENNReal.tsum_mul_right
        _ ≤ D * K := by gcongr; exact le_max_left _ _
        _ = _ := mul_comm _ _
    refine (frac_loss X1 D2 D0 D1).trans ?_
    rw [← add_assoc]
    gcongr
    calc X * (m / D) = ∑' i, b i / D * (m * κ i univ) := by
            rw [hX, ← ENNReal.tsum_mul_right]
            refine tsum_congr fun i => ?_
            rw [Measure.smul_apply, smul_eq_mul]; simp only [div_eq_mul_inv]; ring
      _ ≤ ∑' i, b i / D * (S i univ + m * e) := ENNReal.tsum_le_tsum fun i => key i _ _ fun h0 => (h i h0).2.2.2.1
      _ = ∑' i, ((b i / D) • S i) univ + ∑' i, b i / D * (m * e) := by
            rw [← ENNReal.tsum_add]
            exact tsum_congr fun i => by rw [Measure.smul_apply, smul_eq_mul, mul_add]
      _ ≤ _ := by gcongr
  · rw [Measure.sum_apply _ .univ]
    refine (frac_loss (hV.trans (by gcongr; exact le_max_right _ _)) D3 D0 D1).trans ?_
    rw [← add_assoc]
    gcongr
    calc V univ * (T / D) = ∑' i, b i / D * V univ := by rw [ENNReal.tsum_mul_right, qs, mul_comm]
      _ ≤ ∑' i, b i / D * (S i univ + m * e) := ENNReal.tsum_le_tsum fun i => key i _ _ fun h0 => (h i h0).2.2.2.2.1
      _ = ∑' i, ((b i / D) • S i) univ + ∑' i, b i / D * (m * e) := by
            rw [← ENNReal.tsum_add]
            exact tsum_congr fun i => by rw [Measure.smul_apply, smul_eq_mul, mul_add]
      _ ≤ _ := by gcongr

end CriticalFK.P494
