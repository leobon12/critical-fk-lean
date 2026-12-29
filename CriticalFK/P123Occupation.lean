import CriticalFK.P123Window
import CriticalFK.P123Holder

/-! P123, the first clause of U4.10-occupation (all moments of the radial occupation sum, uniformly
for drifts in a bounded interval containing zero), and the weighted version for product laws. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology MoT
open scoped ENNReal NNReal
namespace CriticalFK.P123
open CriticalFK.S04 CriticalFK.S06

theorem defFactor_nat (a d : ℝ) (n : ℕ) (w : TwoSided) :
    defFactor a d (n : ℤ) w = ENNReal.ofReal (Real.exp (-d * condPos 2 a w.2.2 (n : ℝ≥0))) := by
  have h : side w (((n : ℕ) : ℤ) : ℝ) = w.2.2 := by
    unfold side; rw [ite_eq_left]; simp
  have e : Real.nnabs (((n : ℕ) : ℤ) : ℝ) = (n : ℝ≥0) := by ext; simp
  rw [defFactor, deficit_eq, h, e]

theorem defFactor_neg (a d : ℝ) (n : ℕ) (w : TwoSided) :
    defFactor a d (-((n : ℤ) + 1)) w =
      ENNReal.ofReal (Real.exp (-d * condPos 2 a w.2.1 ((n + 1 : ℕ) : ℝ≥0))) := by
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have h : side w ((-((n : ℤ) + 1) : ℤ) : ℝ) = w.2.1 := by
    unfold side; rw [ite_eq_right]; push_cast; linarith
  have e : Real.nnabs ((-((n : ℤ) + 1) : ℤ) : ℝ) = ((n + 1 : ℕ) : ℝ≥0) := by
    ext
    simp only [Real.coe_nnabs, NNReal.coe_natCast]
    push_cast
    rw [abs_neg, abs_of_nonneg (by linarith)]
  rw [defFactor, deficit_eq, h, e]

/-- All moments of the sum of the deficit factors. -/
theorem occ_total {d : ℝ} (hd : 0 < d) (n : ℕ) : ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ a : ℝ,
    ∫⁻ w, (∑' k : ℤ, defFactor a d k w) ^ n ∂twoSided ≤ A := by
  obtain ⟨A, hA, h⟩ := occ_half hd n
  refine ⟨2 ^ n * (A + A), by finiteness, fun a => ?_⟩
  let S : (Fin 3 → HalfPath) → ℝ≥0∞ := fun b =>
    (∑' j : ℕ, ENNReal.ofReal (Real.exp (-d * condPos 2 a b (j : ℝ≥0)))) ^ n
  have hS : Measurable S := by
    refine (Measurable.tsum fun j => ?_).pow_const n
    have := (measurable_condPos 2 a).comp (measurable_prodMk_right (y := (j : ℝ≥0)))
    exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (this.const_mul _))
  calc ∫⁻ w, (∑' k : ℤ, defFactor a d k w) ^ n ∂twoSided
      ≤ ∫⁻ w : TwoSided, 2 ^ n * (S w.2.2 + S w.2.1) ∂twoSided := by
        refine lintegral_mono fun w => ?_
        refine le_trans (pow_le_pow_left₀ zero_le ?_ n) (add_pow_two _ _ n)
        rw [tsum_int]
        simp only [defFactor_nat, defFactor_neg]
        refine add_le_add le_rfl ?_
        exact ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective 1)
          fun j : ℕ => ENNReal.ofReal (Real.exp (-d * condPos 2 a w.2.1 (j : ℝ≥0)))
    _ = 2 ^ n * (∫⁻ b, S b ∂W3 + ∫⁻ b, S b ∂W3) := by
        have m1 : Measurable fun w : TwoSided => S w.2.2 := hS.comp mp_plus.measurable
        have m2 : Measurable fun w : TwoSided => S w.2.1 := hS.comp mp_minus.measurable
        have m3 : Measurable fun w : TwoSided => S w.2.2 + S w.2.1 := m1.add m2
        rw [lintegral_const_mul _ m3, lintegral_add_left m1, mp_plus.lintegral_comp hS, mp_minus.lintegral_comp hS]
    _ ≤ _ := by gcongr <;> exact h a

/-- The decay of the deficit factor, uniformly over all drifts. -/
theorem defFactor_decay {d : ℝ} (hd : 0 < d) : ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ (a : ℝ) (k : ℤ),
    ∫⁻ w, defFactor a d k w ∂twoSided ≤ ENNReal.ofReal ((1 + (k.natAbs : ℝ)) ^ (-(3 / 2) : ℝ)) * M := by
  obtain ⟨M, hM, h⟩ := decay_time hd
  refine ⟨M, hM, fun a k => le_trans (le_of_eq ?_) (h a k.natAbs)⟩
  have hf : Measurable fun b : Fin 3 → HalfPath =>
      ENNReal.ofReal (Real.exp (-d * condPos 2 a b (k.natAbs : ℝ≥0))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (((measurable_condPos 2 a).comp measurable_prodMk_right).const_mul _))
  rw [← (mp_side (k : ℝ)).lintegral_comp hf]
  refine lintegral_congr fun w => ?_
  have e : Real.nnabs (k : ℝ) = (k.natAbs : ℝ≥0) := by
    ext; simp only [Real.coe_nnabs, NNReal.coe_natCast]; exact (cast_natAbs' k).symm
  rw [defFactor, deficit_eq, e]

theorem defFactor_rpow (a d p : ℝ) (k : ℤ) (w : TwoSided) :
    defFactor a d k w ^ p = defFactor a (p * d) k w := by
  rw [defFactor, ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul, defFactor]
  congr 2; ring

theorem oscFactor_pow (a C R : ℝ) (n : ℕ) (k : ℤ) (w : TwoSided) :
    oscFactor a C R k w ^ n = oscFactor a (n * C) R k w := by
  rw [oscFactor, ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul, oscFactor]
  congr 2; ring

theorem sum_decay : ∑' n : ℕ, ENNReal.ofReal ((1 + (n : ℝ)) ^ (-(3 / 2) : ℝ)) ^ (4 / 5 : ℝ) ≠ ⊤ := by
  have hs : Summable fun n : ℕ => (1 + (n : ℝ)) ^ (-(6 / 5) : ℝ) := by
    refine ((summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (show (-(6 / 5) : ℝ) < -1 by norm_num))).congr
      fun n => ?_
    push_cast; rw [add_comm]
  have e : ∀ n : ℕ, ENNReal.ofReal ((1 + (n : ℝ)) ^ (-(3 / 2) : ℝ)) ^ (4 / 5 : ℝ) =
      ENNReal.ofReal ((1 + (n : ℝ)) ^ (-(6 / 5) : ℝ)) := fun n => by
    have hn : (0 : ℝ) < 1 + n := by positivity
    rw [ENNReal.ofReal_rpow_of_pos (by positivity), ← Real.rpow_mul hn.le]
    norm_num
  simp only [e]
  exact hs.tsum_ofReal_ne_top

/-- **Natural moments of the occupation sum.** -/
theorem occupation_nat {d C R : ℝ} (hd : 0 < d) (hC : 0 < C) (hR : 0 < R) (a₀ : ℝ) (m : ℕ) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ a ∈ Icc 0 a₀,
      ∫⁻ w, (∑' k : ℤ, radialFactor a d C R w k) ^ (m + 1) ∂twoSided ≤ B := by
  obtain ⟨A, hA, h1⟩ := occ_total hd (m * 10)
  obtain ⟨M, hM, h2⟩ := defFactor_decay (d := 5 / 4 * d) (by positivity)
  obtain ⟨L, hL, h3⟩ := osc_moment a₀ (q := ((10 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) * C)) (by positivity) hR
  set Z := ∑' n : ℕ, ENNReal.ofReal ((1 + (n : ℝ)) ^ (-(3 / 2) : ℝ)) ^ (4 / 5 : ℝ)
  have hZ : Z ≠ ⊤ := sum_decay
  refine ⟨2 * Z * (M ^ (4 / 5 : ℝ) * (A + L) ^ (1 / 5 : ℝ)), ?_, fun a ha => ?_⟩
  · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hZ) (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hM)
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.add_ne_top.2 ⟨hA, hL⟩)))
  have mS : Measurable fun w => ∑' k : ℤ, defFactor a d k w := Measurable.tsum fun k => measurable_defFactor a d k
  have mO := fun k => aemeasurable_oscFactor a C hR k
  have mt : ∀ k : ℤ, AEMeasurable (fun w => defFactor a d k w *
      ((∑' k : ℤ, defFactor a d k w) ^ m * oscFactor a C R k w ^ (m + 1))) twoSided := fun k =>
    (measurable_defFactor a d k).aemeasurable.mul ((mS.pow_const m).aemeasurable.mul ((mO k).pow_const _))
  have term : ∀ k : ℤ, ∫⁻ w, defFactor a d k w *
      ((∑' k : ℤ, defFactor a d k w) ^ m * oscFactor a C R k w ^ (m + 1)) ∂twoSided ≤
      ENNReal.ofReal ((1 + (k.natAbs : ℝ)) ^ (-(3 / 2) : ℝ)) ^ (4 / 5 : ℝ) *
        (M ^ (4 / 5 : ℝ) * (A + L) ^ (1 / 5 : ℝ)) := fun k => by
    refine (three_factor (measurable_defFactor a d k).aemeasurable (mS.pow_const m).aemeasurable
      ((mO k).pow_const (m + 1))).trans ?_
    rw [← mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 4 / 5)]
    have b1 : ∫⁻ w, defFactor a d k w ^ (5 / 4 : ℝ) ∂twoSided ≤
        ENNReal.ofReal ((1 + (k.natAbs : ℝ)) ^ (-(3 / 2) : ℝ)) * M := by
      simp only [defFactor_rpow a d (5 / 4)]
      exact h2 a k
    have b2 : ∫⁻ w, ((∑' k : ℤ, defFactor a d k w) ^ m) ^ 10 ∂twoSided ≤ A := by
      simp only [← pow_mul]; exact h1 a
    have b3 : ∫⁻ w, (oscFactor a C R k w ^ (m + 1)) ^ 10 ∂twoSided ≤ L := by
      simp only [oscFactor_pow]; exact h3 a ha k
    exact mul_le_mul' (ENNReal.rpow_le_rpow b1 (by norm_num))
      (ENNReal.rpow_le_rpow (add_le_add b2 b3) (by norm_num))
  calc ∫⁻ w, (∑' k : ℤ, radialFactor a d C R w k) ^ (m + 1) ∂twoSided
      ≤ ∫⁻ w, ∑' k : ℤ, defFactor a d k w *
          ((∑' k : ℤ, defFactor a d k w) ^ m * oscFactor a C R k w ^ (m + 1)) ∂twoSided := by
        refine lintegral_mono fun w => ?_
        simp only [radialFactor_eq]
        refine (weighted_sum_nat _ _ m).trans (le_of_eq ?_)
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun k => ?_
        ring
    _ = ∑' k : ℤ, ∫⁻ w, defFactor a d k w *
          ((∑' k : ℤ, defFactor a d k w) ^ m * oscFactor a C R k w ^ (m + 1)) ∂twoSided := lintegral_tsum mt
    _ ≤ ∑' k : ℤ, ENNReal.ofReal ((1 + (k.natAbs : ℝ)) ^ (-(3 / 2) : ℝ)) ^ (4 / 5 : ℝ) *
          (M ^ (4 / 5 : ℝ) * (A + L) ^ (1 / 5 : ℝ)) := ENNReal.tsum_le_tsum term
    _ ≤ _ := by
        rw [ENNReal.tsum_mul_right]
        exact mul_le_mul' (tsum_int_natAbs fun n : ℕ =>
          ENNReal.ofReal ((1 + (n : ℝ)) ^ (-(3 / 2) : ℝ)) ^ (4 / 5 : ℝ)) le_rfl

/-- **U4.10-occupation, first clause.** -/
theorem radial_occupation : ∀ d > 0, ∀ C > 0, ∀ R > 0, ∀ a₀ ≥ 0, ∀ p > 0, ∃ B > 0,
    ∀ a ∈ Icc (0 : ℝ) a₀,
      AEMeasurable (fun w => ∑' k : ℤ, radialFactor a d C R w k) twoSided ∧
      CriticalFK.S06.moment twoSided (fun w => ∑' k : ℤ, radialFactor a d C R w k) p ≤ ENNReal.ofReal B := by
  intro d hd C hC R hR a₀ _ p hp
  obtain ⟨B, hB, h⟩ := occupation_nat hd hC hR a₀ ⌈p⌉₊
  refine ⟨(1 + B).toReal + 1, by positivity, fun a ha => ?_⟩
  have hm : AEMeasurable (fun w => ∑' k : ℤ, radialFactor a d C R w k) twoSided :=
    AEMeasurable.tsum fun k => aemeasurable_radialFactor a d C hR k
  refine ⟨hm, ?_⟩
  have hpm : p ≤ ((⌈p⌉₊ + 1 : ℕ) : ℝ) := (Nat.le_ceil p).trans (by push_cast; linarith)
  calc CriticalFK.S06.moment twoSided (fun w => ∑' k : ℤ, radialFactor a d C R w k) p
      ≤ ∫⁻ w, (1 + (∑' k : ℤ, radialFactor a d C R w k) ^ (⌈p⌉₊ + 1)) ∂twoSided :=
        lintegral_mono fun w => rpow_le_one_add hp.le hpm _
    _ ≤ 1 + B := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
        gcongr; exact h a ha
    _ = ENNReal.ofReal (1 + B).toReal := (ENNReal.ofReal_toReal (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hB⟩)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)

/-- **U4.10-occupation, weighted version**: no hypothesis. -/
theorem U4_10_occupation_weighted_of : CriticalFK.S06.U4_10_occupation_weighted := by
  intro d hd C hC R hR a₀ ha₀ p hp
  have hp0 : 0 < p := by linarith
  obtain ⟨B, hB, h⟩ := radial_occupation d hd C hC R hR a₀ ha₀ p hp0
  refine ⟨B, hB, fun μ _ A hA hA1 a ha => le_trans ?_ (h a ha).2⟩
  have hF := fun k : ℤ => aemeasurable_radialFactor a d C hR k
  have hj : AEMeasurable (fun ω => (∑' k : ℤ, A k ω.1 * radialFactor a d C R ω.2 k) ^ p) (μ.prod twoSided) := by
    refine (AEMeasurable.tsum fun k => ?_).pow_const p
    exact ((hA k).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
      ((hF k).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  unfold CriticalFK.S06.moment
  rw [lintegral_prod_symm _ hj]
  refine lintegral_mono fun w => ?_
  set c : ℤ → ℝ≥0∞ := fun k => radialFactor a d C R w k with hc
  calc ∫⁻ x, (∑' k : ℤ, A k x * radialFactor a d C R w k) ^ p ∂μ
      ≤ ∫⁻ x, ∑' k : ℤ, (∑' k, c k) ^ (p - 1) * c k * A k x ^ p ∂μ := by
        refine lintegral_mono fun x => ?_
        simp only [mul_comm (A _ x)]
        refine (weighted_sum c (fun k => A k x) hp).trans (le_of_eq ?_)
        rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun k => (mul_assoc _ _ _).symm
    _ = ∑' k : ℤ, (∑' k, c k) ^ (p - 1) * c k * ∫⁻ x, A k x ^ p ∂μ := by
        rw [lintegral_tsum fun k => ((hA k).pow_const p).const_mul _]
        exact tsum_congr fun k => lintegral_const_mul'' _ ((hA k).pow_const p)
    _ ≤ ∑' k : ℤ, (∑' k, c k) ^ (p - 1) * c k :=
        ENNReal.tsum_le_tsum fun k => mul_le_of_le_one_right zero_le (hA1 k)
    _ = (∑' k, c k) ^ p := by
        rw [ENNReal.tsum_mul_left]
        nth_rewrite 2 [← ENNReal.rpow_one (∑' k, c k)]
        rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) zero_le_one]
        congr 1; ring

end CriticalFK.P123
