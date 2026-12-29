import CriticalFK.P845Law
import CriticalFK.P604Trans

/-! P845: the uniform moment of the length of the circle under the free field, and the length near -1 against the length near 1. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Real
namespace CriticalFK.P845
open MoT MoT.Anc MoT.S03F1 MoT.S03A5 CriticalFK.S49 CriticalFK.P603

variable {γ : ℝ}

/-- The normalized length, in the angle. -/
def nL (γ : ℝ) (h : PField) : Measure ℝ := (ENNReal.ofReal (S04.gap γ))⁻¹ • ML γ h

theorem nL_apply (γ : ℝ) (h : PField) (B : Set ℝ) : nL γ h B = (ENNReal.ofReal (S04.gap γ))⁻¹ * ML γ h B := rfl
theorem meas_nL (γ : ℝ) {B : Set ℝ} (hB : MeasurableSet B) : Measurable fun h => nL γ h B :=
  ((Measure.measurable_coe hB).comp (measurable_ML γ)).const_mul _

/-- The length near the angle `θ` is a length near 0 of the turned field. -/
theorem near_le (hγ : γ ∈ Ioo 0 2) (θ : ℝ) {δ : ℝ} (hδ : δ < π) :
    ∀ᵐ h ∂freeP, nL γ h {y | y ∈ Jc ∧ |y - θ| ≤ δ} ≤ nL γ (rot θ h) (Icc (-δ) δ) := by
  filter_upwards [ML_rot hγ θ] with h hh
  have hB : MeasurableSet (Ir θ ∩ Icc (-δ) δ) := (flat_Vr θ).1.measurableSet.inter measurableSet_Icc
  have h1 := hh _ inter_subset_left hB
  rw [nL_apply, nL_apply]
  refine mul_le_mul_right ?_ _
  refine (measure_mono fun y hy => ?_).trans (h1.ge.trans (measure_mono inter_subset_right))
  refine ⟨y - θ, ⟨⟨hy.2.trans_lt hδ, ?_⟩, abs_le.1 hy.2⟩, by simp⟩
  rw [sub_add_cancel]; exact abs_lt.2 hy.1

theorem near_lint (hγ : γ ∈ Ioo 0 2) (θ : ℝ) {δ : ℝ} (hδ : δ < π) {F : ℝ≥0∞ → ℝ≥0∞} (hF : Monotone F) (mF : Measurable F) :
    ∫⁻ h, F (nL γ h {y | y ∈ Jc ∧ |y - θ| ≤ δ}) ∂freeP ≤ ∫⁻ h, F (nL γ h (Icc (-δ) δ)) ∂freeP := by
  refine (lintegral_mono_ae ((near_le hγ θ hδ).mono fun h hh => hF hh)).trans (le_of_eq ?_)
  exact (mp_rot' θ).lintegral_comp (f := fun h => F (nL γ h (Icc (-δ) δ))) (mF.comp (meas_nL γ measurableSet_Icc))

/-! ## The arc near 1, by the half-plane -/

theorem near_one {x : ℝ} (hx : x ∈ Icc (-(1 / 2) : ℝ) (1 / 2)) : ‖1 - E x‖ ≤ 1 / 2 ∧ 3 / 2 ≤ ‖1 + E x‖ ∧ ‖1 + E x‖ ≤ 2 := by
  have h1 : ‖1 - E x‖ ≤ 1 / 2 := by
    rw [norm_sub_rev]
    exact (Real.norm_exp_I_mul_ofReal_sub_one_le (x := x)).trans (abs_le.2 ⟨by linarith [hx.1], hx.2⟩)
  have h2 : ‖(2 : ℂ)‖ ≤ ‖1 + E x‖ + ‖1 - E x‖ := by
    have := norm_add_le (1 + E x) (1 - E x)
    rwa [show 1 + E x + (1 - E x) = 2 by ring] at this
  have h3 := norm_add_le (1 : ℂ) (E x)
  rw [norm_one, norm_Er] at h3
  rw [Complex.norm_ofNat] at h2
  exact ⟨h1, by linarith, by linarith⟩

theorem half_J : Icc (-(1 / 2) : ℝ) (1 / 2) ⊆ Jc := fun x hx =>
  ⟨by linarith [hx.1, Real.pi_gt_three], by linarith [hx.2, Real.pi_gt_three]⟩

theorem gi_mem {x : ℝ} (hx : x ∈ Icc (-(1 / 2) : ℝ) (1 / 2)) : gi x ∈ Icc (-(1 / 2) : ℝ) (1 / 2) := by
  obtain ⟨h1, h2, -⟩ := near_one hx
  refine abs_le.1 ((Complex.abs_re_le_norm _).trans ?_)
  unfold fi
  rw [rootH_eq, den_I, norm_div, norm_mul, norm_ww, norm_mul, norm_neg, Complex.norm_I, one_pow, one_mul, one_mul, div_le_iff₀ (by linarith)]
  linarith

theorem edge_up (hγ : γ ∈ Ioo 0 2) : ∀ᵐ G ∂S24N8A.fr, nL γ (comp pWin fi G) (Icc (-(1 / 2)) (1 / 2)) ≤
    ex (2 * Real.log 2) * S04.boundaryBelow γ univ G (Icc (-(1 / 2)) (1 / 2)) := by
  filter_upwards [good_fr hγ] with G hG
  have hA : MeasurableSet (Icc (-(1 / 2) : ℝ) (1 / 2)) := measurableSet_Icc
  have h1 := (good_comp hγ hG).2 _ half_J hA
  have h2 := (S03A4.edge_chart hγ (S08L.flat_open isOpen_univ) hG chart_fi).2.2.2 _ half_J hA
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h3 : ML γ (comp pWin fi G) (Icc (-(1 / 2)) (1 / 2)) ≤ ex (2 * Real.log 2) * edgeLen γ univ G (Icc (-(1 / 2)) (1 / 2)) := by
    rw [h1]
    refine (setLIntegral_mono measurable_const fun x hx => ex_mono (y := 2 * Real.log 2) ?_).trans ?_
    · obtain ⟨-, a1, a2⟩ := near_one hx
      have hq := P93.gQ hγ
      have a3 : -Real.log 2 ≤ Real.log (2 / ‖1 + E x‖ ^ 2) := by
        rw [← Real.log_inv]
        refine Real.log_le_log (by norm_num) ?_
        rw [le_div_iff₀ (by positivity)]; nlinarith
      unfold ci
      nlinarith [mul_le_mul_of_nonneg_left a3 hq.1]
    · rw [setLIntegral_const, h2]
      have hs : gi '' Icc (-(1 / 2)) (1 / 2) ⊆ Icc (-(1 / 2)) (1 / 2) := by rintro _ ⟨x, hx, rfl⟩; exact gi_mem hx
      exact mul_le_mul_right (measure_mono hs) _
  rw [nL_apply]
  show _ ≤ _ * ((ENNReal.ofReal (S04.gap γ))⁻¹ * _)
  rw [mul_left_comm]
  exact mul_le_mul_right h3 _

theorem nL_fin (hγ : γ < 2) (h : PField) {K : Set ℝ} (hK : IsCompact K) (hJ : K ⊆ Jc) : nL γ h K < ⊤ :=
  ENNReal.mul_lt_top (P93.gap_ne hγ).lt_top ((ML_props γ h).2 K hK hJ)

theorem base_free (hC : S04.U4_2_local_chaos) : ∃ q γ₀ : ℝ, 0 < q ∧ q ≤ 1 ∧ γ₀ ∈ Ico (0 : ℝ) 2 ∧ ∃ C : ℝ≥0∞, C < ⊤ ∧
    ∀ γ ∈ Ioo γ₀ 2, ∫⁻ h, nL γ h (Icc (-(1 / 2)) (1 / 2)) ^ q ∂freeP ≤ C := by
  obtain ⟨q, γ₀, hq, hq1, hγ₀, C, hCt, hb⟩ := P604.base_edge hC
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨q, γ₀, hq, hq1, hγ₀, ex (Real.log 2) ^ q * (ex (2 * Real.log 2) ^ q * C), ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg hq.le (ex_ne_top _)) (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hq.le (ex_ne_top _)) hCt), fun γ hγ' => ?_⟩
  have hγ : γ ∈ Ioo (0 : ℝ) 2 := ⟨hγ₀.1.trans_lt hγ'.1, hγ'.2⟩
  have hA : MeasurableSet (Icc (-(1 / 2) : ℝ) (1 / 2)) := measurableSet_Icc
  have cp : ContinuousOn (fun z => γ / 2 * q * pw Complex.I z) (Sc Jc) := (continuous_pw Iim).continuousOn.const_mul _
  have sc : ∀ k : PField, GoodL γ k → ∀ u, nL γ (shift k u) (Icc (-(1 / 2)) (1 / 2)) = ex (γ / 2 * u) * nL γ k (Icc (-(1 / 2)) (1 / 2)) := fun k hk u => by
    rw [nL_apply, nL_apply, (good_shift hk u).2, Measure.smul_apply, smul_eq_mul, mul_left_comm]
  have t := P604.transfer (κ := γ / 2) (q := q) (Z := fun k => nL γ k (Icc (-(1 / 2)) (1 / 2))) (half_pos hγ.1) hq (meas_nL γ hA)
    ((good_fr hγ).mono fun G hG => sc _ (good_comp hγ hG).1) ((good_free hγ).mono fun h hh => sc _ (good_add hh cp).1)
    (ae_of_all _ fun h => (nL_fin hγ.2 _ isCompact_Icc half_J).ne)
  have low : ∀ᵐ h ∂freeP, nL γ h (Icc (-(1 / 2)) (1 / 2)) ≤
      ex (Real.log 2) * nL γ (h + regular pWin fun z => γ / 2 * q * pw Complex.I z) (Icc (-(1 / 2)) (1 / 2)) := by
    filter_upwards [good_free hγ] with h hh
    rw [nL_apply, nL_apply, mul_left_comm, (good_add hh cp).2, withDensity_apply _ hA]
    refine mul_le_mul_right ?_ _
    have h1 : ex (-Real.log 2) * ML γ h (Icc (-(1 / 2)) (1 / 2)) ≤
        ∫⁻ x in Icc (-(1 / 2) : ℝ) (1 / 2), ENNReal.ofReal (Real.exp (γ / 2 * (γ / 2 * q * pw Complex.I (E x)))) ∂ML γ h := by
      rw [← setLIntegral_const]
      refine setLIntegral_mono' hA fun x hx => ex_mono ?_
      obtain ⟨-, a1, -⟩ := near_one hx
      have a2 : -Real.log 2 ≤ pw Complex.I (E x) := by
        have b1 : ‖den Complex.I (E x)‖ = ‖1 + E x‖ := by rw [den_I, norm_mul, norm_neg, Complex.norm_I, one_mul]
        have b2 : 0 ≤ Real.log (max ‖den Complex.I (E x)‖ (‖Complex.I‖ ^ 2 * ‖1 - E x‖)) :=
          Real.log_nonneg (le_max_of_le_left (by rw [b1]; linarith))
        unfold pw
        have b3 : ‖Complex.I‖ ^ 2 * (2 * Complex.I.im) = 2 := by rw [Complex.norm_I, Complex.I_im]; norm_num
        rw [b3]
        linarith
      have a3 : 0 ≤ γ / 2 * (γ / 2 * q) ∧ γ / 2 * (γ / 2 * q) ≤ 1 := by
        have c1 : 0 < γ / 2 := half_pos hγ.1
        have c2 : γ / 2 ≤ 1 := by linarith [hγ.2]
        exact ⟨by positivity, by nlinarith [mul_le_mul c2 c2 c1.le zero_le_one, mul_pos c1 c1]⟩
      nlinarith [mul_le_mul_of_nonneg_left a2 a3.1]
    calc ML γ h (Icc (-(1 / 2)) (1 / 2)) = ex (Real.log 2) * (ex (-Real.log 2) * ML γ h (Icc (-(1 / 2)) (1 / 2))) := by
          rw [← mul_assoc, ← ex_add, add_neg_cancel, ex_zero, one_mul]
      _ ≤ _ := mul_le_mul_right h1 _
  have cst : ∀ c : ℝ, ex c ^ q ≠ ⊤ := fun c => ENNReal.rpow_ne_top_of_nonneg hq.le (ex_ne_top c)
  calc _ ≤ ∫⁻ h, ex (Real.log 2) ^ q * nL γ (h + regular pWin fun z => γ / 2 * q * pw Complex.I z) (Icc (-(1 / 2)) (1 / 2)) ^ q ∂freeP :=
        lintegral_mono_ae (low.mono fun h hh => (ENNReal.rpow_le_rpow hh hq.le).trans (ENNReal.mul_rpow_of_nonneg _ _ hq.le).le)
    _ = ex (Real.log 2) ^ q * ∫⁻ h, nL γ (h + regular pWin fun z => γ / 2 * q * pw Complex.I z) (Icc (-(1 / 2)) (1 / 2)) ^ q ∂freeP :=
        lintegral_const_mul' _ _ (cst _)
    _ ≤ _ := by
        refine mul_le_mul_right (t.trans ?_) _
        refine (lintegral_mono_ae ((edge_up hγ).mono fun h hh => (ENNReal.rpow_le_rpow hh hq.le).trans (ENNReal.mul_rpow_of_nonneg _ _ hq.le).le)).trans ?_
        rw [lintegral_const_mul' _ _ (cst _)]
        exact mul_le_mul_right (hb γ hγ') _

/-! ## The whole circle -/

theorem rpow_sum_le {ι : Type} (s : Finset ι) (f : ι → ℝ≥0∞) {q : ℝ} (h0 : 0 < q) (h1 : q ≤ 1) : (∑ i ∈ s, f i) ^ q ≤ ∑ i ∈ s, f i ^ q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h0]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (ENNReal.rpow_add_le_add_rpow _ _ h0.le h1).trans (add_le_add_right ih _)

theorem cover : Jc ⊆ ⋃ k ∈ Finset.range 15, {y | y ∈ Jc ∧ |y - ((k : ℝ) / 2 - 7 / 2)| ≤ 1 / 2} := fun y hy => by
  have hp := Real.pi_lt_four
  have h0 : 0 ≤ 2 * y + 8 := by linarith [hy.1]
  have h1 := Nat.floor_le h0
  have h2 := Nat.lt_floor_add_one (2 * y + 8)
  have h3 : 1 ≤ ⌊2 * y + 8⌋₊ ∨ ⌊2 * y + 8⌋₊ = 0 := by omega
  set m := ⌊2 * y + 8⌋₊
  have hm : m < 16 := by
    have : (m : ℝ) < 16 := by linarith [hy.2]
    exact_mod_cast this
  rcases h3 with h3 | h3
  · refine mem_iUnion₂.2 ⟨m - 1, Finset.mem_range.2 (by omega), hy, abs_le.2 ?_⟩
    push_cast [Nat.cast_sub h3]
    constructor <;> linarith
  · refine mem_iUnion₂.2 ⟨0, by simp, hy, abs_le.2 ?_⟩
    rw [h3] at h2
    push_cast at h2 ⊢
    constructor <;> linarith [hy.1, Real.pi_lt_d2]

/-- **Uniform moment of the length.** -/
theorem free_moment (hC : S04.U4_2_local_chaos) : ∃ q γ₀ : ℝ, 0 < q ∧ q ≤ 1 ∧ γ₀ ∈ Ico (0 : ℝ) 2 ∧ ∃ C : ℝ≥0∞, C < ⊤ ∧
    ∀ γ ∈ Ioo γ₀ 2, ∫⁻ h, nL γ h Jc ^ q ∂freeP ≤ C := by
  obtain ⟨q, γ₀, hq, hq1, hγ₀, C, hCt, hb⟩ := base_free hC
  refine ⟨q, γ₀, hq, hq1, hγ₀, ∑ _k ∈ Finset.range 15, C, ENNReal.sum_lt_top.2 fun _ _ => hCt, fun γ hγ' => ?_⟩
  have hγ : γ ∈ Ioo (0 : ℝ) 2 := ⟨hγ₀.1.trans_lt hγ'.1, hγ'.2⟩
  have mS : ∀ θ : ℝ, MeasurableSet {y | y ∈ Jc ∧ |y - θ| ≤ 1 / 2} := fun θ =>
    measurableSet_Ioo.inter (measurableSet_le (measurable_id.sub_const θ).abs measurable_const)
  refine (lintegral_mono fun h => (ENNReal.rpow_le_rpow ((measure_mono cover).trans (measure_biUnion_finset_le _ _)) hq.le).trans
    (rpow_sum_le _ _ hq hq1)).trans ?_
  rw [lintegral_finsetSum _ fun k _ => (meas_nL γ (mS _)).pow_const q]
  exact Finset.sum_le_sum fun k _ => (near_lint hγ _ (by linarith [Real.pi_gt_three]) (ENNReal.monotone_rpow_of_nonneg hq.le)
    (measurable_id.pow_const q)).trans (hb γ hγ')

end CriticalFK.P845
