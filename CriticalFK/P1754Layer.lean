import CriticalFK.P1754Singular
import CriticalFK.P1426Limit

/-! P1754: the limit mass of one nuisance sweep with and without its duration cutoff. Both are at most a
constant times |l|^(-3/4) |r|^(-3/4), and so is their difference, with a constant which tends to 0. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1754

def clock (t : ℝ) : ℝ := Real.exp (-(t - 1) ^ 2 / 2)

/-- Limit mass of one sweep without a cutoff. -/
def full (ζ : ℝ × ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (clock t * S12.cauchyPairDensity t ζ)

def ends (ζ : ℝ × ℝ) : ℝ≥0∞ := sing ζ.1 * sing ζ.2

def tail (m : ℕ) : ℝ≥0∞ :=
  ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (clock t * (1 - P1298.timeCut m t)) *
    ENNReal.ofReal t ^ (-(1/2) : ℝ)

def all : ℝ≥0∞ := ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (clock t) * ENNReal.ofReal t ^ (-(1/2) : ℝ)

theorem clock_pos (t : ℝ) : 0 < clock t := Real.exp_pos _
theorem clock_le (t : ℝ) : clock t ≤ 1 := P1426.exp_le t
theorem clock_measurable : Measurable clock := by unfold clock; fun_prop
theorem cut_measurable (m : ℕ) : Measurable (P1298.timeCut m) := (P1298.timeCut_continuous m).measurable

theorem one_side {t : ℝ} (ht : 0 < t) (x : ℝ) :
    ENNReal.ofReal (F05.cauchyDensity (Real.pi * t / 2) x) ≤ ENNReal.ofReal t ^ (-(1/4) : ℝ) * sing x := by
  have hπ := Real.pi_gt_three
  set d := F05.cauchyDensity (Real.pi * t / 2) x with hd
  set s := Real.pi * t / 2 with hs
  have hs0 : 0 < s := by positivity
  have hst : t ≤ s := by simp only [hs]; nlinarith
  have h1 : ENNReal.ofReal d ≤ (ENNReal.ofReal t)⁻¹ := by
    rw [← ENNReal.ofReal_inv_of_pos ht]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hd, F05.cauchyDensity, div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ ht]
    nlinarith [mul_pos hs0 ht, sq_nonneg x, sq_nonneg s, mul_nonneg (by linarith : 0 ≤ Real.pi - 1) (add_nonneg (sq_nonneg s) (sq_nonneg x))]
  have h2 : ENNReal.ofReal d ≤ (ENNReal.ofReal |x|)⁻¹ := by
    by_cases hx : x = 0
    · simp [hx]
    have hx0 : 0 < |x| := abs_pos.2 hx
    rw [← ENNReal.ofReal_inv_of_pos hx0]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hd, F05.cauchyDensity, div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ hx0,
      ← sq_abs x]
    nlinarith [sq_nonneg (s - |x|), mul_pos hs0 hx0,
      mul_nonneg (by linarith : 0 ≤ Real.pi - 1) (add_nonneg (sq_nonneg s) (sq_nonneg |x|))]
  calc ENNReal.ofReal d = ENNReal.ofReal d ^ (1/4 : ℝ) * ENNReal.ofReal d ^ (3/4 : ℝ) := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]; norm_num
    _ ≤ (ENNReal.ofReal t)⁻¹ ^ (1/4 : ℝ) * (ENNReal.ofReal |x|)⁻¹ ^ (3/4 : ℝ) :=
        mul_le_mul' (ENNReal.rpow_le_rpow h1 (by norm_num)) (ENNReal.rpow_le_rpow h2 (by norm_num))
    _ = _ := by rw [ENNReal.inv_rpow, ENNReal.inv_rpow, sing, ENNReal.rpow_neg, ENNReal.rpow_neg]

theorem two_sides {t : ℝ} (ht : 0 < t) (ζ : ℝ × ℝ) :
    ENNReal.ofReal (S12.cauchyPairDensity t ζ) ≤ ENNReal.ofReal t ^ (-(1/2) : ℝ) * ends ζ := by
  have hπ := Real.pi_pos
  have h0 : 0 ≤ F05.cauchyDensity (Real.pi * t / 2) ζ.1 := by unfold F05.cauchyDensity; positivity
  rw [S12.cauchyPairDensity, ENNReal.ofReal_mul h0]
  refine (mul_le_mul' (one_side ht ζ.1) (one_side ht ζ.2)).trans (le_of_eq ?_)
  have e : ENNReal.ofReal t ^ (-(1/2) : ℝ) =
      ENNReal.ofReal t ^ (-(1/4) : ℝ) * ENNReal.ofReal t ^ (-(1/4) : ℝ) := by
    rw [← ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.2 ht).ne' ENNReal.ofReal_ne_top]; norm_num
  rw [e, ends]; ring

theorem layer_univ (m : ℕ) (ζ : ℝ × ℝ) : P1426.limitLayer m ζ univ =
    ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (P1426.weight m ζ t) := by
  rw [P1426.limitLayer, Measure.compProd_apply_univ, P1426.durationLaw,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, restrict_Ioi_eq_restrict_Ici]

theorem dens_measurable (ζ : ℝ × ℝ) : Measurable fun t => S12.cauchyPairDensity t ζ := by
  unfold S12.cauchyPairDensity F05.cauchyDensity; fun_prop

theorem layer_le (m : ℕ) (ζ : ℝ × ℝ) : P1426.limitLayer m ζ univ ≤ full ζ := by
  rw [layer_univ]
  refine setLIntegral_mono' measurableSet_Ioi fun t ht => ENNReal.ofReal_le_ofReal ?_
  have h := P1298.timeCut_mem m t
  have h2 := (P442.dens_pos ht ζ).le
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (Real.exp_pos _).le h.2) h2

theorem full_le (ζ : ℝ × ℝ) : full ζ ≤ all * ends ζ := by
  unfold full all
  have hcl := clock_measurable
  rw [← lintegral_mul_const _ (by fun_prop)]
  refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
  rw [ENNReal.ofReal_mul (clock_pos t).le, mul_assoc]
  exact mul_le_mul_right (two_sides ht ζ) _

theorem full_close (m : ℕ) (ζ : ℝ × ℝ) :
    full ζ ≤ P1426.limitLayer m ζ univ + tail m * ends ζ := by
  have hc := cut_measurable m
  have hcl := clock_measurable
  rw [layer_univ, tail, ← lintegral_mul_const _ (by fun_prop),
    ← lintegral_add_left (P1426.weight_measurable m ζ).ennreal_ofReal]
  refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
  have h := P1298.timeCut_mem m t
  have h2 := (P442.dens_pos ht ζ).le
  have h3 : 0 ≤ clock t * (1 - P1298.timeCut m t) :=
    mul_nonneg (clock_pos t).le (by linarith [h.2])
  have e : clock t * S12.cauchyPairDensity t ζ = P1426.weight m ζ t +
      clock t * (1 - P1298.timeCut m t) * S12.cauchyPairDensity t ζ := by
    unfold P1426.weight clock; ring
  rw [e, ENNReal.ofReal_add (P1426.weight_nonneg m ζ t) (mul_nonneg h3 h2), ENNReal.ofReal_mul h3,
    mul_assoc]
  exact add_le_add le_rfl (mul_le_mul_right (two_sides ht ζ) _)

theorem tail_le (m : ℕ) : tail m ≤ all := by
  refine setLIntegral_mono' measurableSet_Ioi fun t _ => mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  have h := P1298.timeCut_mem m t
  exact mul_le_of_le_one_right (clock_pos t).le (by linarith [h.1])

theorem all_finite : all < ∞ := by
  have h1 : ∫⁻ t in Ioc (0:ℝ) 1, ENNReal.ofReal t ^ (-(1/2) : ℝ) < ∞ := by
    have h : IntegrableOn (fun x : ℝ => x ^ (-(1/2) : ℝ)) (Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
    refine lt_of_eq_of_lt (setLIntegral_congr_fun measurableSet_Ioc fun x hx => ?_) h.lintegral_lt_top
    simp only [ENNReal.ofReal_rpow_of_pos hx.1]
  have h2 : ∫⁻ t, ENNReal.ofReal (clock t) < ∞ := by
    have h := lintegral_sub_right_eq_self (μ := (volume : Measure ℝ)) bell 1
    exact lt_of_eq_of_lt h bell_lintegral
  have hsub : ∀ t ∈ Ioi (0:ℝ), ENNReal.ofReal (clock t) * ENNReal.ofReal t ^ (-(1/2) : ℝ) ≤
      (Ioc (0:ℝ) 1).indicator (fun t => ENNReal.ofReal t ^ (-(1/2) : ℝ)) t +
        ENNReal.ofReal (clock t) := by
    intro t ht
    by_cases h : t ≤ 1
    · rw [indicator_of_mem (show t ∈ Ioc (0:ℝ) 1 from ⟨ht, h⟩)]
      exact (mul_le_of_le_one_left zero_le (ENNReal.ofReal_le_one.2 (clock_le t))).trans le_self_add
    · refine le_trans (mul_le_of_le_one_right zero_le ?_) le_add_self
      rw [ENNReal.rpow_neg, ENNReal.inv_le_one]
      exact ENNReal.one_le_rpow (by simpa using (not_le.1 h).le) (by norm_num)
  refine (setLIntegral_mono' measurableSet_Ioi hsub).trans_lt ?_
  rw [lintegral_add_right _ clock_measurable.ennreal_ofReal]
  refine ENNReal.add_lt_top.2 ⟨(setLIntegral_le_lintegral _ _).trans_lt ?_,
    (setLIntegral_le_lintegral _ _).trans_lt h2⟩
  rwa [lintegral_indicator measurableSet_Ioc]

theorem tail_tendsto : Tendsto tail atTop (𝓝 0) := by
  have h : Tendsto tail atTop (𝓝 (∫⁻ _t in Ioi (0:ℝ), 0)) := by
    refine tendsto_lintegral_of_dominated_convergence
      (fun t => ENNReal.ofReal (clock t) * ENNReal.ofReal t ^ (-(1/2) : ℝ)) (fun m => ?_)
      (fun m => ae_of_all _ fun t => ?_) all_finite.ne ?_
    · have hc := cut_measurable m
      have hcl := clock_measurable
      fun_prop
    · refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
      have h := P1298.timeCut_mem m t
      exact mul_le_of_le_one_right (clock_pos t).le (by linarith [h.1])
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have h1 : Tendsto (fun m => clock t * (1 - P1298.timeCut m t)) atTop (𝓝 0) := by
        simpa using ((P1298.timeCut_tendsto ht).const_sub 1).const_mul (clock t)
      have h2 := ENNReal.tendsto_ofReal h1
      rw [ENNReal.ofReal_zero] at h2
      have h3 : ENNReal.ofReal t ^ (-(1/2) : ℝ) ≠ ∞ := by
        rw [ENNReal.ofReal_rpow_of_pos ht]; exact ENNReal.ofReal_ne_top
      simpa using ENNReal.Tendsto.mul_const h2 (Or.inr h3)
  simpa using h

/-- Products of factors which are close relative to s. -/
theorem prod_close {ι : Type*} (S : Finset ι) (h H s : ι → ℝ≥0∞) (δ C : ℝ≥0∞) (hδ : δ ≤ C)
    (h1 : ∀ i, H i ≤ h i + δ * s i) (h2 : ∀ i, h i ≤ C * s i) :
    ∏ i ∈ S, H i ≤ ∏ i ∈ S, h i + δ * ((1 + 2 * C) ^ S.card * ∏ i ∈ S, s i) := by
  have hC : C ≤ 1 + 2 * C := by
    calc C ≤ C + C := le_self_add
      _ = 2 * C := (two_mul C).symm
      _ ≤ _ := le_add_self
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    set A := ∏ i ∈ S, h i
    set B := ∏ i ∈ S, s i
    set K := (1 + 2 * C) ^ S.card
    have hA : A ≤ K * B := by
      refine (Finset.prod_le_prod fun i _ => (h2 i).trans (mul_le_mul_left hC _)).trans (le_of_eq ?_)
      rw [Finset.prod_mul_distrib, Finset.prod_const]
    calc H i * ∏ i ∈ S, H i ≤ (h i + δ * s i) * (A + δ * (K * B)) := mul_le_mul' (h1 i) ih
      _ = h i * A + (δ * s i * A + (h i + δ * s i) * (δ * (K * B))) := by ring
      _ ≤ h i * A + (δ * s i * (K * B) + (C * s i + C * s i) * (δ * (K * B))) := by
          gcongr
          exact h2 i
      _ = _ := by rw [pow_succ]; ring

end CriticalFK.P1754
