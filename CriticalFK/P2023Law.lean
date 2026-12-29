import Mathlib.Probability.StrongLaw
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.CDF
import Mathlib.Data.Nat.Nth

/-! P2023: the empirical law of a sequence along a set of indices, and what it says about a change of unit. -/
noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal Classical
namespace CriticalFK.P2023

/-- Number of indices below n in K. -/
def cnt (K : Set ℕ) (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, if i ∈ K then 1 else 0

/-- The values X k, k in K, have the empirical law F. -/
def Fair (F : ℝ → ℝ) (X : ℕ → ℝ) (K : Set ℕ) : Prop :=
  ∀ s : ℚ, Tendsto (fun n => cnt {i | i ∈ K ∧ X i ≤ s} n / cnt K n) atTop (𝓝 (F s))

theorem cnt_eq (K : Set ℕ) (n : ℕ) : cnt K n = Nat.count (· ∈ K) n := by
  unfold cnt
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, Nat.count_succ]; push_cast; split_ifs <;> simp

theorem cnt_nonneg (K : Set ℕ) (n : ℕ) : 0 ≤ cnt K n := by rw [cnt_eq]; positivity

theorem cnt_mono {K L : Set ℕ} (h : K ⊆ L) (n : ℕ) : cnt K n ≤ cnt L n :=
  Finset.sum_le_sum fun i _ => by
    by_cases h1 : i ∈ K
    · rw [ite_eq_left h1, ite_eq_left (h h1)]
    · rw [ite_eq_right h1]; split_ifs <;> norm_num

theorem count_atTop {K : Set ℕ} (hK : K.Infinite) : Tendsto (Nat.count (· ∈ K)) atTop atTop := by
  refine tendsto_atTop_atTop.2 fun b => ⟨Nat.nth (· ∈ K) b, fun n hn => ?_⟩
  have h := Nat.count_monotone (· ∈ K) hn
  rwa [Nat.count_nth_of_infinite (p := (· ∈ K)) hK] at h

/-- Sums over K are sums over the ranks in K. -/
theorem sum_nth (K : Set ℕ) (Y : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, if i ∈ K then Y i else 0) = ∑ k ∈ Finset.range (Nat.count (· ∈ K) n), Y (Nat.nth (· ∈ K) k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.count_succ]
    by_cases h : n ∈ K
    · rw [ite_eq_left h, ite_eq_left h, Finset.sum_range_succ, Nat.nth_count h]
    · rw [ite_eq_right h, ite_eq_right h, add_zero, add_zero]

/-- **Independent values with one law are fair along every infinite set.** -/
theorem fair_iid {N : Type} [MeasurableSpace N] (ν : Measure N) [IsProbabilityMeasure ν] (g : ℕ → N → ℝ) (hg : ∀ i, Measurable (g i))
    (ρ : Measure ℝ) (hρ : ∀ i, ν.map (g i) = ρ) {K : Set ℕ} (hK : K.Infinite) :
    ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ => ν), Fair (fun s => ρ.real (Iic s)) (fun i => g i (x i)) K := by
  refine ae_all_iff.2 fun s => ?_
  set P := Measure.infinitePi (fun _ : ℕ => ν)
  let φ : ℝ → ℝ := (Iic (s : ℝ)).indicator 1
  have hφ : Measurable φ := measurable_one.indicator measurableSet_Iic
  let k : ℕ → ℕ := Nat.nth (· ∈ K)
  have hk : Function.Injective k := (Nat.nth_strictMono hK).injective
  let Y : ℕ → (ℕ → N) → ℝ := fun m x => φ (g (k m) (x (k m)))
  have mY : ∀ m, Measurable (Y m) := fun m => hφ.comp ((hg _).comp (measurable_pi_apply _))
  have hind : iIndepFun Y P := by
    have h : iIndepFun (fun i (x : ℕ → N) => φ (g i (x i))) P := iIndepFun_infinitePi (X := fun i x => φ (g i x)) fun i => hφ.comp (hg i)
    exact h.precomp hk
  have hev : ∀ i, P.map (fun x => x i) = ν := fun i => Measure.infinitePi_map_eval _ i
  have hlaw : ∀ m, P.map (Y m) = ρ.map φ := fun m => by
    rw [← hρ (k m), Measure.map_map hφ (hg _), ← hev (k m), Measure.map_map (hφ.comp (hg _)) (measurable_pi_apply _)]; rfl
  have hid : ∀ m, IdentDistrib (Y m) (Y 0) P P := fun m => ⟨(mY m).aemeasurable, (mY 0).aemeasurable, by rw [hlaw, hlaw]⟩
  have hint : Integrable (Y 0) P := by
    refine Integrable.of_bound (mY 0).aestronglyMeasurable 1 (.of_forall fun x => ?_)
    change ‖φ _‖ ≤ 1
    simp only [φ, indicator]; split_ifs <;> simp
  have hmean : ∫ x, Y 0 x ∂P = ρ.real (Iic (s : ℝ)) := by
    have h1 : ∫ x, Y 0 x ∂P = ∫ r, φ r ∂ρ := by
      rw [← hρ (k 0), ← hev (k 0), Measure.map_map (hg _) (measurable_pi_apply _),
        integral_map ((hg _).comp (measurable_pi_apply _)).aemeasurable hφ.aestronglyMeasurable]; rfl
    rw [h1, integral_indicator_one measurableSet_Iic]
  filter_upwards [strong_law_ae_real Y hint (fun i j hij => hind.indepFun hij) hid] with x hx
  rw [hmean] at hx
  refine (hx.comp (count_atTop hK)).congr fun n => ?_
  have e : cnt {i | i ∈ K ∧ g i (x i) ≤ s} n = ∑ i ∈ Finset.range n, if i ∈ K then φ (g i (x i)) else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h1 : i ∈ K <;> by_cases h2 : g i (x i) ≤ s <;> simp [φ, h1, h2]
  rw [e, cnt_eq K, sum_nth K (fun i => φ (g i (x i)))]
  rfl

/-- A distribution function without mass at 0 and at infinity. -/
structure Proper (F : ℝ → ℝ) : Prop where
  zero : Tendsto F (𝓝[>] 0) (𝓝 0)
  one : Tendsto F atTop (𝓝 1)

theorem proper_of (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (h : ρ (Iic 0) = 0) : Proper fun s => ρ.real (Iic s) := by
  constructor
  · have h1 := (cdf ρ).right_continuous 0
    have h2 : cdf ρ 0 = 0 := by rw [cdf_eq_real, measureReal_def, h]; simp
    have h3 := (continuousWithinAt_Ioi_iff_Ici.2 h1).tendsto
    rw [h2] at h3
    exact h3.congr fun s => cdf_eq_real ρ s
  · exact (tendsto_cdf_atTop ρ).congr fun s => cdf_eq_real ρ s

/-- One direction: the values cannot grow by a factor. -/
theorem no_growth {F : ℝ → ℝ} (hF : Proper F) {X X' : ℕ → ℝ} {K : Set ℕ} (h : Fair F X K) (h' : Fair F X' K) {c : ℝ}
    (hX : ∀ i ∈ K, X' i = c * X i) (h0 : ∀ i ∈ K, 0 < X i) : c ≤ 1 := by
  by_contra hc
  obtain ⟨d, hd1, hd2⟩ := exists_rat_btwn (not_le.1 hc)
  have hd : (1 : ℚ) < d := by exact_mod_cast hd1
  have hd0 : (0 : ℝ) < d := one_pos.trans hd1
  have step : ∀ s : ℚ, 0 < s → F s ≤ F ((s / d : ℚ) : ℝ) := fun s hs => by
    refine le_of_tendsto_of_tendsto' (h' s) (h (s / d)) fun n => ?_
    have h2 : {i | i ∈ K ∧ X' i ≤ s} ⊆ {i | i ∈ K ∧ X i ≤ ((s / d : ℚ) : ℝ)} := fun i hi => by
      refine ⟨hi.1, ?_⟩
      have h1 : c * X i ≤ s := by rw [← hX i hi.1]; exact hi.2
      push_cast
      rw [le_div_iff₀ hd0]
      nlinarith [h0 i hi.1]
    exact div_le_div_of_nonneg_right (cnt_mono h2 n) (cnt_nonneg K n)
  have iter : ∀ (s : ℚ), 0 < s → ∀ n : ℕ, F s ≤ F ((s / d ^ n : ℚ) : ℝ) := fun s hs n => by
    induction n with
    | zero => simp
    | succ n ih =>
      refine ih.trans ((step _ (by positivity)).trans (le_of_eq ?_))
      congr 2; rw [div_div, pow_succ]
  have small : ∀ s : ℚ, 0 < s → F s ≤ 0 := fun s hs => by
    have h1 : Tendsto (fun n : ℕ => ((s / d ^ n : ℚ) : ℝ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => (s : ℝ) * ((d : ℝ)⁻¹) ^ n) atTop (𝓝 (s * 0)) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.2 hd0.le) (inv_lt_one_of_one_lt₀ hd1)).const_mul _
      rw [mul_zero] at h1
      refine h1.congr fun n => ?_
      push_cast; rw [inv_pow]; rfl
    have h2 : ∀ n : ℕ, ((s / d ^ n : ℚ) : ℝ) ∈ Ioi (0 : ℝ) := fun n => by
      have : (0 : ℚ) < s / d ^ n := by positivity
      rw [mem_Ioi]; exact_mod_cast this
    exact ge_of_tendsto' (hF.zero.comp (tendsto_nhdsWithin_iff.2 ⟨h1, .of_forall h2⟩)) (iter s hs)
  have h1 : (1 : ℝ) ≤ 0 := by
    refine le_of_tendsto (hF.one.comp (tendsto_natCast_atTop_atTop (R := ℝ))) ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have := small n (by exact_mod_cast hn)
    simpa using this
  linarith

/-- **Fair values fix the unit.** -/
theorem unit_eq {F : ℝ → ℝ} (hF : Proper F) {X X' : ℕ → ℝ} {K : Set ℕ} (h : Fair F X K) (h' : Fair F X' K) {c : ℝ} (hc : 0 < c)
    (hX : ∀ i ∈ K, X' i = c * X i) (h0 : ∀ i ∈ K, 0 < X i) : c = 1 := by
  refine le_antisymm (no_growth hF h h' hX h0) ?_
  have h1 := no_growth hF h' h (c := c⁻¹) (fun i hi => by rw [hX i hi, inv_mul_cancel_left₀ hc.ne']) fun i hi => by
    rw [hX i hi]; exact mul_pos hc (h0 i hi)
  exact (inv_le_one₀ hc).1 h1

end CriticalFK.P2023
