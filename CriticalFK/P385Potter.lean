import CriticalFK.P385VolumeRatios
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Global two-power bounds for the exact expected volume. -/
noncomputable section
open Filter Set Real
open scoped Topology
namespace CriticalFK.P385

def volumeProfile (x : ℝ) : ℝ := x ^ 2 / (1 + log x)

lemma volumeProfile_pos {x : ℝ} (hx : 1 ≤ x) : 0 < volumeProfile x := by
  exact div_pos (pow_pos (by linarith) 2) (by have := log_nonneg hx; linarith)

lemma volumeProfile_ratio {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    volumeProfile y / volumeProfile x =
      (y / x) ^ 2 * ((1 + log x) / (1 + log y)) := by
  unfold volumeProfile
  field_simp

lemma volumeProfile_potter {x y δ : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hδ : 0 < δ) :
    volumeProfile y / volumeProfile x ≤
      (1 + 1 / δ) * ((y / x) ^ (2 - δ) + (y / x) ^ (2 + δ)) := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hlx : 0 ≤ log x := log_nonneg hx
  have hly : 0 ≤ log y := log_nonneg hy
  have hr : 0 < y / x := div_pos hy0 hx0
  have hK : 1 ≤ 1 + 1 / δ := by linarith [one_div_pos.mpr hδ]
  have heq := volumeProfile_ratio hx hy
  rcases le_total x y with hxy | hyx
  · have hlogs : (1 + log x) / (1 + log y) ≤ 1 := by
      apply (div_le_one (by linarith)).mpr
      linarith [log_le_log hx0 hxy]
    have hr1 : 1 ≤ y / x := (one_le_div hx0).mpr hxy
    have hpow : (y / x) ^ 2 ≤ (y / x) ^ (2 + δ) := by
      rw [← rpow_two]
      exact rpow_le_rpow_of_exponent_le hr1 (by linarith)
    calc
      volumeProfile y / volumeProfile x ≤ (y / x) ^ 2 := by
        rw [heq]
        exact mul_le_of_le_one_right (sq_nonneg _) hlogs
      _ ≤ (y / x) ^ (2 - δ) + (y / x) ^ (2 + δ) :=
        hpow.trans (le_add_of_nonneg_left (rpow_nonneg hr.le _))
      _ ≤ _ := le_mul_of_one_le_left (by positivity) hK
  · have hxy1 : 1 ≤ x / y := (one_le_div hy0).mpr hyx
    have hlogratio : log x - log y = log (x / y) := (log_div hx0.ne' hy0.ne').symm
    have hlogs : (1 + log x) / (1 + log y) ≤ 1 + log (x / y) := by
      apply (div_le_iff₀ (by linarith : 0 < 1 + log y)).mpr
      rw [← hlogratio]
      nlinarith [log_le_log hy0 hyx]
    have hpow1 : 1 ≤ (x / y) ^ δ := one_le_rpow hxy1 hδ.le
    have hlogs' : (1 + log x) / (1 + log y) ≤
        (1 + 1 / δ) * (x / y) ^ δ := by
      have hh := log_le_rpow_div (div_pos hx0 hy0).le hδ
      calc
        _ ≤ 1 + log (x / y) := hlogs
        _ ≤ (x / y) ^ δ + (x / y) ^ δ / δ := add_le_add hpow1 hh
        _ = _ := by ring
    have hid : (y / x) ^ 2 * (x / y) ^ δ = (y / x) ^ (2 - δ) := by
      rw [rpow_sub hr, rpow_two]
      have hi : x / y = (y / x)⁻¹ := (inv_div _ _).symm
      rw [hi, inv_rpow hr.le]
      simp only [div_eq_mul_inv]
    calc
      volumeProfile y / volumeProfile x ≤
          (y / x) ^ 2 * ((1 + 1 / δ) * (x / y) ^ δ) := by
        rw [heq]
        exact mul_le_mul_of_nonneg_left hlogs' (sq_nonneg _)
      _ = (1 + 1 / δ) * (y / x) ^ (2 - δ) := by rw [← hid]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (rpow_nonneg hr.le _)) (by positivity)

lemma volume_profile_limit (h : S19.U10_5_volume) :
    Tendsto (fun p : ℕ => S19.V p / volumeProfile p) atTop (𝓝 (Real.pi ^ 2 / 4)) := by
  have hlog : Tendsto (fun p : ℕ => log (p : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hl := (hlog.const_div_atTop 1).add_const 1
  have ht := h.2.2.2.2.2.mul (hl.const_mul (Real.pi ^ 2 / 4))
  simp only [zero_add, mul_one, one_mul] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop 2] with p hp
  have hp' : (1 : ℝ) < p := by exact_mod_cast (by omega : 1 < p)
  dsimp [volumeProfile]
  field_simp [pi_ne_zero, (log_pos hp').ne', (show (p : ℝ) ≠ 0 by linarith)]

lemma pos_upper_bound_of_tendsto {f : ℕ → ℝ} {l : ℝ} (h : Tendsto f atTop (𝓝 l)) :
    ∃ C > 0, ∀ p, f p ≤ C := by
  obtain ⟨B, hB⟩ := (Metric.isBounded_range_of_tendsto f h).bddAbove
  refine ⟨max 1 B, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro p
  exact (hB (mem_range_self p)).trans (le_max_right _ _)

lemma volume_profile_bounds (h : S19.U10_5_volume) :
    ∃ U D : ℝ, 0 < U ∧ 0 < D ∧ ∀ p : ℕ, 0 < p →
      S19.V p ≤ U * volumeProfile p ∧ volumeProfile p ≤ D * S19.V p := by
  obtain ⟨U, hU, hu⟩ := pos_upper_bound_of_tendsto (volume_profile_limit h)
  obtain ⟨D, hD, hd⟩ := pos_upper_bound_of_tendsto
    ((volume_profile_limit h).inv₀ (by positivity : Real.pi ^ 2 / 4 ≠ 0))
  refine ⟨U, D, hU, hD, ?_⟩
  intro p hp
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hpp := volumeProfile_pos hp1
  have hvp := volume_pos h p hp
  refine ⟨(div_le_iff₀ hpp).mp (hu p), ?_⟩
  have hd' : volumeProfile p / S19.V p ≤ D := by simpa only [inv_div] using hd p
  exact (div_le_iff₀ hvp).mp hd'

/-- The global Potter clause requires only positivity at finite perimeters and
the explicit volume asymptotic. -/
theorem volume_potter_of (h : S19.U10_5_volume) :
    ∀ (δ : ℝ), δ > 0 → ∃ Cδ > 0, ∀ p > 0, ∀ q > 0,
      S19.V q / S19.V p ≤ Cδ *
        (((q : ℝ) / p) ^ (2 - δ) + ((q : ℝ) / p) ^ (2 + δ)) := by
  intro δ hδ
  obtain ⟨U, D, hU, hD, hb⟩ := volume_profile_bounds h
  refine ⟨U * D * (1 + 1 / δ), by positivity, ?_⟩
  intro p hp q hq
  have hpp := volumeProfile_pos (show (1 : ℝ) ≤ p by exact_mod_cast hp)
  have hqp := volumeProfile_pos (show (1 : ℝ) ≤ q by exact_mod_cast hq)
  have hvp := volume_pos h p hp
  have hbd : S19.V q / S19.V p ≤ U * D * (volumeProfile q / volumeProfile p) := by
    apply (div_le_iff₀ hvp).mpr
    have ht := mul_le_mul_of_nonneg_left (hb p hp).2
      (show 0 ≤ U * volumeProfile q / volumeProfile p by positivity)
    have he : U * volumeProfile q / volumeProfile p * volumeProfile p =
        U * volumeProfile q := div_mul_cancel₀ _ hpp.ne'
    rw [he] at ht
    exact (hb q hq).1.trans (by convert ht using 1 <;> ring)
  calc
    _ ≤ U * D * (volumeProfile q / volumeProfile p) := hbd
    _ ≤ U * D * ((1 + 1 / δ) *
        (((q : ℝ) / p) ^ (2 - δ) + ((q : ℝ) / p) ^ (2 + δ))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact volumeProfile_potter (x := (p : ℝ)) (y := (q : ℝ))
        (by exact_mod_cast hp) (by exact_mod_cast hq) hδ
    _ = _ := by ring

end CriticalFK.P385
