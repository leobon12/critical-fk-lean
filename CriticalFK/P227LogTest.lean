import CriticalFK.P202Green
import CriticalFK.P211Read

/-! A test of mass one spread over N + 1 dyadic annuli around a point. If a connected set of the
complement runs through all these annuli, the variance is at most a constant over N + 1. The test
may cross that set. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric IGBlueprint LQGMetric QuantumZipper
open scoped Classical
namespace CriticalFK.P227
open Lib.N30_2AnnulusBumps P211 InteractingSLE.GFF

/-- The radii. -/
def rad (n : ℕ) : ℝ := (1 / 4) ^ n
theorem rad_pos (n : ℕ) : 0 < rad n := by unfold rad; positivity
theorem rad_lt {i j : ℕ} (h : i < j) : 4 * rad j ≤ rad i := by
  have h1 : rad j ≤ rad (i + 1) := pow_le_pow_of_le_one (by norm_num) (by norm_num) h
  have h2 : rad (i + 1) = rad i * (1 / 4) := pow_succ _ _
  linarith
theorem rad_anti {i j : ℕ} (h : i ≤ j) : rad j ≤ rad i := pow_le_pow_of_le_one (by norm_num) (by norm_num) h

def ring1 (z : ℂ) (n : ℕ) : PlaneTest :=
  annulusBump z (rad n) (rad_pos n) (subset_univ _)

theorem ring1_supp {z w : ℂ} {n : ℕ} (h : ring1 z n w ≠ 0) : ‖w - z‖ ∈ Ioo (rad n / 2) (2 * rad n) :=
  tsupport_annulusBump z (rad n) (rad_pos n) _ (subset_tsupport _ h)

theorem ring1_off {z w : ℂ} {i j : ℕ} (hij : i ≠ j) : ring1 z i w * ring1 z j w = 0 := by
  by_contra h
  have h1 := ring1_supp (left_ne_zero_of_mul h)
  have h2 := ring1_supp (right_ne_zero_of_mul h)
  rcases lt_or_gt_of_ne hij with h3 | h3
  · linarith [rad_lt h3, h1.1, h2.2]
  · linarith [rad_lt h3, h1.2, h2.1]

/-- The average over the scales k, …, k + N. -/
def avg (z : ℂ) (k N : ℕ) : PlaneTest :=
  ((N : ℝ) + 1)⁻¹ • ∑ j ∈ Finset.range (N + 1), ring1 z (k + j)

theorem sum_coe (s : Finset ℕ) (f : ℕ → PlaneTest) (w : ℂ) : (∑ j ∈ s, f j) w = ∑ j ∈ s, f j w := by
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, P209.add_coe, ih]

theorem avg_apply (z : ℂ) (k N : ℕ) (w : ℂ) :
    avg z k N w = ((N : ℝ) + 1)⁻¹ * ∑ j ∈ Finset.range (N + 1), ring1 z (k + j) w := by
  rw [avg, P209.smul_coe, sum_coe]

theorem mass_avg (z : ℂ) (k N : ℕ) : mass (avg z k N) = 1 := by
  unfold mass
  simp only [avg_apply]
  rw [integral_const_mul, integral_finsetSum _ fun i _ => P209.test_integrable _]
  have : ∀ i ∈ Finset.range (N + 1), ∫ w, ring1 z (k + i) w = 1 := fun i _ => integral_annulusBump _ _ _ _
  rw [Finset.sum_congr rfl this]
  simp
  field_simp

theorem avg_supp (z : ℂ) (k N : ℕ) :
    tsupport (avg z k N : ℂ → ℝ) ⊆ {w : ℂ | ‖w - z‖ ∈ Ioo (rad (k + N) / 2) (2 * rad k)} := by
  have h1 : Function.support (avg z k N : ℂ → ℝ) ⊆
      ⋃ j ∈ Finset.range (N + 1), tsupport (ring1 z (k + j) : ℂ → ℝ) := fun w hw => by
    rw [Function.mem_support, avg_apply] at hw
    obtain ⟨j, hj, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hw)
    exact mem_iUnion₂.2 ⟨j, hj, subset_tsupport _ h⟩
  have h2 : IsClosed (⋃ j ∈ Finset.range (N + 1), tsupport (ring1 z (k + j) : ℂ → ℝ)) :=
    (Finset.range (N + 1)).finite_toSet.isClosed_biUnion fun j _ => isClosed_tsupport _
  intro w hw
  obtain ⟨j, hj, h⟩ := mem_iUnion₂.1 (closure_minimal h1 h2 hw)
  have h3 := tsupport_annulusBump z (rad (k + j)) (rad_pos _) _ h
  have h4 : j ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have h5 := rad_anti (Nat.add_le_add_left h4 k)
  have h6 := rad_anti (Nat.le_add_right k j)
  exact ⟨by linarith [h3.1], by linarith [h3.2]⟩

/-- The constant of one annulus. -/
def oneC : ℝ := 64 * expNegInvGlue 1 / bumpMass
theorem oneC_nonneg : 0 ≤ oneC := div_nonneg (mul_nonneg (by norm_num) (expNegInvGlue.nonneg _)) bumpMass_pos.le

theorem avg_weight (z : ℂ) (k N : ℕ) :
    ∫ w, (avg z k N w * ‖w - z‖) ^ 2 ≤ oneC / ((N : ℝ) + 1) := by
  have e : ∀ w, (avg z k N w * ‖w - z‖) ^ 2 =
      (((N : ℝ) + 1)⁻¹) ^ 2 * ∑ j ∈ Finset.range (N + 1), (ring1 z (k + j) w * ‖w - z‖) ^ 2 := fun w => by
    have h1 : (∑ j ∈ Finset.range (N + 1), ring1 z (k + j) w) ^ 2 =
        ∑ j ∈ Finset.range (N + 1), (ring1 z (k + j) w) ^ 2 := by
      rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.sum_eq_single i (fun j _ hji => ring1_off (by omega)) (fun h => absurd hi h), sq]
    rw [avg_apply, mul_pow, mul_pow, h1]
    simp only [mul_pow]
    rw [← Finset.sum_mul, mul_assoc]
  have hi : ∀ n, Integrable fun w => (ring1 z n w * ‖w - z‖) ^ 2 := fun n => by
    refine Continuous.integrable_of_hasCompactSupport
      (((ring1 z n).continuous.mul (continuous_id.sub continuous_const).norm).pow 2) ?_
    have hK₀ : HasCompactSupport (fun w => ring1 z n w * ‖w - z‖) := (ring1 z n).hasCompactSupport.mul_right
    exact hK₀.comp_left (g := fun t : ℝ => t ^ 2) (by simp)
  simp only [e]
  rw [integral_const_mul, integral_finsetSum _ fun i _ => hi _]
  have h2 : ∑ j ∈ Finset.range (N + 1), ∫ w, (ring1 z (k + j) w * ‖w - z‖) ^ 2 ≤
      ∑ _j ∈ Finset.range (N + 1), oneC :=
    Finset.sum_le_sum fun j _ => annulusBump_weighted_sq_le z _ (rad_pos _) _
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
  calc _ ≤ (((N : ℝ) + 1)⁻¹) ^ 2 * (((N + 1 : ℕ) : ℝ) * oneC) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by push_cast; field_simp

/-- The constant of the variance. -/
def avC : ℝ := (2 * Real.pi) ^ 3 * oneC
theorem avC_nonneg : 0 ≤ avC := mul_nonneg (by positivity) oneC_nonneg

/-- **Small variance through many annuli.** -/
theorem avg_cov {U A : Window} (hU : ZBAdmissible U) (hAU : A ≤ U) {z : ℂ} {k N : ℕ}
    (hs : tsupport (avg z k N : ℂ → ℝ) ⊆ points U) {K : Set ℂ} (hKA : K ⊆ (points A)ᶜ)
    (hK : IsPreconnected K) (h1 : ∃ w ∈ K, dist w z ≤ rad (k + N) / 2) (h2 : ∃ w ∈ K, 2 * rad k ≤ dist w z) :
    greenCov (points A) (avg z k N) (avg z k N) ≤ avC / ((N : ℝ) + 1) := by
  let φ : TestOn U := ⟨avg z k N, (avg z k N).contDiff, (avg z k N).hasCompactSupport, hs⟩
  refine (Lib.N30_2AnnulusPairing.ambient_cov_le_annulus hU hAU φ (half_pos (rad_pos (k + N)))
    (avg_supp z k N) fun s hs => ?_).trans ?_
  · obtain ⟨w, hw, hwK⟩ := P202.exists_sphere_mem hK h1 h2 hs
    exact ⟨w, hw, hKA hwK⟩
  · refine (mul_le_mul_of_nonneg_left (avg_weight z k N) (by positivity)).trans (le_of_eq ?_)
    unfold avC; ring

end CriticalFK.P227
#print axioms CriticalFK.P227.avg_cov
