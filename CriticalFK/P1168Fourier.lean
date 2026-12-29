import CriticalFK.P205Bump
import Mathlib.Analysis.Fourier.PoissonSummation

/-! P1168: the Fourier series of an angular test, with rapidly decaying
coefficients (Poisson summation). -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ContDiff SchwartzMap FourierTransform Real
namespace CriticalFK.P1168
open S10

theorem schwartz_int_summable (g : 𝓢(ℝ, ℂ)) (m : ℕ) :
    Summable fun n : ℤ => ((n.natAbs : ℝ) + 1) ^ m * ‖g (n : ℝ)‖ := by
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (m + 2, 0)) (k := m + 2)
    (n := 0) le_rfl le_rfl g
  set C := 2 ^ (m + 2) * ((Finset.Iic (m + 2, 0)).sup fun p => SchwartzMap.seminorm ℝ p.1 p.2) g
  have hS : Summable fun n : ℤ => C * (1 / |(n : ℝ) + 0| ^ 2) :=
    (Real.summable_one_div_int_add_rpow 0 2 |>.2 (by norm_num)).mul_left C |>.congr
      fun n => by norm_num
  refine Summable.of_norm_bounded_eventually hS ?_
  have h0 : ∀ᶠ n : ℤ in cofinite, n ≠ 0 := by
    simpa using (Set.finite_singleton (0 : ℤ)).compl_mem_cofinite
  filter_upwards [h0] with n hn
  have hn' : 0 < |(n : ℝ)| := abs_pos.2 (by exact_mod_cast hn)
  have h1 := h n
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h1
  have e : (n.natAbs : ℝ) = |(n : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  rw [Real.norm_of_nonneg (by positivity), e, add_zero, mul_one_div, le_div_iff₀ (by positivity)]
  refine le_trans ?_ h1
  calc (|(n : ℝ)| + 1) ^ m * ‖g n‖ * |(n : ℝ)| ^ 2
      ≤ (|(n : ℝ)| + 1) ^ m * ‖g n‖ * (|(n : ℝ)| + 1) ^ 2 := by gcongr; linarith
    _ = _ := by ring

/-- An angular test in turns, with complex values. -/
def turn (ψ : ℝ → ℝ) (t : ℝ) : ℂ := (ψ (2 * π * t) : ℂ)

theorem turn_smooth {ψ : ℝ → ℝ} (hψ : AngularTest ψ) : ContDiff ℝ ∞ (turn ψ) :=
  Complex.ofRealCLM.contDiff.comp (hψ.1.comp (contDiff_const.mul contDiff_id))

theorem turn_zero {ψ : ℝ → ℝ} (hψ : AngularTest ψ) {t : ℝ}
    (ht : t ∉ Ioo (-(1 / 2) : ℝ) (1 / 2)) : turn ψ t = 0 := by
  have hπ := Real.pi_pos
  have : 2 * π * t ∉ tsupport ψ := fun h => ht (by
    have := hψ.2.2 h
    constructor <;> nlinarith [this.1, this.2])
  rw [turn, image_eq_zero_of_notMem_tsupport this, Complex.ofReal_zero]

theorem turn_compact {ψ : ℝ → ℝ} (hψ : AngularTest ψ) : HasCompactSupport (turn ψ) :=
  HasCompactSupport.intro (isCompact_Icc (a := (-(1 / 2) : ℝ)) (b := 1 / 2))
    fun _ ht => turn_zero hψ fun h => ht (Ioo_subset_Icc_self h)

theorem turn_period {ψ : ℝ → ℝ} (hψ : AngularTest ψ) (ζ : ℂ) :
    ∑' n : ℤ, turn ψ (ζ.arg / (2 * π) + n) = (ψ ζ.arg : ℂ) := by
  have hπ := Real.pi_pos
  rw [tsum_eq_single (0 : ℤ)]
  · unfold turn
    congr 2
    push_cast
    field_simp
    ring
  · intro n hn
    apply turn_zero hψ
    rintro ⟨h1, h2⟩
    have h3 : -(1 / 2) < ζ.arg / (2 * π) := by
      rw [lt_div_iff₀ (by positivity)]; linarith [Complex.neg_pi_lt_arg ζ]
    have h4 : ζ.arg / (2 * π) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]; linarith [Complex.arg_le_pi ζ]
    have h6 : (n : ℝ) < 1 := by linarith
    have h7 : (-1 : ℝ) < n := by linarith
    have h8 : n < 1 := by exact_mod_cast h6
    have h9 : -1 < n := by exact_mod_cast h7
    omega

theorem fourier_turn {ζ : ℂ} (hζ : ‖ζ‖ = 1) (n : ℤ) :
    (fourier n ((ζ.arg / (2 * π) : ℝ) : UnitAddCircle) : ℂ) = ζ ^ n := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h := Complex.norm_mul_exp_arg_mul_I ζ
  rw [hζ, Complex.ofReal_one, one_mul] at h
  conv_rhs => rw [← h]
  rw [fourier_coe_apply, ← Complex.exp_int_mul]
  congr 1
  push_cast
  field_simp

/-- The Fourier series of an angular test on the unit circle. -/
theorem angular_series {ψ : ℝ → ℝ} (hψ : AngularTest ψ) :
    ∃ c : ℤ → ℂ, (∀ m : ℕ, Summable fun n : ℤ => ((n.natAbs : ℝ) + 1) ^ m * ‖c n‖) ∧
      ∀ ζ : ℂ, ‖ζ‖ = 1 → HasSum (fun n : ℤ => c n * ζ ^ n) (ψ ζ.arg : ℂ) := by
  obtain ⟨g, hg⟩ : ∃ g : 𝓢(ℝ, ℂ), ∀ t, g t = turn ψ t :=
    ⟨(turn_compact hψ).toSchwartzMap (turn_smooth hψ), fun _ => rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : 𝓢(ℝ, ℂ), ∀ t, G t = 𝓕 (g : ℝ → ℂ) t :=
    ⟨𝓕 g, fun _ => rfl⟩
  refine ⟨fun n => G (n : ℝ), fun m => schwartz_int_summable _ m, fun ζ hζ => ?_⟩
  have hP := SchwartzMap.tsum_eq_tsum_fourier g (ζ.arg / (2 * π))
  have hP' : (ψ ζ.arg : ℂ) = ∑' n : ℤ, G (n : ℝ) * ζ ^ n := by
    rw [← turn_period hψ ζ, ← tsum_congr fun n : ℤ => hg _, hP]
    refine tsum_congr fun n => ?_
    rw [fourier_turn hζ, hG]
    rfl
  rw [hP']
  refine Summable.hasSum (Summable.of_norm_bounded (schwartz_int_summable G 0) fun n => ?_)
  rw [norm_mul, norm_zpow, hζ, one_zpow, mul_one, pow_zero, one_mul]

end CriticalFK.P1168
