import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Complex.Basic

/-! P209: the exhaustion principle. A unit character `Z` whose integral against every
observable `F` of the outside is at most `∫ e_n |F|`, with `e_n → |L|`, and whose
integral against `conj L` is `∫ |L|²`, has the same integral as `L` on every outside
event. No conditional expectation is used: the proof is one variational inequality. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace CriticalFK.P209

theorem mul_le_of_le_one_of_le' {a b : ℝ} (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb : b ≤ 1) :
    a * b ≤ 1 := (mul_le_of_le_one_left hb0 ha).trans hb

/-- Two complex numbers whose difference has quadratically small real pairings agree. -/
theorem eq_of_re_mul_le {d : ℂ} {C : ℝ} (h : ∀ z : ℂ, (z * d).re ≤ C * ‖z‖ ^ 2) : d = 0 := by
  by_contra hd
  have hn : 0 < ‖d‖ := norm_pos_iff.mpr hd
  have hC : 0 < |C| + 1 := by positivity
  let t : ℝ := 1 / (2 * (|C| + 1))
  have ht : 0 < t := by positivity
  have h1 := h ((t : ℂ) * conj d)
  have e1 : ((t : ℂ) * conj d * d).re = t * ‖d‖ ^ 2 := by
    rw [mul_assoc, mul_comm (conj d) d, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    norm_cast
  have e2 : ‖(t : ℂ) * conj d‖ ^ 2 = t ^ 2 * ‖d‖ ^ 2 := by
    rw [norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg ht.le]
    ring
  rw [e1, e2] at h1
  have h2 : t * ‖d‖ ^ 2 ≤ |C| * (t ^ 2 * ‖d‖ ^ 2) :=
    h1.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
  have h3 : |C| * t < 1 := by
    have : |C| * t = |C| / (2 * (|C| + 1)) := by simp only [t]; ring
    rw [this, div_lt_one (by positivity)]
    nlinarith [abs_nonneg C]
  have h4 : 0 < t * ‖d‖ ^ 2 := by positivity
  nlinarith

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

theorem exhaustion {Z L : Ω → ℂ} {A₀ A : Set Ω} {e : ℕ → Ω → ℝ}
    (hZ : AEStronglyMeasurable Z μ) (hL : AEStronglyMeasurable L μ)
    (hZ1 : ∀ᵐ ω ∂μ, ‖Z ω‖ ≤ 1) (hL1 : ∀ᵐ ω ∂μ, ‖L ω‖ ≤ 1)
    (hA₀ : NullMeasurableSet A₀ μ) (hA : NullMeasurableSet A μ) (hsub : A ⊆ A₀)
    (he : ∀ n, AEStronglyMeasurable (e n) μ)
    (he1 : ∀ n, ∀ᵐ ω ∂μ, |e n ω| ≤ 1)
    (hlim : ∀ᵐ ω ∂μ, ω ∈ A₀ → Tendsto (fun n => e n ω) atTop (𝓝 ‖L ω‖))
    (hself : ∫ ω in A₀, Z ω * conj (L ω) ∂μ = ((∫ ω in A₀, ‖L ω‖ ^ 2 ∂μ : ℝ) : ℂ))
    (hstar : ∀ n, ∀ z : ℂ,
      ‖∫ ω in A₀, Z ω * (conj (L ω) + z * A.indicator 1 ω) ∂μ‖ ≤
        ∫ ω in A₀, e n ω * ‖conj (L ω) + z * A.indicator 1 ω‖ ∂μ) :
    ∫ ω in A, Z ω ∂μ = ∫ ω in A, L ω ∂μ := by
  let ν := μ.restrict A₀
  have hAν : NullMeasurableSet A ν := hA.mono_ac Measure.restrict_le_self.absolutelyContinuous
  have hZν : AEStronglyMeasurable Z ν := hZ.restrict
  have hLν : AEStronglyMeasurable L ν := hL.restrict
  have hZ1ν : ∀ᵐ ω ∂ν, ‖Z ω‖ ≤ 1 := ae_restrict_of_ae hZ1
  have hL1ν : ∀ᵐ ω ∂ν, ‖L ω‖ ≤ 1 := ae_restrict_of_ae hL1
  have hcL : AEStronglyMeasurable (fun ω => conj (L ω)) ν :=
    Complex.continuous_conj.comp_aestronglyMeasurable hLν
  have hind : AEStronglyMeasurable (A.indicator (1 : Ω → ℂ)) ν :=
    (aestronglyMeasurable_const (b := (1 : ℂ))).indicator₀ hAν
  have hind1 : ∀ ω, ‖A.indicator (1 : Ω → ℂ) ω‖ ≤ 1 := fun ω => by
    by_cases h : ω ∈ A <;> simp [h]
  have hrest : ν.restrict A = μ.restrict A := by
    simp only [ν]
    rw [Measure.restrict_restrict₀ hAν, inter_eq_left.mpr hsub]
  have hintA : ∀ f : Ω → ℂ, ∫ ω, f ω * A.indicator 1 ω ∂ν = ∫ ω in A, f ω ∂μ := fun f => by
    have : (fun ω => f ω * A.indicator 1 ω) = A.indicator f := by
      funext ω; by_cases h : ω ∈ A <;> simp [h]
    rw [this, integral_indicator₀ hAν, hrest]
  have iZL : Integrable (fun ω => Z ω * conj (L ω)) ν :=
    Integrable.of_bound (hZν.mul hcL) 1 (by
      filter_upwards [hZ1ν, hL1ν] with ω h1 h2
      rw [norm_mul, RCLike.norm_conj]; exact mul_le_of_le_one_of_le' h1 (norm_nonneg _) h2)
  have iZA : Integrable (fun ω => Z ω * A.indicator 1 ω) ν :=
    Integrable.of_bound (hZν.mul hind) 1 (by
      filter_upwards [hZ1ν] with ω h1
      rw [norm_mul]; exact mul_le_of_le_one_of_le' h1 (norm_nonneg _) (hind1 ω))
  have iLA : Integrable (fun ω => L ω * A.indicator 1 ω) ν :=
    Integrable.of_bound (hLν.mul hind) 1 (by
      filter_upwards [hL1ν] with ω h1
      rw [norm_mul]; exact mul_le_of_le_one_of_le' h1 (norm_nonneg _) (hind1 ω))
  have iL2 : Integrable (fun ω => ‖L ω‖ ^ 2) ν :=
    Integrable.of_bound (hLν.norm.pow 2) 1 (by
      filter_upwards [hL1ν] with ω h1
      rw [Real.norm_of_nonneg (by positivity)]; exact pow_le_one₀ (norm_nonneg _) h1)
  rw [← sub_eq_zero]
  apply eq_of_re_mul_le (C := (ν.real univ) / 2)
  intro z
  let F : Ω → ℂ := fun ω => conj (L ω) + z * A.indicator 1 ω
  have hF : AEStronglyMeasurable F ν := hcL.add (hind.const_mul z)
  have hFb : ∀ᵐ ω ∂ν, ‖F ω‖ ≤ 1 + ‖z‖ := by
    filter_upwards [hL1ν] with ω h1
    refine (norm_add_le _ _).trans (add_le_add (by rwa [RCLike.norm_conj]) ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hind1 ω)
  have hconv : Tendsto (fun n => ∫ ω, e n ω * ‖F ω‖ ∂ν) atTop (𝓝 (∫ ω, ‖L ω‖ * ‖F ω‖ ∂ν)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => 1 + ‖z‖)
    · exact fun n => (he n).restrict.mul hF.norm
    · exact integrable_const _
    · intro n
      filter_upwards [ae_restrict_of_ae (he1 n), hFb] with ω h1 h2
      rw [Real.norm_eq_abs, abs_mul, abs_norm]
      exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans h2
    · filter_upwards [ae_restrict_of_ae hlim, ae_restrict_mem₀ hA₀] with ω h1 h2
      exact (h1 h2).mul_const _
  have hle : ‖∫ ω, Z ω * F ω ∂ν‖ ≤ ∫ ω, ‖L ω‖ * ‖F ω‖ ∂ν :=
    ge_of_tendsto' hconv (fun n => hstar n z)
  have hZF : ∫ ω, Z ω * F ω ∂ν =
      ((∫ ω, ‖L ω‖ ^ 2 ∂ν : ℝ) : ℂ) + z * ∫ ω in A, Z ω ∂μ := by
    have : (fun ω => Z ω * F ω) = fun ω => Z ω * conj (L ω) + z * (Z ω * A.indicator 1 ω) := by
      funext ω; simp only [F]; ring
    rw [this, integral_add iZL (iZA.const_mul z), integral_const_mul, hintA, hself]
  have hpt : ∀ ω, ‖L ω‖ * ‖F ω‖ ≤
      ‖L ω‖ ^ 2 + (z * (L ω * A.indicator 1 ω)).re + ‖z‖ ^ 2 / 2 := by
    intro ω
    have h1 : ‖F ω‖ ^ 2 ≤ ‖L ω‖ ^ 2 + 2 * (z * (L ω * A.indicator 1 ω)).re + ‖z‖ ^ 2 := by
      by_cases h : ω ∈ A
      · simp only [F, h, indicator_of_mem, Pi.one_apply, mul_one]
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
          Complex.normSq_add, Complex.normSq_conj]
        have : (conj (L ω) * conj z).re = (z * L ω).re := by
          rw [← map_mul, Complex.conj_re, mul_comm]
        rw [this]; linarith
      · simp only [F, h, not_false_eq_true, indicator_of_notMem, mul_zero, add_zero,
          Complex.zero_re, RCLike.norm_conj]
        nlinarith [sq_nonneg ‖z‖]
    nlinarith [sq_nonneg (‖L ω‖ - ‖F ω‖)]
  have hint : ∫ ω, ‖L ω‖ * ‖F ω‖ ∂ν ≤
      (∫ ω, ‖L ω‖ ^ 2 ∂ν) + (z * ∫ ω in A, L ω ∂μ).re + ν.real univ / 2 * ‖z‖ ^ 2 := by
    have iRe : Integrable (fun ω => (z * (L ω * A.indicator 1 ω)).re) ν := (iLA.const_mul z).re
    calc ∫ ω, ‖L ω‖ * ‖F ω‖ ∂ν
        ≤ ∫ ω, (‖L ω‖ ^ 2 + (z * (L ω * A.indicator 1 ω)).re + ‖z‖ ^ 2 / 2) ∂ν := by
          apply integral_mono_of_nonneg (Eventually.of_forall fun ω => by positivity)
            ((iL2.add iRe).add (integrable_const _)) (Eventually.of_forall hpt)
      _ = _ := by
          have e1 := integral_add (f := fun ω => ‖L ω‖ ^ 2 + (z * (L ω * A.indicator 1 ω)).re)
            (g := fun _ => ‖z‖ ^ 2 / 2) (iL2.add iRe) (integrable_const (μ := ν) _)
          have e2 := integral_add (f := fun ω => ‖L ω‖ ^ 2)
            (g := fun ω => (z * (L ω * A.indicator 1 ω)).re) iL2 iRe
          rw [e1, e2, integral_const, smul_eq_mul]
          have : ∫ ω, (z * (L ω * A.indicator 1 ω)).re ∂ν = (z * ∫ ω in A, L ω ∂μ).re := by
            rw [← hintA, ← integral_const_mul]
            exact integral_re (iLA.const_mul z)
          rw [this]; ring
  have hre : (∫ ω, ‖L ω‖ ^ 2 ∂ν) + (z * ∫ ω in A, Z ω ∂μ).re ≤ ‖∫ ω, Z ω * F ω ∂ν‖ := by
    rw [hZF]
    refine le_trans (le_of_eq ?_) (Complex.re_le_norm _)
    rw [Complex.add_re, Complex.ofReal_re]
  have := hre.trans (hle.trans hint)
  rw [mul_sub, Complex.sub_re]
  linarith

end CriticalFK.P209
