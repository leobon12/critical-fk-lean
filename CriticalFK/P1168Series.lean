import CriticalFK.P206SleeveVariance
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! P1168: series in the space of test functions, and polynomial growth of
the derivatives of powers. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Topology Metric IGBlueprint TopologicalSpace
open scoped ContDiff Distributions
namespace CriticalFK.P1168

/-- A distribution may be summed along a series of tests with a common compact
support whose derivatives have summable bounds. -/
theorem hasSum_field {U : Window} (T : Fld U) {ι : Type} (φ : ι → Test U) (Φ : Test U)
    {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ points U)
    (h0 : ∀ i, ∀ z ∉ K, φ i z = 0) (hs : ∀ z, Φ z = ∑' i, φ i z)
    (v : ℕ → ι → ℝ) (hv : ∀ k, Summable (v k))
    (hb : ∀ k i z, ‖iteratedFDeriv ℝ k (φ i) z‖ ≤ v k i) :
    HasSum (fun i => T (φ i)) (T Φ) := by
  let C : Compacts ℂ := ⟨K, hK⟩
  let g : ι → 𝓓_{C}(ℂ, ℝ) := fun i => ⟨φ i, (φ i).contDiff, fun z hz => h0 i z hz⟩
  have hΦ0 : ∀ z ∉ K, Φ z = 0 := fun z hz => by
    rw [hs, tsum_congr (fun i => h0 i z hz), tsum_zero]
  let G : 𝓓_{C}(ℂ, ℝ) := ⟨Φ, Φ.contDiff, fun z hz => hΦ0 z hz⟩
  have hd (k : ℕ) (z : ℂ) : HasSum (fun i => iteratedFDeriv ℝ k (φ i) z)
      (iteratedFDeriv ℝ k Φ z) := by
    have h1 : (Φ : ℂ → ℝ) = fun z => ∑' i, φ i z := funext hs
    rw [h1, iteratedFDeriv_tsum_apply (N := ⊤) (fun i => (φ i).contDiff) (fun k _ => hv k)
      (fun k i z _ => hb k i z) le_top]
    exact (Summable.of_norm_bounded (hv k) fun i => hb k i z).hasSum
  have hG : HasSum g G := by
    refine ((ContDiffMapSupportedIn.withSeminorms ℝ ℂ ℝ ⊤ C).tendsto_nhds _ _).2 ?_
    intro k ε hε
    have ht := (tendsto_order.1 (tendsto_tsum_compl_atTop_zero (v k))).2 (ε / 2) (half_pos hε)
    filter_upwards [ht] with s hsm
    refine lt_of_le_of_lt ?_ (half_lt_self hε)
    refine (ContDiffMapSupportedIn.seminorm_top_le_iff ℝ (half_pos hε).le k _).2 fun z _ => ?_
    have he : (⇑(∑ i ∈ s, g i - G) : ℂ → ℝ) = fun z => ∑ i ∈ s, φ i z - Φ z := by
      funext z
      have : ∀ s : Finset ι, (∑ i ∈ s, g i) z = ∑ i ∈ s, φ i z := by
        intro s
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih =>
          rw [Finset.sum_cons, Finset.sum_cons, ← ih]; rfl
      rw [← this s]; rfl
    have hder : iteratedFDeriv ℝ k (⇑(∑ i ∈ s, g i - G)) z =
        ∑ i ∈ s, iteratedFDeriv ℝ k (φ i) z - iteratedFDeriv ℝ k Φ z := by
      have hc (i : ι) : ContDiffAt ℝ k (φ i) z :=
        ((φ i).contDiff.contDiffAt).of_le (by exact_mod_cast le_top)
      rw [he, fun_iteratedFDeriv_sub_apply (ContDiffAt.sum fun i _ => hc i)
        (Φ.contDiff.contDiffAt.of_le (by exact_mod_cast le_top)),
        iteratedFDeriv_fun_sum_apply fun i _ => hc i]
    rw [hder, ← (hd k z).tsum_eq, ← (hd k z).summable.sum_add_tsum_compl (s := s),
      sub_add_cancel_left, norm_neg]
    refine (tsum_of_norm_bounded ((hv k).subtype _).hasSum fun i => hb k i z).trans hsm.le
  have hT := hG.mapL (T.comp (TestFunction.ofSupportedInCLM ℝ (n := ⊤) (Ω := U) (K := C) hKU))
  exact hT

/-- Powers of a function bounded by one: the derivatives grow polynomially. -/
theorem pow_growth {V : ℂ → ℂ} (hV : ContDiff ℝ ∞ V) (h1 : ∀ z, ‖V z‖ ≤ 1) (k : ℕ) :
    ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
      [IsScalarTower ℝ ℂ F] (B : ℂ → F), ContDiff ℝ ∞ B → HasCompactSupport B →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (z : ℂ),
        ‖iteratedFDeriv ℝ k (fun z => V z ^ n • B z) z‖ ≤ C * ((n : ℝ) + 1) ^ k := by
  induction k with
  | zero =>
    intro F _ _ _ _ B hB hs
    obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous hB.continuous
    refine ⟨C, (norm_nonneg _).trans (hC 0), fun n z => ?_⟩
    rw [norm_iteratedFDeriv_zero, pow_zero, mul_one, norm_smul, norm_pow]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (h1 z))).trans (hC z)
  | succ k ih =>
    intro F _ _ _ _ B hB hs
    let D : ℂ → ℂ →L[ℝ] F := fun z =>
      ((ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] F →L[ℝ] F).flip (B z)).comp (fderiv ℝ V z)
    have hD : ContDiff ℝ ∞ D := by
      exact ((ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] F →L[ℝ] F).flip.contDiff.comp hB).clm_comp
        (hV.fderiv_right (m := ∞) (by simp))
    have hDs : HasCompactSupport D := hs.mono fun z hz h => hz (by simp [D, h])
    obtain ⟨C1, hC1, h2⟩ := ih (fderiv ℝ B) (hB.fderiv_right (m := ∞) (by simp)) (hs.fderiv ℝ)
    obtain ⟨C2, hC2, h3⟩ := ih D hD hDs
    refine ⟨C1 + C2, by positivity, fun n z => ?_⟩
    have he : fderiv ℝ (fun z => V z ^ n • B z) =
        fun z => V z ^ n • fderiv ℝ B z + (n : ℝ) • (V z ^ (n - 1) • D z) := by
      funext z
      have hv := (hV.differentiable (by simp) z).hasFDerivAt
      have hb := (hB.differentiable (by simp) z).hasFDerivAt
      refine ((hv.pow n).smul hb).fderiv.trans ?_
      ext w
      simp [D, smul_smul]
      rw [mul_assoc, mul_smul, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
    rw [← norm_iteratedFDeriv_fderiv, he]
    have hP (m : ℕ) : ContDiff ℝ ∞ fun z => V z ^ m := hV.pow m
    have hk : (k : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
    have hA : ContDiff ℝ k fun z => V z ^ n • fderiv ℝ B z :=
      ((hP n).smul (hB.fderiv_right (m := ∞) (by simp))).of_le hk
    have hE : ContDiff ℝ k fun z => V z ^ (n - 1) • D z := ((hP (n - 1)).smul hD).of_le hk
    have e1 : iteratedFDeriv ℝ k
        (fun z => V z ^ n • fderiv ℝ B z + (n : ℝ) • (V z ^ (n - 1) • D z)) z =
        iteratedFDeriv ℝ k (fun z => V z ^ n • fderiv ℝ B z) z +
          (n : ℝ) • iteratedFDeriv ℝ k (fun z => V z ^ (n - 1) • D z) z :=
      (iteratedFDeriv_add_apply hA.contDiffAt (hE.const_smul (n : ℝ)).contDiffAt).trans
        (congrArg _ (iteratedFDeriv_const_smul_apply' hE.contDiffAt))
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_natCast]
    have hn : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
    calc _ ≤ C1 * ((n : ℝ) + 1) ^ k + ((n : ℝ) + 1) * (C2 * ((n : ℝ) + 1) ^ k) := by
          refine add_le_add (h2 n z) (mul_le_mul (by linarith)
            ((h3 (n - 1) z).trans (by gcongr)) (norm_nonneg _) (by positivity))
      _ ≤ C1 * ((n : ℝ) + 1) ^ (k + 1) + C2 * ((n : ℝ) + 1) ^ (k + 1) := by
          have : ((n : ℝ) + 1) ^ k ≤ ((n : ℝ) + 1) ^ (k + 1) :=
            pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) (Nat.le_succ k)
          refine add_le_add (mul_le_mul_of_nonneg_left this hC1) (le_of_eq (by ring))
      _ = _ := by ring

/-- A smooth function on a neighbourhood of a compact set, bounded by one, has a
global smooth replacement with the same bound. -/
theorem exists_global {v : ℂ → ℂ} {O K : Set ℂ} (hO : IsOpen O) (hK : IsCompact K)
    (hKO : K ⊆ O) (hv : ContDiffOn ℝ ∞ v O) (h1 : ∀ z ∈ O, ‖v z‖ ≤ 1) :
    ∃ V : ℂ → ℂ, ContDiff ℝ ∞ V ∧ (∀ z, ‖V z‖ ≤ 1) ∧ ∀ z ∈ K, V z = v z := by
  obtain ⟨χ, h2, h3, h4⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := ⊤)
    (modelWithCornersSelf ℝ ℂ) hO.isClosed_compl hK.isClosed
    (disjoint_left.2 fun z hz hz' => hz (hKO hz'))
  have hχ : ContDiff ℝ ∞ χ := χ.contMDiff.contDiff
  refine ⟨fun z => (χ z : ℂ) * v z, contDiff_iff_contDiffAt.2 fun z => ?_, fun z => ?_,
    fun z hz => ?_⟩
  · by_cases hz : z ∈ O
    · exact (Complex.ofRealCLM.contDiff.comp hχ).contDiffAt.mul
        (hv.contDiffAt (hO.mem_nhds hz))
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [h2.filter_mono (nhds_le_nhdsSet hz)] with w hw
      rw [hw, Complex.ofReal_zero, zero_mul]
  · by_cases hz : z ∈ O
    · change ‖(χ z : ℂ) * v z‖ ≤ 1
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (h4 z).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (h4 z).2).trans (h1 z hz)
    · change ‖(χ z : ℂ) * v z‖ ≤ 1
      rw [h2.self_of_nhdsSet z hz, Complex.ofReal_zero, zero_mul, norm_zero]
      exact zero_le_one
  · change (χ z : ℂ) * v z = v z
    rw [h3.self_of_nhdsSet z hz, Complex.ofReal_one, one_mul]

end CriticalFK.P1168
