import CriticalFK.P61BoundaryDensity
import Mathlib.MeasureTheory.Integral.Bochner.Set

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P61.Boundary
open S32

lemma test_zero_off {K : Set ℝ} {f : C(ℝ, ℝ)} (hf : NonnegTest K f)
    {x : ℝ} (hx : x ∉ K) : f x = 0 :=
  image_eq_zero_of_notMem_tsupport (fun hs => hx (hf.1 hs))

lemma sum_nonnegTest {J : Type*} [Fintype J] {K : Set ℝ} (hK : IsClosed K)
    {f : J → C(ℝ, ℝ)} (hf : ∀ j, NonnegTest K (f j)) :
    NonnegTest K (∑ j, f j) := by
  refine ⟨closure_minimal ?_ hK, fun x => ?_⟩
  · intro x hx
    by_contra hn
    apply hx
    simp only [ContinuousMap.coe_sum, Finset.sum_apply]
    exact Finset.sum_eq_zero fun j _ => test_zero_off (hf j) hn
  · simp only [ContinuousMap.coe_sum, Finset.sum_apply]
    exact Finset.sum_nonneg fun j _ => (hf j).2 x

lemma mass_eq_restrict {U : Window} {K : Set ℝ} {f : C(ℝ, ℝ)}
    (hf : NonnegTest K f) (N : Fld U → ℝ → ℝ) (h : Fld U) :
    mass f N h = ∫ x in K, f x * N h x := by
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
    by rw [test_zero_off hf hx, zero_mul]).symm

lemma mass_eq_of_version {U : Window} {K : Set ℝ} (hK : MeasurableSet K)
    {f : C(ℝ, ℝ)} (hf : NonnegTest K f) {N N' : Fld U → ℝ → ℝ} {h : Fld U}
    (he : ∀ x ∈ K, N h x = N' h x) :
    (∫ x in K, f x * N h x) = mass f N' h := by
  rw [mass_eq_restrict hf]
  apply setIntegral_congr_fun hK
  intro x hx
  exact congrArg (f x * ·) (he x hx)

lemma badDensity_zero_nonneg {U : Window} {b t₀ n T : ℝ} (hT : t₀ ≤ T)
    (h : Fld U) (x : ℝ) : 0 ≤ badDensity b t₀ n 0 T h x := by
  unfold badDensity Kernel.badDensity
  split_ifs with ha
  · simp only [sub_zero, S31.weight, ite_true]
    exact mul_nonneg (Real.exp_nonneg _) (mul_nonneg (by norm_num) (ha.1 T ⟨hT, le_rfl⟩).le)
  · exact le_rfl

lemma deriv_le_yMass {U : Window} {K : Set ℝ} {f : C(ℝ, ℝ)}
    (hf : NonnegTest K f) {b : ℝ} (hb : 0 ≤ b) (T : ℝ) (h : Fld U)
    (hD : Integrable (fun x => f x * ((criticalExponent * T - circle h x T) * exponential criticalExponent T h x)) volume)
    (hY : Integrable (fun x => f x *
      (exponential criticalExponent T h x * S31.weight 0 (max 0 (deficit b h x T)))) volume) :
    2 * derivMass T f h ≤ yMass b 0 T f h := by
  unfold derivMass Kernel.derivMass yMass Kernel.yMass Kernel.mass
  simp only [sub_zero]
  rw [← integral_const_mul]
  apply integral_mono (hD.const_mul 2) hY
  intro x
  have hR : criticalExponent * T - circle h x T ≤ max 0 (deficit b h x T) :=
    (by dsimp [deficit, Kernel.deficit]; linarith : criticalExponent * T - circle h x T ≤ deficit b h x T).trans (le_max_right _ _)
  have hm := mul_le_mul_of_nonneg_left hR
    (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hf.2 x))
      (Real.exp_nonneg (criticalExponent * circle h x T - criticalExponent ^ 2 * T / 2)))
  simp only [S31.weight, ite_true]
  dsimp [exponential, Kernel.exponential] at hm ⊢
  nlinarith

lemma mass_sum {U : Window} {J : Type*} [Fintype J]
    (f : J → C(ℝ, ℝ)) (N : Fld U → ℝ → ℝ) (h : Fld U)
    (hi : ∀ j, Integrable (fun x => f j x * N h x) volume) :
    mass (∑ j, f j) N h = ∑ j, mass (f j) N h := by
  simp only [S32.mass, Kernel.mass, ContinuousMap.coe_sum, Finset.sum_apply, Finset.sum_mul]
  exact integral_finsetSum _ fun j _ => hi j

end CriticalFK.P61.Boundary
