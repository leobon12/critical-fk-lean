import CriticalFK.P58KilledKernel
import CriticalFK.P58Ceilings
import CriticalFK.P57BrownianBounds
import CriticalFK.P41Continuity
import CriticalFK.P45Survival

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P58
open S31

lemma phi_uniform_bound {b n T δ : ℝ} (hb : 0 ≤ b) (hn : 1 ≤ n)
    (hT : n ≤ T) (hδ : δ ∈ Icc (0 : ℝ) 1) (β : ℝ) :
    0 ≤ phi b n δ T β ∧ phi b n δ T β ≤ 2 * Real.exp (2 * b + 2 * n) := by
  let R := b + 2 * n - β
  by_cases hR : 0 ≤ R
  · have hq0 := P41.brownQ_nonneg hδ.1 (show 0 ≤ n by linarith) hT (R := R)
    have hq := P41.brownQ_le hδ (show 0 < n by linarith) hT hR
    have he := initial_factor_bound hb (show 0 ≤ n by linarith) hδ hR
    change 0 ≤ Real.exp _ * brownQ δ n T R ∧ _
    refine ⟨mul_nonneg (Real.exp_pos _).le hq0, ?_⟩
    change Real.exp _ * brownQ δ n T R ≤ _
    calc
      _ ≤ Real.exp ((2 - δ) * β - (2 - δ) ^ 2 * n / 2) * (2 * (1 + R)) :=
        mul_le_mul_of_nonneg_left (hq.trans (by linarith)) (Real.exp_pos _).le
      _ ≤ _ := by nlinarith
  · have hr : R < barrier n := (lt_of_not_ge hR).trans_le (Real.rpow_nonneg (by linarith) _)
    dsimp [R] at hr
    simp only [phi, P57.brownQ_zero hT hr, mul_zero]
    exact ⟨le_rfl, by positivity⟩

def farBound (b n : ℝ) : ℝ :=
  (4 + 4 * Real.sqrt (2 / Real.pi)) * Real.exp (2 * b) * Real.exp (2 * n)

lemma cond_uniform_bound {b n T : ℝ} (hb : 0 ≤ b) (hn : 1 ≤ n)
    (hT : 2 * n ≤ T) {k : Option ℝ} (hk : KindOK k) (β : ℝ) :
    0 ≤ P57.cond b n k T β ∧ P57.cond b n k T β ≤ farBound b n := by
  cases k with
  | none =>
    have hh := P57.phiSH_bounds (P45.survival_of_killedDensity P41.B2_KilledDensity_of) hb hn hT β
    refine ⟨hh.1, hh.2.trans ?_⟩
    unfold farBound
    gcongr
    linarith
  | some δ =>
    have hh := phi_uniform_bound hb hn (show n ≤ T by linarith) (hk δ rfl) β
    refine ⟨hh.1, hh.2.trans ?_⟩
    rw [Real.exp_add]
    unfold farBound
    have hp : 0 ≤ Real.sqrt (2 / Real.pi) := Real.sqrt_nonneg _
    nlinarith [mul_nonneg (Real.exp_pos (2 * b)).le (Real.exp_pos (2 * n)).le,
      mul_nonneg hp (mul_pos (Real.exp_pos (2 * b)) (Real.exp_pos (2 * n))).le]

lemma far_pair_bound (hF : S31.C1_Factorization)
    {z : ℂ} {r : ℝ} {K : Set ℂ} {a : ℝ} (ha : Admissible z r K a)
    {b n T T' : ℝ} (hb : 0 < b) (hn : a ≤ n) (hn1 : 1 ≤ n)
    {x y : ℂ} (hx : x ∈ K) (hy : y ∈ K) (hxy : Real.exp (1 - n) ≤ ‖x - y‖)
    {k k' : Option ℝ} (hk : KindOK k) (hk' : KindOK k')
    (hT : 2 * n ≤ T) (hT' : 2 * n ≤ T') :
    (∫ h, density b n k T h x * density b n k' T' h y ∂S01.diskLaw z r) ≤
      (farBound b n) ^ 2 := by
  letI := diskLaw_probability z r
  have hnT : n ≤ T := by linarith
  have hnT' : n ≤ T' := by linarith
  have hfac : (∫ h, density b n k T h x * density b n k' T' h y ∂S01.diskLaw z r) =
      ∫ h, P57.cond b n k T (circle h x n) * P57.cond b n k' T' (circle h y n) ∂S01.diskLaw z r := by
    cases k with
    | none =>
      cases k' with
      | none => exact (hF z r K a ha b hb n hn x hx y hy hxy 0 (by norm_num) 0 (by norm_num) T hnT T' hnT').2.2
      | some δ' => exact (hF z r K a ha b hb n hn x hx y hy hxy 0 (by norm_num) δ' (hk' _ rfl) T hnT T' hnT').2.1
    | some δ =>
      cases k' with
      | some δ' => exact (hF z r K a ha b hb n hn x hx y hy hxy δ (hk _ rfl) δ' (hk' _ rfl) T hnT T' hnT').1
      | none =>
        have hh := (hF z r K a ha b hb n hn y hy x hx (by simpa only [norm_sub_rev] using hxy)
          0 (by norm_num) δ (hk _ rfl) T' hnT' T hnT).2.1
        simpa only [density, P57.cond, mul_comm] using hh
  rw [hfac]
  calc
    _ ≤ ∫ _ : Fld (S01.diskWindow z r), (farBound b n) ^ 2 ∂S01.diskLaw z r := by
      apply integral_mono_of_nonneg
        (ae_of_all _ (fun h => mul_nonneg (cond_uniform_bound hb.le hn1 hT hk _).1
          (cond_uniform_bound hb.le hn1 hT' hk' _).1)) (integrable_const _)
      exact ae_of_all _ fun h => by
        rw [pow_two]
        exact mul_le_mul (cond_uniform_bound hb.le hn1 hT hk _).2
          (cond_uniform_bound hb.le hn1 hT' hk' _).2
          (cond_uniform_bound hb.le hn1 hT' hk' _).1 (by unfold farBound; positivity)
    _ = _ := by simp

end CriticalFK.P58
