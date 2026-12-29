import CriticalFK.P58BoundaryKernels
import CriticalFK.P58Ceilings
import CriticalFK.P57BrownianBounds
import CriticalFK.P41Continuity
import CriticalFK.P45Survival

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P58.Boundary
open S31 (brownLaw brownQ brownGood)
open S32

lemma phi_uniform_bound {b n T δ : ℝ} (hb : 0 ≤ b) (hn : 1 ≤ n)
    (hT : n ≤ T) (hδ : δ ∈ Icc (0 : ℝ) gapMax) (β : ℝ) :
    0 ≤ phi b n δ T β ∧ phi b n δ T β ≤ 2 * startBound b n := by
  let R := b + criticalExponent * n - β
  by_cases hR : 0 ≤ R
  · have hq0 := P41.brownQ_nonneg hδ.1 (show 0 ≤ n by linarith) hT (R := R)
    have hq := P41.brownQ_le (gapRange_subset hδ) (show 0 < n by linarith) hT hR
    have he := initial_factor_bound hb (show 0 ≤ n by linarith) hδ hR
    change 0 ≤ Real.exp _ * brownQ δ n T R ∧ _
    refine ⟨mul_nonneg (Real.exp_pos _).le hq0, ?_⟩
    change Real.exp _ * brownQ δ n T R ≤ _
    calc
      _ ≤ Real.exp ((criticalExponent - δ) * β - (criticalExponent - δ) ^ 2 * n / 2) * (2 * (1 + R)) :=
        mul_le_mul_of_nonneg_left (hq.trans (by linarith)) (Real.exp_pos _).le
      _ ≤ _ := by nlinarith
  · have hr : R < barrier n := (lt_of_not_ge hR).trans_le (Real.rpow_nonneg (by linarith) _)
    dsimp [R] at hr
    simp only [S32.Kernel.phi, P57.brownQ_zero hT hr, mul_zero]
    exact ⟨le_rfl, by have := startBound_pos b n; positivity⟩

lemma phiSH_uniform_bound {b n T : ℝ} (hb : 0 ≤ b) (hn : 1 ≤ n)
    (hT : 2 * n ≤ T) (β : ℝ) :
    0 ≤ phiSH b n T β ∧ phiSH b n T β ≤
      (2 * Real.sqrt (2 / Real.pi)) * startBound b n := by
  let R := b + criticalExponent * n - β
  have hnT : n ≤ T := by linarith
  refine ⟨by dsimp [S32.phiSH, S32.Kernel.phiSH]; positivity, ?_⟩
  by_cases hR : 0 < R
  · have hs := P57.sh_survival_bound (P45.survival_of_killedDensity P41.B2_KilledDensity_of)
      (by linarith : 0 < n) hT hR
    have he := initial_factor_bound hb (show 0 ≤ n by linarith)
      (show (0 : ℝ) ∈ Icc 0 gapMax from ⟨le_rfl, gapMax_mem.1.le⟩) hR.le
    simp only [sub_zero] at he
    have he' : Real.exp (criticalExponent * β - criticalExponent ^ 2 * n / 2) * R ≤ startBound b n := by
      nlinarith [Real.exp_pos (criticalExponent * β - criticalExponent ^ 2 * n / 2)]
    change Real.exp _ * Real.sqrt T * (brownLaw (brownGood 0 n T R)).toReal ≤ _
    calc
      _ ≤ Real.exp _ * (2 * Real.sqrt (2 / Real.pi) * R) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le
      _ = (2 * Real.sqrt (2 / Real.pi)) * (Real.exp _ * R) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left he' (by positivity)
  · have hr : R < barrier n := (le_of_not_gt hR).trans_lt (Real.rpow_pos_of_pos (by linarith) _)
    dsimp [R] at hr
    simp only [S32.Kernel.phiSH, P57.brownGood_null hnT hr, ENNReal.toReal_zero, mul_zero]
    exact mul_nonneg (by positivity) (startBound_pos _ _).le

def farBound (b n : ℝ) : ℝ := (2 + 2 * Real.sqrt (2 / Real.pi)) * startBound b n

lemma cond_uniform_bound {b n T : ℝ} (hb : 0 ≤ b) (hn : 1 ≤ n)
    (hT : 2 * n ≤ T) {k : Option ℝ} (hk : KindOK k) (β : ℝ) :
    0 ≤ cond b n k T β ∧ cond b n k T β ≤ farBound b n := by
  cases k with
  | none =>
    have hh := phiSH_uniform_bound hb hn hT β
    refine ⟨hh.1, hh.2.trans ?_⟩
    unfold farBound
    nlinarith [startBound_pos b n]
  | some δ =>
    have hh := phi_uniform_bound hb hn (show n ≤ T by linarith) (hk δ rfl) β
    refine ⟨hh.1, hh.2.trans ?_⟩
    unfold farBound
    nlinarith [mul_nonneg (Real.sqrt_nonneg (2 / Real.pi)) (startBound_pos b n).le]

lemma far_pair_bound (hF : S32.C1_Factorization)
    {z : ℝ} {r : ℝ} {K : Set ℝ} {a : ℝ} (ha : Admissible z r K a)
    {b n T T' : ℝ} (hb : 0 < b) (hn : a ≤ n) (hn1 : 1 ≤ n)
    {x y : ℝ} (hx : x ∈ K) (hy : y ∈ K) (hxy : Real.exp (1 - n) ≤ ‖x - y‖)
    {k k' : Option ℝ} (hk : KindOK k) (hk' : KindOK k')
    (hT : 2 * n ≤ T) (hT' : 2 * n ≤ T') :
    (∫ h, density b n k T h x * density b n k' T' h y ∂S01.diskLaw z r) ≤
      (farBound b n) ^ 2 := by
  letI := diskLaw_probability z r
  have hnT : n ≤ T := by linarith
  have hnT' : n ≤ T' := by linarith
  have hfac : (∫ h, density b n k T h x * density b n k' T' h y ∂S01.diskLaw z r) =
      ∫ h, cond b n k T (circle h x n) * cond b n k' T' (circle h y n) ∂S01.diskLaw z r := by
    cases k with
    | none =>
      cases k' with
      | none => exact (hF z r K a ha b hb n hn x hx y hy hxy 0 (⟨le_rfl, gapMax_mem.1.le⟩) 0 (⟨le_rfl, gapMax_mem.1.le⟩) T hnT T' hnT').2.2
      | some δ' => exact (hF z r K a ha b hb n hn x hx y hy hxy 0 (⟨le_rfl, gapMax_mem.1.le⟩) δ' (hk' _ rfl) T hnT T' hnT').2.1
    | some δ =>
      cases k' with
      | some δ' => exact (hF z r K a ha b hb n hn x hx y hy hxy δ (hk _ rfl) δ' (hk' _ rfl) T hnT T' hnT').1
      | none =>
        have hh := (hF z r K a ha b hb n hn y hy x hx (by simpa only [norm_sub_rev] using hxy)
          0 (⟨le_rfl, gapMax_mem.1.le⟩) δ (hk _ rfl) T' hnT' T hnT).2.1
        simpa only [S32.Kernel.density, cond, mul_comm] using hh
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
          (cond_uniform_bound hb.le hn1 hT' hk' _).1 (by unfold farBound; exact mul_nonneg (by positivity) (startBound_pos _ _).le)
    _ = _ := by simp

end CriticalFK.P58.Boundary
