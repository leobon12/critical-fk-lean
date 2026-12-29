import CriticalFK.P58BoundaryBasic

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.P58.Boundary
open S31 (brownLaw brownRho brownAlive brownBad brownGood)
open S32

def rate : Option ℝ → ℝ
  | none => criticalExponent
  | some δ => criticalExponent - δ

def payoff (k : Option ℝ) (T R : ℝ) : ℝ :=
  match k with
  | none => Real.sqrt T
  | some δ => S31.weight δ R

def raw (b n : ℝ) (k : Option ℝ) (T : ℝ) (p : ℝ × MoT.HalfPath) : ℝ :=
  if p.2 ∈ brownGood criticalExponent n T (b + criticalExponent * n - p.1) then
    Real.exp (rate k * (p.1 + p.2 (T - n).toNNReal) - (rate k) ^ 2 * T / 2) *
      payoff k T (brownRho criticalExponent n (b + criticalExponent * n - p.1) p.2 T)
  else 0

def cond (b n : ℝ) (k : Option ℝ) (T β : ℝ) : ℝ :=
  match k with
  | none => phiSH b n T β
  | some δ => phi b n δ T β

lemma measurable_payoff (k : Option ℝ) (T : ℝ) : Measurable (payoff k T) := by
  cases k with
  | none => exact measurable_const
  | some δ => exact (P57.continuous_weight δ).measurable

lemma measurable_raw (b n : ℝ) (k : Option ℝ) (T : ℝ) : Measurable (raw b n k T) := by
  have hm : Measurable (fun p : ℝ × MoT.HalfPath => (b + criticalExponent * n - p.1, p.2)) :=
    (measurable_const.sub measurable_fst).prodMk measurable_snd
  refine Measurable.ite ((P57.measurableSet_brownGood_joint criticalExponent n T).preimage hm) ?_ measurable_const
  have hr : Measurable (fun p : ℝ × MoT.HalfPath =>
      brownRho criticalExponent n (b + criticalExponent * n - p.1) p.2 T) :=
    ((measurable_const.sub measurable_fst).add_const _).sub
      ((MoT.S04L1.measurable_eval _).comp measurable_snd)
  exact (((measurable_fst.add ((MoT.S04L1.measurable_eval _).comp measurable_snd)).const_mul _).sub_const _).exp.mul
    ((measurable_payoff k T).comp hr)

lemma raw_nonneg {b n T : ℝ} (hT : 0 ≤ T) (hnT : n ≤ T)
    {k : Option ℝ} (hk : KindOK k) (p : ℝ × MoT.HalfPath) : 0 ≤ raw b n k T p := by
  unfold raw
  split_ifs with hg
  · have hR : 0 ≤ brownRho criticalExponent n (b + criticalExponent * n - p.1) p.2 T :=
      (Real.rpow_nonneg hT _).trans (hg T ⟨hnT, le_rfl⟩)
    apply mul_nonneg (Real.exp_pos _).le
    cases k with
    | none => exact Real.sqrt_nonneg _
    | some δ => exact (P57.weight_bounds (hk δ rfl).1 hR).1
  · exact le_rfl

lemma density_raw {U : Window} {b n T : ℝ} (hnT : n ≤ T) (k : Option ℝ)
    (h : Fld U) (x : ℝ)
    (hp : ∀ t : ℝ≥0, circlePath x n h t = circle h x (n + t) - circle h x n) :
    density b n k T h x = raw b n k T (circle h x n, circlePath x n h) := by
  have he (s : ℝ) (hs : n ≤ s) :
      brownRho criticalExponent n (b + criticalExponent * n - circle h x n) (circlePath x n h) s = deficit b h x s := by
    rw [brownRho, hp, Real.coe_toNNReal _ (sub_nonneg.mpr hs)]
    have ha : n + (s - n) = s := by ring
    rw [ha]
    dsimp only [S32.deficit, S32.Kernel.deficit]
    ring
  have hg : circlePath x n h ∈ brownGood criticalExponent n T (b + criticalExponent * n - circle h x n) ↔
      goodEvent b n T h x := forall₂_congr fun s hs => by rw [he s hs.1]
  have ht : circle h x n + circlePath x n h (T - n).toNNReal = circle h x T := by
    rw [hp, Real.coe_toNNReal _ (sub_nonneg.mpr hnT)]
    have ha : n + (T - n) = T := by ring
    rw [ha]
    ring
  cases k <;> simp only [S32.Kernel.density, S32.Kernel.goodDensity, S32.Kernel.goodSHDensity, raw, hg, ht, rate,
    payoff, he T hnT, S32.Kernel.exponential] <;> split_ifs <;> ring

lemma raw_bound {b n T : ℝ} (hb : 0 ≤ b) (hT : 0 ≤ T) (hnT : n ≤ T)
    {k : Option ℝ} (hk : KindOK k) (p : ℝ × MoT.HalfPath) :
    raw b n k T p ≤ (2 + Real.sqrt T) * startBound b T := by
  unfold raw
  split_ifs with hg
  · let R := brownRho criticalExponent n (b + criticalExponent * n - p.1) p.2 T
    have hR : 0 ≤ R := (Real.rpow_nonneg hT _).trans (hg T ⟨hnT, le_rfl⟩)
    have hid : b + criticalExponent * T - (p.1 + p.2 (T - n).toNNReal) = R := by
      dsimp [R, brownRho]; ring
    have bound (δ : ℝ) (hδ : δ ∈ Icc 0 gapMax) :
        Real.exp ((criticalExponent - δ) * (p.1 + p.2 (T - n).toNNReal) -
          (criticalExponent - δ)^2 * T / 2) * (1 + R) ≤ startBound b T := by
      have he := initial_factor_bound hb hT hδ (show 0 ≤ b + criticalExponent * T -
        (p.1 + p.2 (T - n).toNNReal) by rw [hid]; exact hR)
      rwa [hid] at he
    cases k with
    | some δ =>
      simp only [rate, payoff]
      have he := bound δ (hk δ rfl)
      have hw := P57.weight_bounds (hk δ rfl).1 hR
      change Real.exp _ * weight δ R ≤ _
      calc
        _ ≤ Real.exp _ * (2 * (1 + R)) := mul_le_mul_of_nonneg_left (hw.2.trans (by linarith)) (Real.exp_pos _).le
        _ ≤ 2 * startBound b T := by nlinarith
        _ ≤ _ := by nlinarith [mul_nonneg (Real.sqrt_nonneg T) (startBound_pos b T).le]
    | none =>
      simp only [rate, payoff]
      have he := bound 0 ⟨le_rfl, gapMax_mem.1.le⟩
      simp only [sub_zero] at he
      change Real.exp _ * Real.sqrt T ≤ _
      have he' : Real.exp (criticalExponent * (p.1 + p.2 (T - n).toNNReal) -
          criticalExponent ^ 2 * T / 2) ≤ startBound b T := by
        nlinarith [mul_nonneg (Real.exp_pos (criticalExponent * (p.1 + p.2 (T - n).toNNReal) -
          criticalExponent ^ 2 * T / 2)).le hR]
      calc
        _ ≤ startBound b T * Real.sqrt T := mul_le_mul_of_nonneg_right he' (Real.sqrt_nonneg T)
        _ ≤ _ := by nlinarith [startBound_pos b T]
  · exact mul_nonneg (by positivity) (startBound_pos b T).le

end CriticalFK.P58.Boundary
