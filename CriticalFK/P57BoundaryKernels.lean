import CriticalFK.P57BoundaryTilt

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.P57.Boundary
open S31 (brownLaw brownGood brownRho brownQ brownQInf brownAlive)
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
  | some δ => exact (continuous_weight δ).measurable

lemma measurable_raw (b n : ℝ) (k : Option ℝ) (T : ℝ) : Measurable (raw b n k T) := by
  have hm : Measurable (fun p : ℝ × MoT.HalfPath => (b + criticalExponent * n - p.1, p.2)) :=
    (measurable_const.sub measurable_fst).prodMk measurable_snd
  refine Measurable.ite ((measurableSet_brownGood_joint criticalExponent n T).preimage hm) ?_ measurable_const
  have hr : Measurable (fun p : ℝ × MoT.HalfPath =>
      brownRho criticalExponent n (b + criticalExponent * n - p.1) p.2 T) :=
    ((measurable_const.sub measurable_fst).add_const _).sub
      ((MoT.S04L1.measurable_eval _).comp measurable_snd)
  exact (((measurable_fst.add ((MoT.S04L1.measurable_eval _).comp measurable_snd)).const_mul _).sub_const _).exp.mul
    ((measurable_payoff k T).comp hr)

lemma raw_integral {n T : ℝ} (hnT : n ≤ T) (b : ℝ) (k : Option ℝ) (β : ℝ) :
    (∫ w, raw b n k T (β, w) ∂brownLaw) = cond b n k T β := by
  let γ := rate k
  let R := b + criticalExponent * n - β
  have ht : ∀ w : MoT.HalfPath, raw b n k T (β, w) =
      Real.exp (γ * β - γ ^ 2 * n / 2) *
        (Real.exp (γ * w (T - n).toNNReal - γ ^ 2 * (T - n) / 2) *
          (if w ∈ brownGood criticalExponent n T R then payoff k T (brownRho criticalExponent n R w T) else 0)) := by
    intro w
    unfold raw
    split_ifs with hg
    · rw [← mul_assoc, ← Real.exp_add]
      congr 2
      dsimp [γ]
      ring
    · simp
  simp_rw [ht]
  rw [integral_const_mul, integral_tilt_good hnT γ R (measurable_payoff k T)]
  cases k with
  | none =>
    simp only [γ, rate, sub_self, payoff, cond, S32.Kernel.phiSH, integral_const, smul_eq_mul]
    simp only [measureReal_def, Measure.restrict_apply_univ, R]
    ring
  | some δ =>
    have hd : criticalExponent - (criticalExponent - δ) = δ := by ring
    simp only [γ, rate, hd, payoff, cond, S32.Kernel.phi, brownQ]
    rfl

lemma measurable_cond {n T : ℝ} (hnT : n ≤ T) (b : ℝ) (k : Option ℝ) :
    Measurable (cond b n k T) := by
  have he : cond b n k T = fun β => ∫ w, raw b n k T (β, w) ∂brownLaw := by
    funext β
    exact (raw_integral hnT b k β).symm
  rw [he]
  exact (measurable_raw b n k T).stronglyMeasurable.integral_prod_right'.measurable

lemma raw_nonneg {b n T : ℝ} (hT : 0 ≤ T) (hnT : n ≤ T)
    {k : Option ℝ} (hk : KindOK k) (p : ℝ × MoT.HalfPath) : 0 ≤ raw b n k T p := by
  unfold raw
  split_ifs with hg
  · have hR : 0 ≤ brownRho criticalExponent n (b + criticalExponent * n - p.1) p.2 T :=
      (Real.rpow_nonneg hT _).trans (hg T ⟨hnT, le_rfl⟩)
    apply mul_nonneg (Real.exp_pos _).le
    cases k with
    | none => exact Real.sqrt_nonneg _
    | some δ => exact (weight_bounds (hk δ rfl).1 hR).1
  · exact le_rfl

lemma raw_bound {b n T : ℝ} (hb : 0 ≤ b) (hT : 0 ≤ T) (hnT : n ≤ T)
    {k : Option ℝ} (hk : KindOK k) (p : ℝ × MoT.HalfPath) :
    raw b n k T p ≤ (12 * Real.exp (criticalExponent * b) * (1 + Real.sqrt T)) *
      Real.exp (T - barrier T / 2) := by
  unfold raw
  split_ifs with hg
  · let R := brownRho criticalExponent n (b + criticalExponent * n - p.1) p.2 T
    have hbar : 0 ≤ barrier T := Real.rpow_nonneg hT _
    have hR : barrier T ≤ R := hg T ⟨hnT, le_rfl⟩
    have hid : b + criticalExponent * T - R = p.1 + p.2 (T - n).toNNReal := by
      dsimp [R, brownRho]
      ring
    cases k with
    | some δ =>
      have he := endpoint_weight_bound hb hT (hk δ rfl) (hbar.trans hR)
      rw [hid] at he
      refine he.trans ?_
      calc
        _ ≤ 12 * Real.exp (criticalExponent * b) * Real.exp (T - barrier T / 2) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
        _ ≤ _ := by
          have hn : 0 ≤ 12 * Real.exp (criticalExponent * b) * Real.sqrt T *
              Real.exp (T - barrier T / 2) := by positivity
          nlinarith
    | none =>
      have he := endpoint_exp_bound hb hT (show (0 : ℝ) ∈ Icc 0 gapMax by constructor <;> positivity)
        (hbar.trans hR)
      rw [hid] at he
      norm_num only [sub_zero] at he
      change Real.exp _ * Real.sqrt T ≤ _
      simp only [rate]
      have he' : Real.exp (criticalExponent * b + T - 2 * R / 3) ≤
          Real.exp (criticalExponent * b) * Real.exp (T - barrier T / 2) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith)
      calc
        _ ≤ (Real.exp (criticalExponent * b) * Real.exp (T - barrier T / 2)) * Real.sqrt T :=
          mul_le_mul_of_nonneg_right (he.trans he') (Real.sqrt_nonneg _)
        _ ≤ _ := by
          have h1 : 0 ≤ Real.exp (criticalExponent * b) * Real.exp (T - barrier T / 2) := by positivity
          have h2 := mul_nonneg h1 (Real.sqrt_nonneg T)
          nlinarith
  · positivity

lemma raw_integrable {b n T : ℝ} (hb : 0 ≤ b) (hT : 0 ≤ T) (hnT : n ≤ T)
    {k : Option ℝ} (hk : KindOK k) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] {f : Ω → ℝ × MoT.HalfPath}
    (hf : AEMeasurable f P) : Integrable (fun ω => raw b n k T (f ω)) P := by
  apply Integrable.mono' (integrable_const
    ((12 * Real.exp (criticalExponent * b) * (1 + Real.sqrt T)) * Real.exp (T - barrier T / 2)))
    ((measurable_raw b n k T).comp_aemeasurable hf).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun ω => by
    change |raw b n k T (f ω)| ≤ _
    rw [abs_of_nonneg (raw_nonneg hT hnT hk _)]
    exact raw_bound hb hT hnT hk _

lemma density_raw {U : Window} {b n T : ℝ} (hnT : n ≤ T) (k : Option ℝ)
    (h : Fld U) (x : ℝ)
    (hp : ∀ t : ℝ≥0, circlePath x n h t = circle h x (n + t) - circle h x n) :
    density b n k T h x = raw b n k T (circle h x n, circlePath x n h) := by
  have he (s : ℝ) (hs : n ≤ s) :
      brownRho criticalExponent n (b + criticalExponent * n - circle h x n) (circlePath x n h) s = deficit b h x s := by
    rw [brownRho, hp, Real.coe_toNNReal _ (sub_nonneg.mpr hs)]
    have ha : n + (s - n) = s := by ring
    rw [ha]
    unfold deficit S32.Kernel.deficit
    ring
  have hg : circlePath x n h ∈ brownGood criticalExponent n T (b + criticalExponent * n - circle h x n) ↔
      goodEvent b n T h x := forall₂_congr fun s hs => by rw [he s hs.1]
  have ht : circle h x n + circlePath x n h (T - n).toNNReal = circle h x T := by
    rw [hp, Real.coe_toNNReal _ (sub_nonneg.mpr hnT)]
    have ha : n + (T - n) = T := by ring
    rw [ha]
    ring
  cases k <;> simp only [density, S32.Kernel.density, S32.Kernel.goodDensity, S32.Kernel.goodSHDensity, raw, hg, ht, rate,
    payoff, he T hnT, S32.Kernel.exponential] <;> split_ifs <;> ring

end CriticalFK.P57.Boundary
