import CriticalFK.P58BoundaryBasic

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P58.Boundary
open S31 (brownLaw brownRho brownAlive brownBad brownGood)
open S32

lemma brownRho_addDrift {a T : ℝ} (haT : a ≤ T) (γ R : ℝ)
    (w : MoT.HalfPath) {s : ℝ} (hs : s ∈ Icc a T) :
    brownRho criticalExponent a R (MoT.Pf.S24_N7.addDrift γ (T - a).toNNReal w) s =
      brownRho (criticalExponent - γ) a R w s := by
  simp only [brownRho, MoT.Pf.S24_N7.addDrift, ContinuousMap.coe_mk,
    Real.coe_toNNReal _ (sub_nonneg.mpr hs.1), Real.coe_toNNReal _ (sub_nonneg.mpr haT),
    min_eq_left (sub_le_sub_right hs.2 a)]
  ring

lemma killedEvent_addDrift {a n T : ℝ} (haT : a ≤ T) (han : a ≤ n)
    (bad : Bool) (γ R : ℝ) (w : MoT.HalfPath) :
    MoT.Pf.S24_N7.addDrift γ (T - a).toNNReal w ∈ killedEvent bad criticalExponent a n T R ↔
      w ∈ killedEvent bad (criticalExponent - γ) a n T R := by
  have ha : MoT.Pf.S24_N7.addDrift γ (T - a).toNNReal w ∈ brownAlive criticalExponent a T R ↔
      w ∈ brownAlive (criticalExponent - γ) a T R :=
    forall₂_congr fun s hs => by rw [brownRho_addDrift haT γ R w hs]
  cases bad
  · exact ha
  · change (_ ∧ _) ↔ (_ ∧ _)
    refine and_congr ha (exists_congr fun s => and_congr_right fun hs => ?_)
    rw [brownRho_addDrift haT γ R w ⟨han.trans hs.1, hs.2⟩]

lemma integral_tilt_killed {a n T : ℝ} (haT : a ≤ T) (han : a ≤ n)
    (bad : Bool) (γ R : ℝ) {q : ℝ → ℝ} (hq : Measurable q) :
    (∫ w, Real.exp (γ * w (T - a).toNNReal - γ ^ 2 * (T - a) / 2) *
      (if w ∈ killedEvent bad criticalExponent a n T R then q (brownRho criticalExponent a R w T) else 0) ∂brownLaw) =
      ∫ w in killedEvent bad (criticalExponent - γ) a n T R, q (brownRho (criticalExponent - γ) a R w T) ∂brownLaw := by
  have hmE (δ : ℝ) : MeasurableSet (killedEvent bad δ a n T R) :=
    (measurableSet_killed_joint bad δ a n T).preimage (measurable_const.prodMk measurable_id)
  have hm : Measurable (fun w => if w ∈ killedEvent bad criticalExponent a n T R then
      q (brownRho criticalExponent a R w T) else 0) :=
    Measurable.ite (hmE criticalExponent) (hq.comp (P57.measurable_brownRho criticalExponent a R T)) measurable_const
  have he := P57.integral_brownian_tilt γ (T - a).toNNReal hm
  rw [Real.coe_toNNReal _ (sub_nonneg.mpr haT)] at he
  rw [he, ← integral_indicator (hmE (criticalExponent - γ))]
  apply integral_congr_ae
  exact ae_of_all _ fun w => by
    simp only [killedEvent_addDrift haT han,
      brownRho_addDrift haT γ R w ⟨haT, le_rfl⟩]
    rfl

def killedRaw (bad : Bool) (b a n γ T : ℝ) (q : ℝ → ℝ)
    (p : ℝ × MoT.HalfPath) : ℝ :=
  if p.2 ∈ killedEvent bad criticalExponent a n T (b + criticalExponent * a - p.1) then
    Real.exp (γ * (p.1 + p.2 (T - a).toNNReal) - γ ^ 2 * T / 2) *
      q (brownRho criticalExponent a (b + criticalExponent * a - p.1) p.2 T)
  else 0

lemma measurable_killedRaw (bad : Bool) (b a n γ T : ℝ) {q : ℝ → ℝ}
    (hq : Measurable q) : Measurable (killedRaw bad b a n γ T q) := by
  have hm : Measurable (fun p : ℝ × MoT.HalfPath => (b + criticalExponent * a - p.1, p.2)) :=
    (measurable_const.sub measurable_fst).prodMk measurable_snd
  refine Measurable.ite ((measurableSet_killed_joint bad criticalExponent a n T).preimage hm) ?_ measurable_const
  have hr : Measurable (fun p : ℝ × MoT.HalfPath =>
      brownRho criticalExponent a (b + criticalExponent * a - p.1) p.2 T) :=
    ((measurable_const.sub measurable_fst).add_const _).sub
      ((MoT.S04L1.measurable_eval _).comp measurable_snd)
  exact (((measurable_fst.add ((MoT.S04L1.measurable_eval _).comp measurable_snd)).const_mul _).sub_const _).exp.mul
    (hq.comp hr)

lemma killedRaw_integral {a n T : ℝ} (haT : a ≤ T) (han : a ≤ n)
    (bad : Bool) (b γ β : ℝ) {q : ℝ → ℝ} (hq : Measurable q) :
    (∫ w, killedRaw bad b a n γ T q (β, w) ∂brownLaw) =
      Real.exp (γ * β - γ ^ 2 * a / 2) *
        ∫ w in killedEvent bad (criticalExponent - γ) a n T (b + criticalExponent * a - β),
          q (brownRho (criticalExponent - γ) a (b + criticalExponent * a - β) w T) ∂brownLaw := by
  have he (w : MoT.HalfPath) : killedRaw bad b a n γ T q (β, w) =
      Real.exp (γ * β - γ ^ 2 * a / 2) *
        (Real.exp (γ * w (T - a).toNNReal - γ ^ 2 * (T - a) / 2) *
          (if w ∈ killedEvent bad criticalExponent a n T (b + criticalExponent * a - β) then
            q (brownRho criticalExponent a (b + criticalExponent * a - β) w T) else 0)) := by
    unfold killedRaw
    split_ifs
    · rw [← mul_assoc, ← Real.exp_add]
      congr 2
      ring
    · simp
  simp_rw [he]
  rw [integral_const_mul, integral_tilt_killed haT han bad γ _ hq]

lemma killedRaw_bounds {b a T δ L : ℝ} (hb : 0 ≤ b) (hT : 0 ≤ T) (haT : a ≤ T)
    (hδ : δ ∈ Icc (0 : ℝ) gapMax) (hL : 0 ≤ L) {q : ℝ → ℝ}
    (hq : ∀ R > 0, 0 ≤ q R ∧ q R ≤ L * (1 + R))
    (bad : Bool) (n : ℝ) (p : ℝ × MoT.HalfPath) :
    0 ≤ killedRaw bad b a n (criticalExponent - δ) T q p ∧
      killedRaw bad b a n (criticalExponent - δ) T q p ≤ L * startBound b T := by
  unfold killedRaw
  split_ifs with hE
  · let R := brownRho criticalExponent a (b + criticalExponent * a - p.1) p.2 T
    have hR : 0 < R := killedEvent_alive bad criticalExponent a n T _ hE T ⟨haT, le_rfl⟩
    have hid : b + criticalExponent * T - R = p.1 + p.2 (T - a).toNNReal := by
      dsimp [R, brownRho]
      ring
    refine ⟨mul_nonneg (Real.exp_pos _).le (hq R hR).1, ?_⟩
    have he := initial_factor_bound hb hT hδ (show 0 ≤ b + criticalExponent * T -
      (p.1 + p.2 (T - a).toNNReal) by rw [← hid]; linarith)
    have hrid : b + criticalExponent * T - (p.1 + p.2 (T - a).toNNReal) = R := by linarith [hid]
    rw [hrid] at he
    calc
      _ ≤ Real.exp _ * (L * (1 + R)) := mul_le_mul_of_nonneg_left (hq R hR).2 (Real.exp_pos _).le
      _ = L * (Real.exp _ * (1 + R)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left he hL
  · exact ⟨le_rfl, mul_nonneg hL (startBound_pos _ _).le⟩

end CriticalFK.P58.Boundary
