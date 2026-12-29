import CriticalFK.P57BrownianTilt
import CriticalFK.P45Basic

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.P58
open S31

lemma measurableSet_alive_joint (δ a T : ℝ) :
    MeasurableSet {p : ℝ × MoT.HalfPath | p.2 ∈ brownAlive δ a T p.1} := by
  by_cases h : a ≤ T
  · have hm : Measurable (fun p : ℝ × MoT.HalfPath => MoT.S04L1.lin 1 δ p.1 (-p.2)) :=
      (MoT.S04L1.measurable_lin 1 δ).comp (measurable_fst.prodMk measurable_snd.neg)
    convert hm (MoT.S04L1.measurableSet_alive (T - a).toNNReal) using 1
    ext p
    change p.2 ∈ brownAlive δ a T p.1 ↔ _
    rw [P45.alive_eq δ a T p.1 h]
    rfl
  · have he : {p : ℝ × MoT.HalfPath | p.2 ∈ brownAlive δ a T p.1} = univ := by
      ext p
      simp [brownAlive, Icc_eq_empty_of_lt (lt_of_not_ge h)]
    rw [he]
    exact MeasurableSet.univ

lemma measurableSet_bad_joint (δ a n T : ℝ) :
    MeasurableSet {p : ℝ × MoT.HalfPath | p.2 ∈ brownBad δ a n T p.1} := by
  apply (measurableSet_alive_joint δ a T).inter
  apply IsOpen.measurableSet
  change IsOpen {p : ℝ × MoT.HalfPath | ∃ s ∈ Icc n T, brownRho δ a p.1 p.2 s < barrier s}
  simp only [setOf_exists]
  refine isOpen_iUnion fun s => ?_
  simp only [setOf_and]
  by_cases hs : s ∈ Icc n T
  · simp only [hs, setOf_true, univ_inter]
    exact isOpen_lt ((continuous_fst.add continuous_const).sub
      ((continuous_eval_const _).comp continuous_snd)) continuous_const
  · simp [hs]

/-- A common event for the killed additive and the two bad masses. -/
def killedEvent (bad : Bool) (δ a n T R : ℝ) : Set MoT.HalfPath :=
  if bad then brownBad δ a n T R else brownAlive δ a T R

lemma measurableSet_killed_joint (bad : Bool) (δ a n T : ℝ) :
    MeasurableSet {p : ℝ × MoT.HalfPath | p.2 ∈ killedEvent bad δ a n T p.1} := by
  cases bad
  · exact measurableSet_alive_joint δ a T
  · exact measurableSet_bad_joint δ a n T

lemma killedEvent_alive (bad : Bool) (δ a n T R : ℝ) :
    killedEvent bad δ a n T R ⊆ brownAlive δ a T R := by
  cases bad
  · exact Subset.rfl
  · exact inter_subset_left

lemma killedEvent_addDrift {a n T : ℝ} (haT : a ≤ T) (han : a ≤ n)
    (bad : Bool) (γ R : ℝ) (w : MoT.HalfPath) :
    MoT.Pf.S24_N7.addDrift γ (T - a).toNNReal w ∈ killedEvent bad 2 a n T R ↔
      w ∈ killedEvent bad (2 - γ) a n T R := by
  have ha : MoT.Pf.S24_N7.addDrift γ (T - a).toNNReal w ∈ brownAlive 2 a T R ↔
      w ∈ brownAlive (2 - γ) a T R :=
    forall₂_congr fun s hs => by rw [P57.brownRho_addDrift haT γ R w hs]
  cases bad
  · exact ha
  · change (_ ∧ _) ↔ (_ ∧ _)
    refine and_congr ha (exists_congr fun s => and_congr_right fun hs => ?_)
    rw [P57.brownRho_addDrift haT γ R w ⟨han.trans hs.1, hs.2⟩]

lemma integral_tilt_killed {a n T : ℝ} (haT : a ≤ T) (han : a ≤ n)
    (bad : Bool) (γ R : ℝ) {q : ℝ → ℝ} (hq : Measurable q) :
    (∫ w, Real.exp (γ * w (T - a).toNNReal - γ ^ 2 * (T - a) / 2) *
      (if w ∈ killedEvent bad 2 a n T R then q (brownRho 2 a R w T) else 0) ∂brownLaw) =
      ∫ w in killedEvent bad (2 - γ) a n T R, q (brownRho (2 - γ) a R w T) ∂brownLaw := by
  have hmE (δ : ℝ) : MeasurableSet (killedEvent bad δ a n T R) :=
    (measurableSet_killed_joint bad δ a n T).preimage (measurable_const.prodMk measurable_id)
  have hm : Measurable (fun w => if w ∈ killedEvent bad 2 a n T R then
      q (brownRho 2 a R w T) else 0) :=
    Measurable.ite (hmE 2) (hq.comp (P57.measurable_brownRho 2 a R T)) measurable_const
  have he := P57.integral_brownian_tilt γ (T - a).toNNReal hm
  rw [Real.coe_toNNReal _ (sub_nonneg.mpr haT)] at he
  rw [he, ← integral_indicator (hmE (2 - γ))]
  apply integral_congr_ae
  exact ae_of_all _ fun w => by
    simp only [killedEvent_addDrift haT han,
      P57.brownRho_addDrift haT γ R w ⟨haT, le_rfl⟩]
    rfl

def killedRaw (bad : Bool) (b a n γ T : ℝ) (q : ℝ → ℝ)
    (p : ℝ × MoT.HalfPath) : ℝ :=
  if p.2 ∈ killedEvent bad 2 a n T (b + 2 * a - p.1) then
    Real.exp (γ * (p.1 + p.2 (T - a).toNNReal) - γ ^ 2 * T / 2) *
      q (brownRho 2 a (b + 2 * a - p.1) p.2 T)
  else 0

lemma measurable_killedRaw (bad : Bool) (b a n γ T : ℝ) {q : ℝ → ℝ}
    (hq : Measurable q) : Measurable (killedRaw bad b a n γ T q) := by
  have hm : Measurable (fun p : ℝ × MoT.HalfPath => (b + 2 * a - p.1, p.2)) :=
    (measurable_const.sub measurable_fst).prodMk measurable_snd
  refine Measurable.ite ((measurableSet_killed_joint bad 2 a n T).preimage hm) ?_ measurable_const
  have hr : Measurable (fun p : ℝ × MoT.HalfPath =>
      brownRho 2 a (b + 2 * a - p.1) p.2 T) :=
    ((measurable_const.sub measurable_fst).add_const _).sub
      ((MoT.S04L1.measurable_eval _).comp measurable_snd)
  exact (((measurable_fst.add ((MoT.S04L1.measurable_eval _).comp measurable_snd)).const_mul _).sub_const _).exp.mul
    (hq.comp hr)

lemma killedRaw_integral {a n T : ℝ} (haT : a ≤ T) (han : a ≤ n)
    (bad : Bool) (b γ β : ℝ) {q : ℝ → ℝ} (hq : Measurable q) :
    (∫ w, killedRaw bad b a n γ T q (β, w) ∂brownLaw) =
      Real.exp (γ * β - γ ^ 2 * a / 2) *
        ∫ w in killedEvent bad (2 - γ) a n T (b + 2 * a - β),
          q (brownRho (2 - γ) a (b + 2 * a - β) w T) ∂brownLaw := by
  have he (w : MoT.HalfPath) : killedRaw bad b a n γ T q (β, w) =
      Real.exp (γ * β - γ ^ 2 * a / 2) *
        (Real.exp (γ * w (T - a).toNNReal - γ ^ 2 * (T - a) / 2) *
          (if w ∈ killedEvent bad 2 a n T (b + 2 * a - β) then
            q (brownRho 2 a (b + 2 * a - β) w T) else 0)) := by
    unfold killedRaw
    split_ifs
    · rw [← mul_assoc, ← Real.exp_add]
      congr 2
      ring
    · simp
  simp_rw [he]
  rw [integral_const_mul, integral_tilt_killed haT han bad γ _ hq]

lemma initial_factor_bound {b a δ β : ℝ} (hb : 0 ≤ b) (ha : 0 ≤ a)
    (hδ : δ ∈ Icc (0 : ℝ) 1) (hR : 0 ≤ b + 2 * a - β) :
    Real.exp ((2 - δ) * β - (2 - δ) ^ 2 * a / 2) * (1 + (b + 2 * a - β)) ≤
      Real.exp (2 * b + 2 * a) := by
  let R := b + 2 * a - β
  have he := P57.endpoint_exp_bound hb ha hδ hR
  have hid : b + 2 * a - R = β := by dsimp [R]; ring
  change Real.exp ((2 - δ) * (b + 2 * a - R) - _) ≤ _ at he
  rw [hid] at he
  calc
    _ ≤ Real.exp (2 * b + 2 * a - R) * Real.exp R :=
      mul_le_mul he (by linarith [Real.add_one_le_exp R]) (by linarith [hR]) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

lemma killedRaw_bounds {b a T δ L : ℝ} (hb : 0 ≤ b) (hT : 0 ≤ T) (haT : a ≤ T)
    (hδ : δ ∈ Icc (0 : ℝ) 1) (hL : 0 ≤ L) {q : ℝ → ℝ}
    (hq : ∀ R > 0, 0 ≤ q R ∧ q R ≤ L * (1 + R))
    (bad : Bool) (n : ℝ) (p : ℝ × MoT.HalfPath) :
    0 ≤ killedRaw bad b a n (2 - δ) T q p ∧
      killedRaw bad b a n (2 - δ) T q p ≤ L * Real.exp (2 * b + 2 * T) := by
  unfold killedRaw
  split_ifs with hE
  · let R := brownRho 2 a (b + 2 * a - p.1) p.2 T
    have hR : 0 < R := killedEvent_alive bad 2 a n T _ hE T ⟨haT, le_rfl⟩
    have hid : b + 2 * T - R = p.1 + p.2 (T - a).toNNReal := by
      dsimp [R, brownRho]
      ring
    refine ⟨mul_nonneg (Real.exp_pos _).le (hq R hR).1, ?_⟩
    have he := initial_factor_bound hb hT hδ (show 0 ≤ b + 2 * T -
      (p.1 + p.2 (T - a).toNNReal) by rw [← hid]; linarith)
    have hrid : b + 2 * T - (p.1 + p.2 (T - a).toNNReal) = R := by linarith [hid]
    rw [hrid] at he
    calc
      _ ≤ Real.exp _ * (L * (1 + R)) := mul_le_mul_of_nonneg_left (hq R hR).2 (Real.exp_pos _).le
      _ = L * (Real.exp _ * (1 + R)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left he hL
  · exact ⟨le_rfl, mul_nonneg hL (Real.exp_pos _).le⟩

end CriticalFK.P58
