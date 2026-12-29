import CriticalFK.P114Common
import CriticalFK.P104Meas
import MoT.S32L3B

/-! P114: the stable path has a negative jump on each side in every interval `(0,t]`, and hence there are negative
jumps of the lengths before every time of survival. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P114
open CriticalFK.S05
open P102 (Regular Good large eps term approx intensity strip)

/-! ### One listed point is a jump -/

theorem term_none {j : RawJumps} {k : ℕ} {ε t : ℝ} (h : j k = none) : term j ε t k = 0 := by unfold term; rw [h]; rfl

/-- The list without its entry `k`. -/
def del (j : RawJumps) (k : ℕ) : RawJumps := fun l => if l = k then none else j l

theorem del_self (j : RawJumps) (k : ℕ) : del j k k = none := ite_eq_left rfl
theorem del_ne (j : RawJumps) {k l : ℕ} (h : l ≠ k) : del j k l = j l := ite_eq_right h

theorem del_good {j : RawJumps} (hj : Good j) (k : ℕ) : Good (del j k) := fun T n => (hj T n).subset (by
  rintro l ⟨a, h1, h2⟩
  by_cases h : l = k
  · rw [h, del_self] at h1; cases h1
  · exact ⟨a, by rwa [del_ne j h] at h1, h2⟩)

/-- The step of one jump. -/
def stepOf (a : ℝ × ℝ) (t : ℝ≥0) : ℝ := if a.1 ≤ t then a.2 else 0

theorem approx_del {γ : ℝ} {j : RawJumps} (hj : Good j) {k : ℕ} {a : ℝ × ℝ} (ha : j k = some a) {n : ℕ} (hn : eps n < |a.2|)
    (t : ℝ≥0) : approx γ j n t = approx γ (del j k) n t + stepOf a t := by
  obtain ⟨T, hT⟩ := exists_nat_ge (t : ℝ)
  show compensatedSum γ j ((1 / 2 : ℝ) ^ n) t = compensatedSum γ (del j k) ((1 / 2 : ℝ) ^ n) t + _
  rw [P102.compensatedSum_eq, P102.compensatedSum_eq]
  have h1 : ∑' l, term j (eps n) t l = ∑' l, term (del j k) (eps n) t l + stepOf a t := by
    have hs : ∀ j' : RawJumps, Good j' → Summable (term j' (eps n) t) := fun j' h =>
      summable_of_ne_finset_zero (s := (h T n).toFinset) fun l hl => P102.term_support hT fun h' => hl ((h T n).mem_toFinset.2 h')
    have h2 : stepOf a t = ∑' l, if l = k then stepOf a t else 0 := (tsum_ite_eq k fun _ => stepOf a t).symm
    rw [h2, ← (hs _ (del_good hj k)).tsum_add (summable_of_ne_finset_zero (s := {k}) fun l hl => ite_eq_right (by simpa using hl))]
    refine tsum_congr fun l => ?_
    by_cases h : l = k
    · subst h
      rw [term_none (del_self j l), zero_add, ite_eq_left rfl]
      unfold term stepOf
      rw [ha]
      show (if a.1 ≤ (t : ℝ) ∧ eps n < |a.2| then a.2 else 0) = _
      simp only [hn, and_true]
    · rw [ite_eq_right h, add_zero]
      unfold term; rw [del_ne j h]
  rw [h1]; ring

theorem eps_small {y : ℝ} (hy : y ≠ 0) : ∀ᶠ n in atTop, eps n < |y| :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num) : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0)).eventually
    (gt_mem_nhds (abs_pos.2 hy))

theorem del_regular {γ : ℝ} {j : RawJumps} (hj : Regular γ j) {k : ℕ} {a : ℝ × ℝ} (ha : j k = some a) (h0 : a.2 ≠ 0) :
    Regular γ (del j k) ∧ ∀ t, stableCoordinate γ j t = stableCoordinate γ (del j k) t + stepOf a t := by
  have h1 : ∀ᶠ n in atTop, ∀ t, approx γ (del j k) n t = approx γ j n t - stepOf a t := (eps_small h0).mono fun n hn t => by
    rw [approx_del hj.good ha hn t]; ring
  have h2 : ∀ t, Tendsto (fun n => approx γ (del j k) n t) atTop (𝓝 (stableCoordinate γ j t - stepOf a t)) := fun t =>
    ((hj.lim t).sub_const _).congr' (h1.mono fun n hn => (hn t).symm)
  have h3 : ∀ t, stableCoordinate γ (del j k) t = stableCoordinate γ j t - stepOf a t := fun t => (h2 t).limUnder_eq
  refine ⟨⟨del_good hj.good k, fun t => by rw [h3]; exact h2 t, fun T ε hε => ?_⟩, fun t => by rw [h3]; ring⟩
  filter_upwards [hj.unif T ε hε, h1] with n hn hn' t ht
  rw [h3, hn' t, dist_sub_right]
  exact hn t ht

/-- **A listed point, alone at its time, is a jump of the coordinate.** -/
theorem coordinate_jump {γ : ℝ} {j : RawJumps} (hj : Regular γ j) {k : ℕ} {a : ℝ × ℝ} (ha : j k = some a) (h0 : a.2 ≠ 0)
    (hpos : 0 < a.1) (hal : ∀ l b, j l = some b → b.1 = a.1 → l = k) {p : ℝ}
    (hp : Tendsto (stableCoordinate γ j) (𝓝[<] a.1.toNNReal) (𝓝 p)) : stableCoordinate γ j a.1.toNNReal - p = a.2 := by
  obtain ⟨h1, h2⟩ := del_regular hj ha h0
  obtain ⟨u, hu⟩ : ∃ u, u = a.1.toNNReal := ⟨_, rfl⟩
  have hua : (u : ℝ) = a.1 := by rw [hu, Real.coe_toNNReal _ hpos.le]
  rw [← hu] at hp ⊢
  have hne := P101.lt_neBot (show 0 < u by exact_mod_cast hua ▸ hpos)
  have hc : ContinuousAt (stableCoordinate γ (del j k)) u := coordinate_continuousAt h1 fun l b hb hbu => by
    have hl : l ≠ k := fun h => by rw [h, del_self] at hb; cases hb
    rw [del_ne j hl] at hb
    exact hl (hal l b hb (hbu.trans hua))
  have h3 : Tendsto (stableCoordinate γ j) (𝓝[<] u) (𝓝 (stableCoordinate γ (del j k) u)) := by
    refine (hc.tendsto.mono_left nhdsWithin_le_nhds).congr' (eventually_mem_nhdsWithin.mono fun t ht => ?_)
    have : ¬ a.1 ≤ (t : ℝ) := by rw [← hua]; exact not_le.2 (by exact_mod_cast ht)
    rw [h2 t, stepOf, ite_eq_right this, add_zero]
  rw [tendsto_nhds_unique hp h3, h2 u, stepOf, ite_eq_left hua.ge]
  ring

/-! ### The list has negative points at once -/

def negSet (t : ℝ) : Set (ℝ × ℝ) := {a | a.1 ≤ t ∧ a.2 < 0}

theorem negSet_meas (t : ℝ) : MeasurableSet (negSet t) :=
  (measurableSet_le measurable_fst measurable_const).inter (measurableSet_lt measurable_snd measurable_const)

theorem rateA_pos {γ : ℝ} (h : Subcritical γ) : 0 < P102.rateA γ false := by
  have h1 := P102.index_gt h
  have h2 : (1 : ℝ) < (2 : ℝ) ^ (index γ - 1) := Real.one_lt_rpow (by norm_num) (by linarith)
  unfold P102.rateA jumpCoefficient
  exact div_pos (mul_pos (by norm_num) (by linarith)) (by linarith)

theorem negSet_top {γ : ℝ} (h : Subcritical γ) {t : ℝ} (ht : 0 < t) : intensity γ (negSet t) = ⊤ := by
  have h1 := P102.index_gt h
  have hr := rateA_pos h
  have key : ∀ n : ℕ, ENNReal.ofReal (t * P102.rateA γ false) ≤ ENNReal.ofReal (eps n) * intensity γ (negSet t) := fun n => by
    have h2 := P102.lintegral_strip h false n ht.le
    have h3 : ∫⁻ a, strip false n t a ∂intensity γ ≤ ∫⁻ a, (negSet t).indicator (fun _ => ENNReal.ofReal (eps n)) a ∂intensity γ := by
      refine lintegral_mono fun a => ?_
      unfold strip P102.ann
      split_ifs with h4 h5
      · have h6 : P102.sg false * a.2 = -a.2 := by simp [P102.sg]
        rw [h6] at h5 ⊢
        have : a ∈ negSet t := ⟨h4, by linarith [P102.eps_pos (n + 1), h5.1]⟩
        rw [indicator_of_mem this]
        exact ENNReal.ofReal_le_ofReal h5.2
      · exact zero_le
      · exact zero_le
    rw [h2, lintegral_indicator_const (negSet_meas t)] at h3
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) h3
    unfold P102.rate
    have : 1 ≤ eps n ^ (1 - index γ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos (P102.eps_pos n) (P102.eps_le_one n) (by linarith)
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hr.le this) ht.le
  by_contra hne
  have h2 : Tendsto (fun n => ENNReal.ofReal (eps n) * intensity γ (negSet t)) atTop (𝓝 0) := by
    have h3 : Tendsto (fun n => ENNReal.ofReal (eps n)) atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
      rwa [ENNReal.ofReal_zero] at this
    have := ENNReal.Tendsto.mul_const h3 (Or.inr hne)
    rwa [zero_mul] at this
  have h4 := ge_of_tendsto' h2 key
  exact absurd (ENNReal.ofReal_pos.2 (mul_pos ht hr)) (not_lt.2 h4)

theorem ae_neg_point {γ : ℝ} (h : Subcritical γ) {t : ℝ≥0} (ht : 0 < t) : ∀ᵐ j ∂stableJumpsLaw γ,
    ∃ k a, j k = some a ∧ 0 < a.1 ∧ a.1 ≤ (t : ℝ) ∧ a.2 < 0 ∧ ∀ l b, j l = some b → b.1 = a.1 → l = k := by
  have h1 := MoT.POIA.void (P102.isPoisson γ) (negSet_meas t)
  rw [negSet_top h (by exact_mod_cast ht), MoT.POIA.nexp_top] at h1
  have h2 := MoT.S04J0.ae_label_injective (intensity γ) (f := Prod.fst) measurable_fst fun s => by
    rw [show (Prod.fst ⁻¹' {s} : Set (ℝ × ℝ)) = {s} ×ˢ univ by ext; simp, intensity, Measure.prod_prod,
      Measure.restrict_apply (measurableSet_singleton s), measure_mono_null inter_subset_left (measure_singleton s), zero_mul]
  have h3 : ∀ᵐ j ∂stableJumpsLaw γ, ∀ n x, j n = some x → 0 < x.1 := MoT.S08L.ae_poissonSeq (μ := intensity γ) (p := fun x => 0 < x.1)
    (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi))
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1, h2, h3] with j j1 j2 j3
  have j1' : ¬ ∀ n x, j n = some x → x ∉ negSet t := fun k => j1 ((MoT.S04J0.pointMeasure_eq_zero (negSet_meas t)).2 k)
  push Not at j1'
  obtain ⟨k, a, ha, ha'⟩ := j1'
  exact ⟨k, a, ha, j3 k a ha, ha'.1, ha'.2, fun l b hb hba => j2 l k b a hb ha hba⟩

/-- A path has a negative jump on the side `i` up to `t`. -/
def NegJ (t : ℝ≥0) (i : Bool) (w : LengthPath) : Prop := ∃ u ∈ Ioc 0 t, sideValue (jump w u) i < 0

theorem ae_stable_neg {γ : ℝ} (h : Subcritical γ) {t : ℝ≥0} (ht : 0 < t) (i : Bool) :
    ∀ᵐ j ∂(stableJumpsLaw γ).prod (stableJumpsLaw γ), NegJ t i (stablePair γ j) := by
  have hP := prob_stableJumps γ
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (P102.ae_regular h), Measure.quasiMeasurePreserving_snd.ae (P102.ae_regular h),
    Measure.quasiMeasurePreserving_fst.ae (ae_neg_point h ht), Measure.quasiMeasurePreserving_snd.ae (ae_neg_point h ht)] with j h1 h2 h3 h4
  have hval := P102.stablePair_val h1 h2
  have key : ∀ j' : RawJumps, Regular γ j' → (∀ s, sideValue ((stablePair γ j).val s) i = stableCoordinate γ j' s) →
      (∃ k a, j' k = some a ∧ 0 < a.1 ∧ a.1 ≤ (t : ℝ) ∧ a.2 < 0 ∧ ∀ l b, j' l = some b → b.1 = a.1 → l = k) → NegJ t i (stablePair γ j) := by
    rintro j' hj' hv ⟨k, a, ha, a1, a2, a3, a4⟩
    refine ⟨a.1.toNNReal, ⟨Real.toNNReal_pos.2 a1, Real.toNNReal_le_iff_le_coe.2 a2⟩, ?_⟩
    have hcont : Continuous fun x : Split => sideValue x i := by
      cases i
      · exact continuous_fst
      · exact continuous_snd
    have h5 := (hcont.tendsto _).comp (P101.tendsto_pre (stablePair γ j) a.1.toNNReal)
    have h6 := coordinate_jump hj' ha a3.ne a1 a4 (h5.congr fun s => hv s)
    unfold jump
    rw [P101.side_sub, hv, h6]; exact a3
  cases i
  · exact key j.1 h1 (fun s => by rw [hval]; rfl) h3
  · exact key j.2 h2 (fun s => by rw [hval]; rfl) h4

/-! ### The exploration -/

theorem measurableSet_negJ (t : ℝ≥0) (i : Bool) : MeasurableSet {w : LengthPath | NegJ t i w} := by
  let p : ℕ → ℕ → LengthPath → ℝ≥0 × Bool := fun n k w => ((thresholdList w t (1 / ((n : ℝ) + 1)))[k]?).elim (0, false) id
  have hp : ∀ n k, Measurable (p n k) := fun n k =>
    (MoT.S06P1.measurable_elim _ measurable_id).comp ((measurable_nth k).comp
      ((P101.measurable_list (M := t) Nat.one_div_pos_of_nat).mono (prefix_le t) le_rfl))
  have e : {w : LengthPath | NegJ t i w} = ⋃ n, ⋃ k, ({w | (p n k w).1 ∈ Ioc 0 t} ∩ ({w | (p n k w).2 = i} ∩
      {w | sideValue (jump w (p n k w).1) (p n k w).2 < 0})) := by
    ext w
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    constructor
    · rintro ⟨u, hu, h⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.2 h.ne)
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 ((P101.mem_list w t Nat.one_div_pos_of_nat (u, i)).2 ⟨hu, hn⟩)
      have : p n k w = (u, i) := by show Option.elim _ _ _ = _; rw [hk]; rfl
      exact ⟨n, k, by rw [this]; exact ⟨hu, rfl, h⟩⟩
    · rintro ⟨n, k, h1, h2, h3⟩
      exact ⟨_, h1, by rw [← h2]; exact h3⟩
  rw [e]
  refine MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun k => ?_
  exact ((hp n k).fst measurableSet_Ioc).inter (((hp n k).snd (measurableSet_singleton i)).inter
    ((P104.measurable_sideJump measurable_id (hp n k)) measurableSet_Iio))

/-- The path stopped at `t`. -/
def stopL (t : ℝ≥0) (w : LengthPath) : LengthPath := ⟨stoppedPath w t, by
  have h1 : IsCadlag fun u => (w.val (min u t)).1 := MoT.S32L3.stop_cadlag (w.2.continuous_comp continuous_fst) t
  have h2 : IsCadlag fun u => (w.val (min u t)).2 := MoT.S32L3.stop_cadlag (w.2.continuous_comp continuous_snd) t
  exact h1.continuous_comp₂ (φ := Prod.mk) h2 continuous_id⟩

theorem stopL_jump {t u : ℝ≥0} (w : LengthPath) (hu : 0 < u) (hut : u ≤ t) : jump (stopL t w) u = jump w u := by
  have hne := P101.lt_neBot hu
  have h1 : Tendsto (stopL t w).val (𝓝[<] u) (𝓝 (pre w u)) := (P101.tendsto_pre w u).congr' (eventually_mem_nhdsWithin.mono fun s hs => by
    show _ = w.val (min s t)
    rw [min_eq_left ((le_of_lt hs).trans hut)])
  unfold jump
  rw [tendsto_nhds_unique (P101.tendsto_pre (stopL t w) u) h1]
  show w.val (min u t) - _ = _
  rw [min_eq_left hut]

theorem stopL_negJ {t : ℝ≥0} {i : Bool} {w : LengthPath} : NegJ t i (stopL t w) ↔ NegJ t i w :=
  exists_congr fun u => and_congr_right fun hu => by rw [stopL_jump w hu.1 hu.2]

/-- **Negative jumps on each side before every time of survival.** -/
theorem ae_negative (h : CriticalFK.S05.U4_4_stable) {γ : ℝ} (hγ : Subcritical γ) :
    ∀ᵐ z ∂volume.restrict positiveSplits, ∀ᵐ e ∂pinchExplorationLaw γ z,
      ∀ t, 0 < t → Survives e t → ∀ i, NegJ t i e.lengths := by
  have h1 : ∀ᵐ z ∂volume.restrict positiveSplits, ∀ q : ℚ,
      ((pinchExplorationLaw γ z).restrict {e | Survives e (q : ℝ).toNNReal}).map
        (fun e => stoppedPath e.lengths (q : ℝ).toNNReal) =
          survivingStableLaw γ z (q : ℝ).toNNReal :=
    ae_all_iff.2 fun q => (h γ hγ).2.1 _
  filter_upwards [h1] with z hz
  have h2 : ∀ᵐ e ∂pinchExplorationLaw γ z, ∀ q : ℚ, ∀ i, 0 < (q : ℝ).toNNReal → Survives e (q : ℝ).toNNReal →
      NegJ (q : ℝ).toNNReal i e.lengths := by
    refine ae_all_iff.2 fun q => ae_all_iff.2 fun i => ?_
    obtain ⟨t, ht⟩ : ∃ t, t = (q : ℝ).toNNReal := ⟨_, rfl⟩
    have hzq := hz q
    rw [← ht] at hzq ⊢
    by_cases ht0 : 0 < t
    swap
    · exact Eventually.of_forall fun e h => absurd h ht0
    obtain ⟨B, hB, hBe⟩ := (measurableSet_negJ t i).compl
    have hBi : ∀ w : LengthPath, stoppedPath w t ∈ B ↔ ¬ NegJ t i w := fun w => by
      rw [← stopL_negJ, ← mem_ofPred_eq (p := fun w => NegJ t i w), ← mem_compl_iff, ← hBe]; rfl
    have hms : Measurable fun e : E => stoppedPath e.lengths t :=
      measurable_pi_iff.2 fun s =>
        ((measurable_pi_apply (min s t)).comp measurable_subtype_coe).comp measurable_lengths
    have hg : Measurable fun w : LengthPath => fun s => z + w.val (min s t) :=
      measurable_pi_iff.2 fun s =>
        (measurable_const_add z).comp ((measurable_pi_apply (min s t)).comp measurable_subtype_coe)
    have h4 : stableLaw γ {w | ¬ NegJ t i w} = 0 := by
      refine ae_iff.1 ((ae_map_iff (P102.StableConstruction_of γ hγ).1 (measurableSet_negJ t i)).2 (ae_stable_neg hγ ht0 i))
    have h3 : survivingStableLaw γ z t B = 0 := by
      unfold survivingStableLaw
      rw [Measure.map_apply hg hB]
      refine withDensity_absolutelyContinuous _ _ (measure_mono_null (fun w hw => ?_) h4)
      rintro ⟨u, hu, hu'⟩
      exact (hBi (shift z w)).1 hw ⟨u, hu, by rw [shift_jump z w hu.1]; exact hu'⟩
    rw [← hzq, Measure.map_apply hms hB, Measure.restrict_apply (hms hB)] at h3
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h3] with e he _ hs
    by_contra hc
    exact he ⟨(hBi _).2 hc, hs⟩
  filter_upwards [h2] with e he t ht hs i
  obtain ⟨q, hq0, hq1, hq2⟩ := ENNReal.lt_iff_exists_rat_btwn.1 (ENNReal.coe_pos.2 ht)
  have hle : (q : ℝ).toNNReal ≤ t := by exact_mod_cast hq2.le
  obtain ⟨u, hu, hu'⟩ := he q i (by exact_mod_cast hq1) (lt_of_le_of_lt (ENNReal.coe_le_coe.2 hle) hs)
  exact ⟨u, ⟨hu.1, hu.2.trans hle⟩, hu'⟩

end CriticalFK.P114
