import CriticalFK.P604Asm
import CriticalFK.P605Radial
import CriticalFK.P616Path
import CriticalFK.P616Last
import MoT.S04L5A

/-! P849, part 1: the last times `endT a w M` are measurable for every drift, and converge as `a → 0`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P849
open S49 P604

theorem dfc_zero (w : Two) : dfc 0 w = deficit w := rfl
theorem endT_zero (w : Two) : endT 0 w = lastTime w := rfl

theorem dfc_nonneg_time (a : ℝ) (w : Two) {t : ℝ} (ht : 0 ≤ t) : dfc a w t = condPos 1 a w.1 t.toNNReal := by
  simp [dfc, S01.radialDeficit, ht]

/-- The last time is measurable in path and height, also where the path does not tend to infinity. -/
theorem measurable_endT (a : ℝ) : Measurable fun p : Two × ℝ => endT a p.1 p.2 := by
  have h := QuantumZipper.WedgeMeas.measurable_lastZero
    (f := fun (p : Two × ℝ) t => max (condPos 1 a p.1.1 t.toNNReal - p.2) 0)
    (fun p => (((continuous_condPos 1 a p.1.1).comp continuous_real_toNNReal).sub continuous_const).max continuous_const)
    (fun t => ((P44.measurable_condPos_general (fun _ : Two × ℝ => a) (fun p => p.1.1) (fun _ => t.toNNReal) measurable_const
      measurable_fst.fst measurable_const).sub measurable_snd).max measurable_const)
  convert h using 2 with p
  unfold endT QuantumZipper.lastZero
  congr 1
  ext t
  simp only [mem_ofPred_eq]
  refine and_congr_right fun ht => ?_
  rw [dfc_nonneg_time a p.1 ht]
  exact (max_eq_right_iff.trans sub_nonpos).symm

/-! ### Late returns -/

/-- Some deficit after the time `k` is at most `m`. -/
def late (a m : ℝ) (k : ℕ) : Set Two := {w | ∃ t : ℝ, k ≤ t ∧ dfc a w t ≤ m}

theorem late_le (m : ℝ) : ∃ f : ℕ → ℝ≥0∞, Tendsto f atTop (𝓝 0) ∧ ∀ a ∈ Icc (0 : ℝ) 1, ∀ k, twoLaw (late a m k) ≤ f k := by
  obtain ⟨C, hC⟩ := MoT.S04L5A.decay_uniform (v := 1) (lam := 1) one_pos one_pos 1
  let g : ℕ → ℝ≥0∞ := fun j => ENNReal.ofReal (Real.exp m) * ENNReal.ofReal (max C 0 * (1 + (j : ℝ)) ^ (-(3 / 2) : ℝ))
  have hs : Summable fun j : ℕ => max C 0 * (1 + (j : ℝ)) ^ (-(3 / 2) : ℝ) := by
    refine Summable.mul_left _ ?_
    have h := (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (show (-(3 / 2) : ℝ) < -1 by norm_num))
    refine h.congr fun j => ?_
    push_cast
    rw [add_comm]
  have hg : ∑' j, g j ≠ ⊤ := by
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hs.tsum_ofReal_ne_top
  refine ⟨fun k => ∑' j, g (j + k), ENNReal.tendsto_sum_nat_add g hg, fun a ha k => ?_⟩
  let E : ℕ → S01.VectorPath → ℝ≥0∞ := fun j b => ⨆ t ∈ Icc (j : ℝ≥0) (j + 1), ENNReal.ofReal (Real.exp (-1 * condPos 1 a b t))
  have hsub : late a m k ⊆ ⋃ j : ℕ, {w : Two | ENNReal.ofReal (Real.exp (-m)) ≤ E (j + k) w.1} := by
    rintro w ⟨t, ht, hm⟩
    have h0 : 0 ≤ t := (Nat.cast_nonneg k).trans ht
    have hk : k ≤ ⌊t⌋₊ := Nat.le_floor ht
    refine mem_iUnion.2 ⟨⌊t⌋₊ - k, ?_⟩
    rw [mem_ofPred_eq, Nat.sub_add_cancel hk]
    rw [dfc_nonneg_time a w h0] at hm
    have hi : t.toNNReal ∈ Icc (⌊t⌋₊ : ℝ≥0) (⌊t⌋₊ + 1) := by
      constructor
      · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ h0]; exact_mod_cast Nat.floor_le h0
      · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ h0]; exact_mod_cast (Nat.lt_floor_add_one t).le
    exact (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith))).trans
      (le_iSup₂ (f := fun s (_ : s ∈ Icc (⌊t⌋₊ : ℝ≥0) (⌊t⌋₊ + 1)) => ENNReal.ofReal (Real.exp (-1 * condPos 1 a w.1 s))) _ hi)
  refine (measure_mono hsub).trans ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun j => ?_))
  have hE : Measurable (E (j + k)) := MoT.S04L5A.measurable_sup_exp _ _ _ _
  have h1 : ∫⁻ w, E (j + k) w.1 ∂twoLaw = ∫⁻ b, E (j + k) b ∂S01.vectorWiener :=
    (measurePreserving_fst (μ := S01.vectorWiener) (ν := S01.vectorWiener)).lintegral_comp hE
  have h2 := mul_meas_ge_le_lintegral₀ (μ := twoLaw) (hE.comp measurable_fst).aemeasurable (ENNReal.ofReal (Real.exp (-m)))
  have h3 : ENNReal.ofReal (Real.exp m) * ENNReal.ofReal (Real.exp (-m)) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; simp
  calc twoLaw {w : Two | ENNReal.ofReal (Real.exp (-m)) ≤ E (j + k) w.1}
      = ENNReal.ofReal (Real.exp m) * (ENNReal.ofReal (Real.exp (-m)) *
          twoLaw {w : Two | ENNReal.ofReal (Real.exp (-m)) ≤ E (j + k) w.1}) := by rw [← mul_assoc, h3, one_mul]
    _ ≤ ENNReal.ofReal (Real.exp m) * ∫⁻ b, E (j + k) b ∂S01.vectorWiener := by
        rw [← h1]; exact mul_le_mul_right h2 _
    _ ≤ g (j + k) := by
        refine mul_le_mul_right ((hC a ha (j + k)).trans (ENNReal.ofReal_le_ofReal ?_)) _
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

/-- The time up to which the drift `a` is not felt. -/
def tm (a : ℝ) : ℕ := ⌊1 / √a⌋₊

theorem mul_tm {a t : ℝ} (ha : 0 < a) (ht : t ≤ tm a) : a * t ≤ √a := by
  have h0 : 0 < √a := Real.sqrt_pos.2 ha
  have h1 : t ≤ 1 / √a := ht.trans (Nat.floor_le (by positivity))
  calc a * t ≤ a * (1 / √a) := mul_le_mul_of_nonneg_left h1 ha.le
    _ = √a := by rw [mul_one_div, Real.div_sqrt]

theorem tendsto_tm : Tendsto tm (𝓝[>] (0 : ℝ)) atTop := by
  have h1 : Tendsto (fun a : ℝ => √a) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (Real.continuous_sqrt.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa using this
    · filter_upwards [self_mem_nhdsWithin] with a ha using Real.sqrt_pos.2 ha
  have h2 := tendsto_nat_floor_atTop.comp (tendsto_inv_nhdsGT_zero.comp h1)
  refine h2.congr fun a => ?_
  simp [tm]

theorem tendsto_late (m : ℝ) : Tendsto (fun a => twoLaw (late a m (tm a))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨f, h1, h2⟩ := late_le m
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (h1.comp tendsto_tm) (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with a ha
  exact h2 a ⟨ha.1.le, ha.2.le⟩ _

/-! ### Convergence of the last times -/

theorem mono_last {w : Two} (h : P616.Up w) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : lastTime w x ≤ lastTime w y :=
  le_csSup (h.bdd y) ⟨(h.mem hx).1, (h.mem hx).2.trans hxy⟩

theorem tendsto_endT {w : Two} (hw : P616.Up w) (hL : ∀ a t : ℝ, |dfc a w t - deficit w t| ≤ |a| * |t|) {M : ℝ} (hM : 0 < M)
    (hc : ContinuousAt (lastTime w) M) {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝[>] (0 : ℝ))) (hb : ∀ᶠ n in atTop, w ∉ late (a n) M (tm (a n))) :
    Tendsto (fun n => endT (a n) w M) atTop (𝓝 (lastTime w M)) := by
  have hs : Tendsto (fun n => √(a n)) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp (ha.mono_right nhdsWithin_le_nhds)
    rwa [Real.sqrt_zero] at this
  have h1 : Tendsto (fun n => lastTime w (M - √(a n))) atTop (𝓝 (lastTime w M)) :=
    hc.tendsto.comp (by simpa using hs.const_sub M)
  have h2 : Tendsto (fun n => lastTime w (M + √(a n))) atTop (𝓝 (lastTime w M)) :=
    hc.tendsto.comp (by simpa using hs.const_add M)
  have hK : Tendsto (fun n => (tm (a n) : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp (tendsto_tm.comp ha)
  have hp : ∀ᶠ n in atTop, 0 < a n := ha.eventually self_mem_nhdsWithin
  have key : ∀ n, 0 < a n → w ∉ late (a n) M (tm (a n)) → ∀ t : ℝ, 0 ≤ t → dfc (a n) w t ≤ M → t ≤ tm (a n) :=
    fun n _ hn t _ hm => not_lt.1 fun hl => hn ⟨t, hl.le, hm⟩
  have near : ∀ n, 0 < a n → ∀ t : ℝ, 0 ≤ t → t ≤ tm (a n) → |dfc (a n) w t - deficit w t| ≤ √(a n) := fun n hn t h0 ht => by
    refine (hL (a n) t).trans ?_
    rw [abs_of_pos hn, abs_of_nonneg h0]
    exact mul_tm hn ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 ?_ ?_
  · filter_upwards [hp, hb, hK.eventually_ge_atTop (lastTime w M), hs.eventually (gt_mem_nhds hM)] with n hn hl hk hr
    have hm := hw.mem (sub_nonneg.2 hr.le)
    have h3 : lastTime w (M - √(a n)) ≤ tm (a n) :=
      (mono_last hw (sub_nonneg.2 hr.le) (sub_le_self _ (Real.sqrt_nonneg _))).trans hk
    refine le_csSup ⟨tm (a n), fun t ht => key n hn hl t ht.1 ht.2⟩ ⟨hm.1, ?_⟩
    linarith [(abs_le.1 (near n hn _ hm.1 h3)).2, hm.2]
  · filter_upwards [hp, hb] with n hn hl
    have h0 : dfc (a n) w 0 ≤ M := by
      have := hL (a n) 0
      rw [hw.2.1, abs_zero, mul_zero, sub_zero] at this
      linarith [(abs_le.1 this).2]
    refine csSup_le ⟨0, le_rfl, h0⟩ fun t ht => le_csSup (hw.bdd _) ⟨ht.1, ?_⟩
    linarith [(abs_le.1 (near n hn t ht.1 (key n hn hl t ht.1 ht.2))).1, ht.2]

/-! ### Almost every height is a point of continuity -/

theorem contAt_of {w : Two} (hw : P616.Up w) {M : ℝ} (hM : 0 < M)
    (h : Tendsto (fun n : ℕ => lastTime w (M + 1 / ((n : ℝ) + 1)) - lastTime w (M - 1 / ((n : ℝ) + 1))) atTop (𝓝 0)) :
    ContinuousAt (lastTime w) M := by
  refine Metric.continuousAt_iff.2 fun ε hε => ?_
  obtain ⟨n, h1, h2⟩ := ((h.eventually (gt_mem_nhds hε)).and
    (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hM))).exists
  have hd : 0 < 1 / ((n : ℝ) + 1) := by positivity
  refine ⟨_, hd, fun {x} hx => ?_⟩
  rw [Real.dist_eq, abs_lt] at hx
  have a1 := mono_last hw (sub_nonneg.2 h2.le) (show M - 1 / ((n : ℝ) + 1) ≤ x by linarith)
  have a2 := mono_last hw (show 0 ≤ x by linarith) (show x ≤ M + 1 / ((n : ℝ) + 1) by linarith)
  have a3 := mono_last hw (sub_nonneg.2 h2.le) (show M - 1 / ((n : ℝ) + 1) ≤ M by linarith)
  have a4 := mono_last hw hM.le (show M ≤ M + 1 / ((n : ℝ) + 1) by linarith)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

theorem ae_cont {w : Two} (hw : P616.Up w) : ∀ᵐ M ∂volume.restrict (Ioi (0 : ℝ)), ContinuousAt (lastTime w) M := by
  have hm : Monotone fun M => lastTime w (max M 0) := fun x y h => mono_last hw (le_max_right _ _) (max_le_max_right 0 h)
  have h1 := (hm.countable_not_continuousAt.ae_notMem volume)
  filter_upwards [ae_restrict_of_ae h1, ae_restrict_mem measurableSet_Ioi] with M h2 h3
  refine (not_not.1 h2 : ContinuousAt _ M).congr ?_
  filter_upwards [lt_mem_nhds h3] with x hx
  rw [max_eq_left (le_of_lt hx)]

theorem ae_height : ∀ᵐ M ∂volume.restrict (Ioi (0 : ℝ)), ∀ᵐ w ∂twoLaw, ContinuousAt (lastTime w) M := by
  let S : Set (Two × ℝ) := {p | Tendsto (fun n : ℕ => lastTime p.1 (p.2 + 1 / ((n : ℝ) + 1)) - lastTime p.1 (p.2 - 1 / ((n : ℝ) + 1)))
    atTop (𝓝 0)}
  have hS : MeasurableSet S := measurableSet_tendsto (𝓝 0) fun n =>
    (P605.measurable_lastTime.comp (measurable_fst.prodMk (measurable_snd.add_const _))).sub
      (P605.measurable_lastTime.comp (measurable_fst.prodMk (measurable_snd.sub_const _)))
  have hup : ∀ᵐ w ∂twoLaw, P616.Up w := P616.ae_up
  have h1 : ∀ᵐ w ∂twoLaw, ∀ᵐ M ∂volume.restrict (Ioi (0 : ℝ)), (w, M) ∈ S := by
    filter_upwards [hup] with w hw
    filter_upwards [ae_cont hw] with M hM
    have h0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have a1 := hM.tendsto.comp (show Tendsto (fun n : ℕ => M + 1 / ((n : ℝ) + 1)) atTop (𝓝 M) by simpa using h0.const_add M)
    have a2 := hM.tendsto.comp (show Tendsto (fun n : ℕ => M - 1 / ((n : ℝ) + 1)) atTop (𝓝 M) by simpa using h0.const_sub M)
    have a3 := a1.sub a2
    rw [sub_self] at a3
    exact a3
  have h2 := (Measure.ae_ae_comm (p := fun w M => (w, M) ∈ S) hS).1 h1
  filter_upwards [h2, ae_restrict_mem measurableSet_Ioi] with M h3 h4
  filter_upwards [h3, hup] with w h5 h6
  exact contAt_of h6 h4 h5

end CriticalFK.P849
