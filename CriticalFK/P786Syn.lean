import MoT.S03F3
import CriticalFK.P605Modes

/-! P786, part 1: one measurable synthesis map, defined on all families of paths, which sums the angular series on an explicit measurable set of
families; a first moment bound puts a random family into this set almost surely. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Real Classical
namespace CriticalFK.P786
open MoT.S03F1 MoT.S03F3 P605

abbrev Fam := ModeIndex → C(ℝ, ℝ)

/-- `h` is the sum of the angular series with the coefficients `a`. -/
def Rep {U : Window} (a : Fam) (h : Fld U) : Prop :=
  ∀ φ : Test U, HasSum (fun i : ModeIndex => cf (fun i : ModeIndex => i) φ i (a i)) (h φ)

def wt (i : ModeIndex) : ℝ := 1 / ((i.1 : ℝ) + 1) ^ 2
theorem wt_pos (i : ModeIndex) : 0 < wt i := by unfold wt; positivity

def disk (R : ℕ) (i : ModeIndex) (a : Fam) : ℝ≥0∞ :=
  ∫⁻ z in Metric.ball (0 : ℂ) R, ‖a i (Real.log ‖z‖)‖ₑ

theorem measurable_disk (R : ℕ) (i : ModeIndex) : Measurable (disk R i) := by
  have h : Measurable fun X : C(ℝ, ℝ) => ∫⁻ z in Metric.ball (0 : ℂ) R, ‖X (Real.log ‖z‖)‖ₑ :=
    measurable_norm_path.lintegral_prod_right'
  exact h.comp (measurable_pi_apply i)

def Good : Set Fam := {a | ∀ R : ℕ, ∑' i, ENNReal.ofReal (wt i) * disk R i a < ⊤}

theorem measurableSet_good : MeasurableSet Good := by
  have : Good = ⋂ R : ℕ, {a | ∑' i, ENNReal.ofReal (wt i) * disk R i a < ⊤} := by
    ext a; simp [Good]
  rw [this]
  exact MeasurableSet.iInter fun R => measurableSet_lt
    (Measurable.tsum fun i => (measurable_disk R i).const_mul _) measurable_const

theorem good_fine {a : Fam} (h : a ∈ Good) : Fine (fun i : ModeIndex => i.1) a := by
  intro R
  have ha := h R
  have hi : ∀ i, disk R i a ≠ ⊤ := fun i h => by
    have h1 : ENNReal.ofReal (wt i) * disk R i a ≠ ⊤ := ((ENNReal.le_tsum i).trans_lt ha).ne
    rw [h, ENNReal.mul_top (ENNReal.ofReal_pos.2 (wt_pos i)).ne'] at h1
    exact h1 rfl
  have hint : ∀ i, IntegrableOn (fun z : ℂ => a i (Real.log ‖z‖)) (Metric.ball 0 R) := fun i =>
    ⟨(measurable_path (a i)).aestronglyMeasurable, lt_top_iff_ne_top.2 (hi i)⟩
  refine ⟨hint, (ENNReal.summable_toReal ha.ne).congr fun i => ?_⟩
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (wt_pos i).le, disk,
    ← ofReal_integral_norm_eq_lintegral_enorm (hint i),
    ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _), wt, one_div, ← div_eq_inv_mul]
  rfl

theorem summable_wt : Summable wt := sys_plane.sum_fr

/-- A bound of the first moments, uniform in the mode and in the time. -/
theorem ae_good {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P] {F : Ω → Fam} (hF : Measurable F)
    {C : ℝ≥0∞} (hC : C ≠ ⊤) (h : ∀ i x, ∫⁻ ω, ‖F ω i x‖ₑ ∂P ≤ C) : ∀ᵐ ω ∂P, F ω ∈ Good := by
  refine ae_all_iff.2 fun R => ?_
  have mN : ∀ i, Measurable fun ω => disk R i (F ω) := fun i => (measurable_disk R i).comp hF
  have m2 : ∀ i, Measurable fun p : Ω × ℂ => ‖F p.1 i (Real.log ‖p.2‖)‖ₑ := fun i =>
    measurable_norm_path.comp (((measurable_pi_apply i).comp (hF.comp measurable_fst)).prodMk measurable_snd)
  have hb : ∀ i, ∫⁻ ω, disk R i (F ω) ∂P ≤ C * volume (Metric.ball (0 : ℂ) R) := fun i => by
    unfold disk
    rw [lintegral_lintegral_swap (m2 i).aemeasurable]
    calc _ ≤ ∫⁻ z in Metric.ball (0 : ℂ) R, C := lintegral_mono fun z => h i _
      _ = _ := by rw [lintegral_const, Measure.restrict_apply_univ]
  refine ae_lt_top (Measurable.tsum fun i => (mN i).const_mul _) ?_
  rw [lintegral_tsum fun i => ((mN i).const_mul _).aemeasurable]
  refine ne_top_of_le_ne_top (b := ∑' i, ENNReal.ofReal (wt i) * (C * volume (Metric.ball (0 : ℂ) R)))
    ?_ (ENNReal.tsum_le_tsum fun i => ?_)
  · rw [ENNReal.tsum_mul_right]
    exact ENNReal.mul_ne_top summable_wt.tsum_ofReal_ne_top (ENNReal.mul_ne_top hC measure_ball_lt_top.ne)
  · rw [lintegral_const_mul _ (mN i)]
    gcongr
    exact hb i

/-- **The synthesis map.** -/
theorem exists_synth : ∃ T : Fam → PlaneField, Measurable T ∧ ∀ a ∈ Good, Rep a (T a) := by
  have hex : ∀ a ∈ Good, ∃ T : PlaneField, ∀ φ : PlaneTest, T φ = ∑' i, cf (fun i : ModeIndex => i) φ i (a i) := by
    intro a ha
    refine dist_of_lim (g := fun s => ∑ i ∈ s, regular ⊤ fun z => a i (Real.log ‖z‖) * ang i z.arg) fun φ => ?_
    refine (cf_summable (e := fun i : ModeIndex => i) (good_fine ha) φ).hasSum.congr fun s => ?_
    rw [fld_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Lib.N25_2.regular_apply ((loc_mode (e := fun i : ModeIndex => i) (good_fine ha) i).locallyIntegrableOn _)]
    simp only [cf, mul_assoc]
  choose! T hT using hex
  refine ⟨Good.indicator T, Lib.N2_3R.measurable_fld_iff.2 fun φ => ?_, fun a ha φ => ?_⟩
  · obtain ⟨M, R, hR⟩ := test_bdf φ
    refine measurable_of_tendsto_metrizable' (atTop : Filter (Finset ModeIndex))
      (f := fun s a => Good.indicator (fun a => ∑ i ∈ s, cf (fun i : ModeIndex => i) φ i (a i)) a) (fun s => ?_) ?_
    · exact (Finset.measurable_sum s fun i _ => (measurable_cf hR i).comp (measurable_pi_apply i)).indicator measurableSet_good
    · refine tendsto_pi_nhds.2 fun a => ?_
      by_cases ha : a ∈ Good
      · simp only [indicator_of_mem ha, hT a ha]
        exact (cf_summable (good_fine ha) φ).hasSum
      · simp only [indicator_of_notMem ha]; exact tendsto_const_nhds
  · rw [indicator_of_mem ha, hT a ha]
    exact (cf_summable (good_fine ha) φ).hasSum

/-! ## Moments of the modes -/

theorem mode_moment (i : ModeIndex) (x : ℝ) : ∫⁻ a, ‖a i x‖ₑ ∂P605.modeLaw ≤ 1 := by
  have H := gpath_mode (zero_le_one (α := ℝ)) i.1.succ_pos
  have mp : MeasurePreserving (fun a : Fam => a i) P605.modeLaw (S03F3.modeLaw 1 (i.1 + 1)) :=
    fam_eval (v := 1) (fr := fun i : ModeIndex => i.1) i
  have e := lintegral_map (μ := P605.modeLaw) (f := fun X : C(ℝ, ℝ) => ‖X x‖ₑ) (measurable_coord x).enorm (measurable_pi_apply i)
  rw [mp.map_eq] at e
  rw [← e, ← ofReal_integral_norm_eq_lintegral_enorm ((H.memLp _).integrable one_le_two), ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ((H.abs_coord_le _).trans (Real.sqrt_le_one.2 ?_))
  unfold covO
  rw [sub_self, abs_zero, mul_zero, neg_zero, Real.exp_zero, mul_one]
  exact div_le_one_of_le₀ (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) i.1]) (by positivity)

theorem fold_moment (i : ModeIndex) (x : ℝ) : ∫⁻ a : Fam, ‖foldMode (a i) x‖ₑ ∂P605.modeLaw ≤ 2 := by
  have h : ∀ a : Fam, ‖foldMode (a i) x‖ₑ ≤ ‖a i x‖ₑ + ‖a i (-x)‖ₑ := fun a => by
    refine le_trans ?_ (enorm_add_le _ _)
    rw [← ofReal_norm, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    show ‖(a i x + a i (-x)) / √2‖ ≤ _
    rw [norm_div, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact div_le_self (norm_nonneg _) (Real.one_le_sqrt.2 one_le_two)
  have m : Measurable fun a : Fam => ‖a i x‖ₑ := ((measurable_coord x).comp (measurable_pi_apply i)).enorm
  calc _ ≤ ∫⁻ a : Fam, ‖a i x‖ₑ + ‖a i (-x)‖ₑ ∂P605.modeLaw := lintegral_mono h
    _ = _ := lintegral_add_left m _
    _ ≤ 1 + 1 := add_le_add (mode_moment i x) (mode_moment i (-x))
    _ = 2 := one_add_one_eq_two

instance : IsProbabilityMeasure P605.modeLaw := by unfold P605.modeLaw; infer_instance

end CriticalFK.P786
