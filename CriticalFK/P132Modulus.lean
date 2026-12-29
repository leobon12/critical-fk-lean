import CriticalFK.P131Data
import CriticalFK.P98Tilt
import Mathlib.Topology.MetricSpace.ThickenedIndicator

/-! P132: the boundary length of the disk has no concentration, uniformly near the critical value and over ALL perimeters.
At perimeter one this is weak convergence tested with finitely many bumps; the other perimeters are multiples. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal BoundedContinuousFunction
namespace CriticalFK.P132
open CriticalFK.S04 CriticalFK.S06 CriticalFK.P131

variable {r : ℝ}

theorem compact_circle : IsCompact boundaryCircle := by
  have : boundaryCircle = Metric.sphere (0 : ℂ) 1 := by ext z; simp [boundaryCircle]
  rw [this]; exact isCompact_sphere _ _

/-- One diffuse measure. -/
theorem diffuse_modulus (m : Measure ℂ) [IsFiniteMeasure m] (h : ∀ z, m {z} = 0) {e : ℝ≥0∞} (he : 0 < e) :
    ∃ r > 0, ∀ x ∈ boundaryCircle, m (Metric.closedBall x r) < e := by
  have key : ∀ x : ℂ, ∃ ρ > 0, m (Metric.closedBall x ρ) < e := fun x => by
    have h1 : Tendsto (fun ρ => m (Metric.cthickening ρ {x})) (𝓝 0) (𝓝 (m (closure {x}))) :=
      tendsto_measure_cthickening ⟨1, one_pos, measure_ne_top _ _⟩
    rw [closure_singleton, h x] at h1
    obtain ⟨ρ, h2, h3⟩ := ((h1.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds he) |>.and self_mem_nhdsWithin : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), _).exists
    refine ⟨ρ, h3, ?_⟩
    rwa [Metric.cthickening_singleton x (le_of_lt h3)] at h2
  choose ρ hρ hm using key
  obtain ⟨δ, hδ, hc⟩ := lebesgue_number_lemma_of_metric (c := fun x : ℂ => Metric.ball x (ρ x)) compact_circle
    (fun _ => Metric.isOpen_ball) (fun x _ => mem_iUnion.2 ⟨x, Metric.mem_ball_self (hρ x)⟩)
  refine ⟨δ / 2, half_pos hδ, fun x hx => ?_⟩
  obtain ⟨y, hy⟩ := hc x hx
  exact (measure_mono ((Metric.closedBall_subset_ball (half_lt_self hδ)).trans (hy.trans Metric.ball_subset_closedBall))).trans_lt (hm y)

def bump (hr : 0 < r) (y : ℂ) : ℂ →ᵇ ℝ≥0 := thickenedIndicator hr (Metric.closedBall y (2 * r))

theorem ball_le_bump (hr : 0 < r) (m : FiniteMeasure ℂ) {x y : ℂ} (h : dist x y < r) :
    (m : Measure ℂ) (Metric.closedBall x r) ≤ m.testAgainstNN (bump hr y) := by
  rw [FiniteMeasure.testAgainstNN_coe_eq, ← lintegral_indicator_one Metric.isClosed_closedBall.measurableSet]
  refine lintegral_mono fun z => ?_
  by_cases hz : z ∈ Metric.closedBall x r
  · have hz' : z ∈ Metric.closedBall y (2 * r) := by
      rw [Metric.mem_closedBall] at hz ⊢; linarith [dist_triangle z x y]
    rw [indicator_of_mem hz, bump, thickenedIndicator_one hr _ hz']; simp
  · rw [indicator_of_notMem hz]; exact bot_le

theorem bump_le_ball (hr : 0 < r) (m : FiniteMeasure ℂ) (y : ℂ) :
    (m.testAgainstNN (bump hr y) : ℝ≥0∞) ≤ (m : Measure ℂ) (Metric.closedBall y (3 * r)) := by
  rw [FiniteMeasure.testAgainstNN_coe_eq, ← lintegral_indicator_one Metric.isClosed_closedBall.measurableSet]
  refine lintegral_mono fun z => ?_
  by_cases hz : z ∈ Metric.closedBall y (3 * r)
  · rw [indicator_of_mem hz]
    show ((bump hr y z : ℝ≥0) : ℝ≥0∞) ≤ 1
    exact_mod_cast (thickenedIndicator_le_one hr (Metric.closedBall y (2 * r)) z : bump hr y z ≤ 1)
  · have : z ∉ Metric.thickening r (Metric.closedBall y (2 * r)) := fun h => hz (by
      obtain ⟨w, h1, h2⟩ := Metric.mem_thickening_iff.1 h
      rw [Metric.mem_closedBall] at h1 ⊢; linarith [dist_triangle z w y])
    rw [bump, thickenedIndicator_zero hr _ this]; exact bot_le

/-- The largest of finitely many bumps. -/
def top (F : Finset ℂ) (hr : 0 < r) (m : FiniteMeasure ℂ) : ℝ≥0 := F.sup fun y => m.testAgainstNN (bump hr y)

theorem continuous_top (F : Finset ℂ) (hr : 0 < r) : Continuous (top F hr) := by
  classical
  unfold top
  induction F using Finset.induction with
  | empty => simp only [Finset.sup_empty]; exact continuous_const
  | insert a F _ ih => simp only [Finset.sup_insert]; exact (FiniteMeasure.continuous_testAgainstNN_eval _).sup ih

theorem measurable_test (f : ℂ →ᵇ ℝ≥0) : Measurable fun m : FiniteMeasure ℂ => m.testAgainstNN f :=
  ((Measure.measurable_lintegral f.continuous.measurable.coe_nnreal_ennreal).comp measurable_subtype_coe).ennreal_toNNReal

theorem measurable_top (F : Finset ℂ) (hr : 0 < r) : Measurable (top F hr) := by
  classical
  unfold top
  induction F using Finset.induction with
  | empty => simp only [Finset.sup_empty]; exact measurable_const
  | insert a F _ ih => simp only [Finset.sup_insert]; exact (measurable_test _).sup ih

theorem top_smul (F : Finset ℂ) (hr : 0 < r) (c : ℝ≥0) (m : FiniteMeasure ℂ) : top F hr (c • m) = c * top F hr m := by
  unfold top
  simp only [FiniteMeasure.smul_testAgainstNN_apply, smul_eq_mul]
  rw [NNReal.mul_finset_sup]

/-- The cut-off of this observable. -/
def obs (F : Finset ℂ) (hr : 0 < r) (δ : ℝ) : DiskState →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun d => max 0 (min 1 (2 / δ * (top F hr d.2.2 : ℝ) - 1)))
    (continuous_const.max (continuous_const.min
      ((continuous_const.mul (NNReal.continuous_coe.comp ((continuous_top F hr).comp (continuous_snd.comp continuous_snd)))).sub continuous_const)))
    1 fun d => by
      rw [Real.norm_of_nonneg (le_max_left _ _)]
      exact max_le zero_le_one (min_le_left _ _)

theorem obs_apply (F : Finset ℂ) (hr : 0 < r) (δ : ℝ) (d : DiskState) :
    obs F hr δ d = max 0 (min 1 (2 / δ * (top F hr d.2.2 : ℝ) - 1)) := rfl

theorem measurable_obs (F : Finset ℂ) (hr : 0 < r) (δ : ℝ) : Measurable (obs F hr δ) := by
  have : (obs F hr δ : DiskState → ℝ) = fun d => max 0 (min 1 (2 / δ * (top F hr d.2.2 : ℝ) - 1)) := rfl
  rw [this]
  exact measurable_const.max (measurable_const.min
    (((((measurable_top F hr).comp measurable_snd.snd).coe_nnreal_real).const_mul _).sub_const _))

theorem obs_le (F : Finset ℂ) (hr : 0 < r) (δ : ℝ) (d : DiskState) : ‖obs F hr δ d‖ ≤ 1 := by
  rw [obs_apply, Real.norm_of_nonneg (le_max_left _ _)]; exact max_le zero_le_one (min_le_left _ _)

theorem net (n : ℕ) : ∃ F : Finset ℂ, (F : Set ℂ) ⊆ boundaryCircle ∧ boundaryCircle ⊆ ⋃ y ∈ F, Metric.ball y (1 / ((n : ℝ) + 1)) := by
  obtain ⟨t, h1, h2, h3⟩ := compact_circle.finite_cover_balls (e := 1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  exact ⟨h2.toFinset, by simpa using h1, by simpa using h3⟩

def netF (n : ℕ) : Finset ℂ := (net n).choose

/-- Perimeter one, critical value included. -/
theorem modulus_one (h1 : S04.L4_4_joint) (h2 : S04.L4_4_limit) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∃ n : ℕ, ∃ g ∈ Ico (Real.sqrt (8 / 3)) (2 : ℝ), ∀ γ ∈ Ioc g (2 : ℝ),
      diskLaw γ 1 {d | (δ : ℝ) ≤ top (netF n) (Nat.one_div_pos_of_nat (n := n)) d.2.2} < ENNReal.ofReal η := by
  let Φ : ℕ → DiskState →ᵇ ℝ := fun n => obs (netF n) (Nat.one_div_pos_of_nat (α := ℝ) (n := n)) δ
  have p2 := ((h1 1 one_pos).1 2 (Or.inr rfl)).2
  have lim : Tendsto (fun n => ∫ d, Φ n d ∂diskLaw 2 1) atTop (𝓝 (∫ _, (0 : ℝ) ∂diskLaw 2 1)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun n => (measurable_obs _ _ _).aestronglyMeasurable)
      (integrable_const _) (fun n => Eventually.of_forall fun d => obs_le _ _ _ _) ?_
    have hc : ∀ᵐ d ∂diskLaw 2 1, _ := (h2 1 one_pos).2.1
    filter_upwards [hc] with d hd
    obtain ⟨r, hr, hm⟩ := diffuse_modulus (d.2.2 : Measure ℂ) hd.1.2.2.1 (e := ENNReal.ofReal (δ / 2)) (ENNReal.ofReal_pos.2 (half_pos hδ))
    have h3 : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < r / 3 := tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds (by positivity))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h3] with n hn
    have ht : (top (netF n) (Nat.one_div_pos_of_nat (α := ℝ) (n := n)) d.2.2 : ℝ) ≤ δ / 2 := by
      have : top (netF n) (Nat.one_div_pos_of_nat (α := ℝ) (n := n)) d.2.2 ≤ (δ / 2).toNNReal := by
        refine Finset.sup_le fun y hy => ?_
        rw [← ENNReal.coe_le_coe]
        refine (bump_le_ball _ _ y).trans (le_trans (measure_mono (Metric.closedBall_subset_closedBall (by linarith))) (hm y ((net n).choose_spec.1 hy)).le)
      calc _ ≤ ((δ / 2).toNNReal : ℝ) := NNReal.coe_le_coe.2 this
        _ = _ := Real.coe_toNNReal _ (half_pos hδ).le
    show 0 = max 0 (min 1 _)
    refine (max_eq_left ((min_le_right _ _).trans ?_)).symm
    have : 2 / δ * (top (netF n) (Nat.one_div_pos_of_nat (α := ℝ) (n := n)) d.2.2 : ℝ) ≤ 2 / δ * (δ / 2) := mul_le_mul_of_nonneg_left ht (by positivity)
    rw [show 2 / δ * (δ / 2) = 1 by field_simp] at this
    linarith
  rw [integral_zero] at lim
  obtain ⟨n, hn⟩ := (lim.eventually (gt_mem_nhds hη)).exists
  have mark : ∀ γ : ℝ, IsProbabilityMeasure (diskLaw γ 1) → ∫ d, Φ n d ∂diskLaw γ 1 < η →
      diskLaw γ 1 {d | (δ : ℝ) ≤ top (netF n) (Nat.one_div_pos_of_nat (n := n)) d.2.2} < ENNReal.ofReal η := fun γ hp h => by
    have h3 := mul_meas_ge_le_integral_of_nonneg (μ := diskLaw γ 1) (f := Φ n) (Eventually.of_forall fun d => le_max_left _ _)
      (Integrable.of_bound (measurable_obs _ _ _).aestronglyMeasurable 1 (Eventually.of_forall fun d => obs_le _ _ _ _)) 1
    rw [one_mul] at h3
    refine lt_of_le_of_lt (measure_mono fun d (hd : δ ≤ _) => ?_) ((ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ {d | (1 : ℝ) ≤ Φ n d})).2 (h3.trans_lt h))
    show (1 : ℝ) ≤ max 0 (min 1 (2 / δ * (top (netF n) (Nat.one_div_pos_of_nat (α := ℝ) (n := n)) d.2.2 : ℝ) - 1))
    refine le_max_of_le_right (le_min le_rfl ?_)
    have : 2 / δ * δ ≤ 2 / δ * (top (netF n) (Nat.one_div_pos_of_nat (α := ℝ) (n := n)) d.2.2 : ℝ) := mul_le_mul_of_nonneg_left hd (by positivity)
    rw [div_mul_cancel₀ _ hδ.ne'] at this
    linarith
  have h83 : Real.sqrt (8 / 3) < 2 := by rw [Real.sqrt_lt' two_pos]; norm_num
  have ev : ∀ᶠ γ in 𝓝[<] (2 : ℝ), ∫ d, Φ n d ∂diskLaw γ 1 < η := ((h1 1 one_pos).2 (Φ n)).eventually (gt_mem_nhds hn)
  obtain ⟨g, hg, hg'⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' h83).1 ev
  refine ⟨n, max g (Real.sqrt (8 / 3)), ⟨le_max_right _ _, max_lt hg h83⟩, fun γ hγ => ?_⟩
  rcases hγ.2.lt_or_eq with h | rfl
  · exact mark γ (((h1 1 one_pos).1 γ (Or.inl ⟨(le_max_right _ _).trans_lt hγ.1, h⟩)).2) (hg' ⟨(le_max_left _ _).trans_lt hγ.1, h⟩)
  · exact mark 2 p2 hn

/-- The length measure at perimeter `s` is a multiple of the one at perimeter one. -/
theorem state_scale {γ s : ℝ} (D : Data γ 1) (hs : 0 < s) : ∀ᵐ ω ∂shapeLaw γ,
    (diskState γ (S04.diskField γ s ω)).2.2 = s.toNNReal • (diskState γ (S04.diskField γ 1 ω)).2.2 := by
  filter_upwards [ae_of_ae_map D.meas.aemeasurable D.circle] with ω h
  have hne : ((diskState γ (S04.diskField γ 1 ω)).2.2 : Measure ℂ) univ ≠ 0 := by rw [h.2.1]; simp
  rw [shift_eq hne hs one_pos, Real.log_one, sub_zero]
  have hb : 0 < boundaryScale γ := by
    by_contra hb
    obtain ⟨-, e⟩ := finiteVersion_pos hne
    have h3 : ((stripLength γ (S04.diskField γ 1 ω)).map compactify) univ ≠ 0 := by rw [← e]; exact hne
    rw [len_univ, ENNReal.ofReal_of_nonpos (not_lt.1 hb), zero_mul] at h3; exact h3 rfl
  have e : ∀ h : StripField, (diskState γ h).2.2 = (boundaryScale γ).toNNReal • P99.lenOf γ h := fun h => by
    show finiteVersion ((ENNReal.ofReal (boundaryScale γ) • stripLengthInitial γ h).map compactify) = _
    rw [Measure.map_smul _ P91.measurable_compactify.aemeasurable, P99.finiteVersion_smul hb]; rfl
  have ee : Real.exp (γ / 2 * (2 / γ * Real.log s)) = s := by
    rw [← mul_assoc, show γ / 2 * (2 / γ) = 1 by have := D.pos.ne'; field_simp, one_mul, Real.exp_log hs]
  rw [e, e, P98.lenOf_shift_all, ee, smul_comm]

/-- **No concentration of the length, for all perimeters.** -/
theorem modulus (h1 : S04.L4_4_joint) (h2 : S04.L4_4_limit) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∃ r > 0, ∃ g ∈ Ico (Real.sqrt (8 / 3)) (2 : ℝ), ∀ γ ∈ Ioc g (2 : ℝ), ∀ s > 0, ∃ S : Set DiskState, MeasurableSet S ∧
      diskLaw γ s S < ENNReal.ofReal η ∧ ∀ d ∉ S, (d.2.2 : Measure ℂ) univ = ENNReal.ofReal s →
        ∀ x ∈ boundaryCircle, (d.2.2 : Measure ℂ) (Metric.closedBall x r) ≤ ENNReal.ofReal δ * (d.2.2 : Measure ℂ) univ := by
  obtain ⟨n, g, hg, h⟩ := modulus_one h1 h2 hδ hη
  have hr : (0 : ℝ) < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
  refine ⟨_, hr, g, hg, fun γ hγ s hs => ⟨{d | δ * s ≤ (top (netF n) hr d.2.2 : ℝ)}, ?_, ?_, fun d hd hm x hx => ?_⟩⟩
  · exact measurableSet_le measurable_const ((measurable_top _ _).comp measurable_snd.snd).coe_nnreal_real
  · have hD : ∀ s > 0, Data γ s := fun s hs => data_of h1 h2 (hγ.2.lt_or_eq.imp (fun h => ⟨hg.1.trans_lt hγ.1, h⟩) id) hs
    have mS : ∀ c : ℝ, MeasurableSet {d : DiskState | c ≤ (top (netF n) hr d.2.2 : ℝ)} := fun c =>
      measurableSet_le measurable_const ((measurable_top _ _).comp measurable_snd.snd).coe_nnreal_real
    refine lt_of_le_of_lt (le_of_eq ?_) (h γ hγ)
    rw [diskLaw, diskLaw, Measure.map_apply (hD s hs).meas (mS _), Measure.map_apply (hD 1 one_pos).meas (mS _)]
    refine measure_congr ?_
    filter_upwards [state_scale (hD 1 one_pos) hs] with ω hω
    refine propext ?_
    show δ * s ≤ (top (netF n) hr (diskState γ (S04.diskField γ s ω)).2.2 : ℝ) ↔ δ ≤ (top (netF n) hr (diskState γ (S04.diskField γ 1 ω)).2.2 : ℝ)
    rw [hω, top_smul, NNReal.coe_mul, Real.coe_toNNReal _ hs.le, mul_comm δ]
    exact mul_le_mul_iff_of_pos_left hs
  · obtain ⟨y, hy, hxy⟩ : ∃ y ∈ netF n, dist x y < 1 / ((n : ℝ) + 1) := by
      obtain ⟨y, hy, h⟩ := mem_iUnion₂.1 ((net n).choose_spec.2 hx)
      exact ⟨y, hy, h⟩
    have h3 : (top (netF n) hr d.2.2 : ℝ) < δ * s := not_le.1 hd
    refine (ball_le_bump hr d.2.2 hxy).trans ?_
    rw [hm, ← ENNReal.ofReal_mul hδ.le]
    refine le_trans (ENNReal.coe_le_coe.2 (Finset.le_sup (f := fun y => d.2.2.testAgainstNN (bump hr y)) hy)) ?_
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal h3.le

end CriticalFK.P132
