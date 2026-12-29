import CriticalFK.P1236Tests
import CriticalFK.P1156Plan
import CriticalFK.P1187Gauss
import CriticalFK.P1072Records
import CriticalFK.P1130
import IGBlueprint.Lib.N25_4FinSel

/-! P1236: the joined record knows the integer shift on the cell event. The
residuals of tests with small Green variance tend to zero almost surely. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1236
open S10 P801 P1072
open P25 (CondGauss)

/-- A variable is Gaussian given everything, with variance zero. -/
theorem condGauss_self {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X) :
    CondGauss mΩ P X X fun _ => 0 where
  le := le_rfl
  meanM := hX
  varM := measurable_const
  var0 _ := le_rfl
  char t := by
    simp only [sub_self, mul_zero, Complex.ofReal_zero, Complex.exp_zero, Real.exp_zero,
      Complex.ofReal_one]
    rw [condExp_const le_rfl]

/-- Residuals of a full record, for tests whose variances in `O` are summable,
tend to zero where the recorded window lies in `O`. -/
theorem residual_tendsto {Ω : Type} {𝒢 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {U O : Window}
    (hU : Bornology.IsBounded (points U)) (hO : O ≤ U) {A : Set Ω} {h g : Ω → Fld U}
    {W : Ω → Window} (hr : FullRecordOn 𝒢 P U A h g W) (φ : ℕ → Test U)
    (hφ : ∀ n, greenCov (points O) (φ n) (φ n) ≤ ((1 / 2 : ℝ) ^ n) ^ 2) :
    ∀ᵐ ω ∂P, ω ∈ A → W ω ≤ O →
      Tendsto (fun n => h ω (φ n) - g ω (φ n)) atTop (𝓝 0) := by
  set E : Set Ω := A ∩ {ω | W ω ≤ O} with hE
  have hEm : MeasurableSet[𝒢] E := hr.success.inter
    (@P201.meas_wle Ω 𝒢 _ _ hr.om (@measurable_const _ _ _ 𝒢 _))
  have hhm : ∀ n, Measurable fun ω => h ω (φ n) := fun n =>
    (LQGMetric.measurable_distOn_apply _).comp hr.hm
  have hgm : ∀ n, Measurable[𝒢] fun ω => g ω (φ n) := fun n =>
    (LQGMetric.measurable_distOn_apply _).comp hr.gm
  have hvm : ∀ n, Measurable[𝒢] fun ω => greenCov (points (W ω)) (φ n) (φ n) := fun n =>
    (Lib.N25_4Fin.measurable_gc _).comp hr.om
  have hv0 : ∀ n, ∀ᵐ ω ∂P, ω ∈ A → 0 ≤ greenCov (points (W ω)) (φ n) (φ n) := fun n => by
    filter_upwards [hr.sub] with ω hs hω
    exact P201.gv_nonneg hU (hs hω) (φ n)
  have key : ∀ n, ∫⁻ ω, E.indicator
      (fun ω => ENNReal.ofReal |h ω (φ n) - g ω (φ n)|) ω ∂P ≤
        ENNReal.ofReal (4 * (1 / 2 : ℝ) ^ n) := by
    intro n
    have hs := P1131.scalarLaw_of_record (LQGMetric.zbAdmissible_of_isBounded hU) hr subset_rfl
      (φ n) (q := fun ω => greenCov (points (W ω)) (φ n) (φ n)) (ae_of_all _ fun _ _ => rfl)
    have h2 := P1187.condGauss_of_scalar hr.le hr.success (hhm n) (hgm n) (hvm n) (hv0 n) hs
    have hXm : Measurable (A.indicator fun ω => h ω (φ n)) :=
      (hhm n).indicator (hr.le _ hr.success)
    have h3 := P1187.w_abs hXm hXm h2 (condGauss_self hXm) (ae_of_all P fun _ _ => rfl)
      hr.le (W := fun _ => 1) measurable_const (hr.le _ hEm)
      (show (0 : ℝ) < (1 / 2) ^ n by positivity) (ae_of_all _ fun ω hω => ?_)
    · simp only [one_mul, lintegral_const, measure_univ, mul_one] at h3
      refine le_trans (le_of_eq (lintegral_congr fun ω => ?_)) h3
      by_cases hω : ω ∈ E
      · simp only [indicator_of_mem hω, indicator_of_mem hω.1]
      · simp only [indicator_of_notMem hω]
    · rw [sub_zero, indicator_of_mem hω.1]
      exact max_le ((P201.gv_mono hU hω.2 hO (φ n)).trans (hφ n)) (sq_nonneg _)
  have hm : ∀ n, Measurable (E.indicator fun ω => ENNReal.ofReal |h ω (φ n) - g ω (φ n)|) :=
    fun n => Measurable.indicator (ENNReal.measurable_ofReal.comp
      (measurable_norm.comp ((hhm n).sub ((hgm n).mono hr.le le_rfl)))) (hr.le _ hEm)
  have hfin : ∫⁻ ω, ∑' n, E.indicator
      (fun ω => ENNReal.ofReal |h ω (φ n) - g ω (φ n)|) ω ∂P ≠ ⊤ := by
    rw [lintegral_tsum fun n => (hm n).aemeasurable]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum key)
    exact ((summable_geometric_of_lt_one (by norm_num) (by norm_num :
      (1 / 2 : ℝ) < 1)).mul_left 4).tsum_ofReal_ne_top
  filter_upwards [ae_lt_top (Measurable.tsum hm) hfin] with ω hω hA hW
  have h1 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne
  simp only [indicator_of_mem (show ω ∈ E from ⟨hA, hW⟩)] at h1
  have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
  simp only [Function.comp_def, ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_zero] at h2
  exact (tendsto_zero_iff_abs_tendsto_zero _).2 h2

theorem boundedDisk_nonempty {U : Window} (hU : S43.BoundedDisk U) : (points U).Nonempty := by
  obtain ⟨⟨f, hf⟩, -⟩ := hU
  have h0 : pt 0 ∈ disc := mem_image_of_mem pt (mem_ball_zero_iff.2 (by simp))
  obtain ⟨z, hz, -⟩ := hf.2.2.1.mapsTo h0
  exact ⟨z, hz⟩

/-- The assigned gap; `U6_1a` is not needed beyond the one-cell kernel. -/
theorem shiftRecorded_of (hk : P1156.CellKernel) : P1156.ShiftRecorded := by
  intro Ω 𝒢 𝒦 flags mΩ P U V O hU hV c d h k T R G hp s t
  have := hp.probability
  obtain ⟨g, hg, hgd⟩ := hk Ω P U hU c h T hp.left s
  obtain ⟨g', hg', hgd'⟩ := hk Ω P V hV d k R hp.right t
  by_cases hO : O ≤ U ∧ O ≤ V ∧ (points O).Nonempty
  swap
  · refine ⟨fun _ => 0, measurable_const, ?_⟩
    filter_upwards [hgd] with ω hd hω a
    exact absurd ⟨a.left_le, a.right_le,
      (boundedDisk_nonempty (hd hω.2.1).1).mono hω.2.2.2.1⟩ hO
  obtain ⟨hOU, hOV, hne⟩ := hO
  choose ψ hψ1 hψ using fun n : ℕ => small_test (hU.2.subset hOU) hne
    (show (0 : ℝ) < ((1 / 2 : ℝ) ^ n) ^ 2 by positivity)
  have eU : ∀ n, ⇑(asTest U (ψ n)) = ⇑(ψ n) := fun n =>
    Lib.N2_3.coe_asTest (ψ n) ((ψ n).tsupport_subset.trans hOU)
  have eV : ∀ n, ⇑(asTest V (ψ n)) = ⇑(ψ n) := fun n =>
    Lib.N2_3.coe_asTest (ψ n) ((ψ n).tsupport_subset.trans hOV)
  have r1 := residual_tendsto hU.2 hOU hg (fun n => asTest U (ψ n))
    fun n => by rw [eU]; exact (hψ n).le
  have r2 := residual_tendsto hV.2 hOV hg' (fun n => asTest V (ψ n))
    fun n => by rw [eV]; exact (hψ n).le
  have l1 : cellRecord U h T s ≤ jointCellRecord flags U V h k T R s t :=
    le_sup_of_le_left le_sup_right
  have l2 : cellRecord V k R t ≤ jointCellRecord flags U V h k T R s t := le_sup_right
  let Y : ℕ → Ω → ℝ := fun n ω => g' ω (asTest V (ψ n)) - g ω (asTest U (ψ n))
  have hY : ∀ n, Measurable[jointCellRecord flags U V h k T R s t] (Y n) := fun n =>
    (((LQGMetric.measurable_distOn_apply _).comp hg'.gm).mono l2 le_rfl).sub
      (((LQGMetric.measurable_distOn_apply _).comp hg.gm).mono l1 le_rfl)
  let S : ℤ → Set Ω := fun m => {ω | Tendsto (fun n => Y n ω) atTop (𝓝 ((m : ℝ) * commonPeriod))}
  have hS : ∀ m, MeasurableSet[jointCellRecord flags U V h k T R s t] (S m) := fun m =>
    @measurableSet_tendsto Ω ℝ ℕ (jointCellRecord flags U V h k T R s t) _ _ _ _ _ _ _ _ hY
  obtain ⟨N, hN, hr⟩ := @P1130.exists_integer_reading Ω
    (jointCellRecord flags U V h k T R s t) S hS
  refine ⟨N, hN, ?_⟩
  filter_upwards [r1, r2] with ω h1 h2 hω a
  have h3 := (h1 hω.2.1 hω.2.2.2.1).sub (h2 hω.2.2.1 hω.2.2.2.2)
  have hlim : ω ∈ S a.shift := by
    have h4 := h3.add_const ((a.shift : ℝ) * commonPeriod)
    rw [sub_zero, zero_add] at h4
    refine h4.congr fun n => ?_
    have h5 := P1131.lift_apply a (asTest U (ψ n)) (by rw [eU]; exact (ψ n).tsupport_subset)
    have e : asTest V (asTest U (ψ n)) = asTest V (ψ n) := by
      have := eU n
      unfold asTest at this ⊢; simp only [this]
    rw [e, eU, hψ1, mul_one] at h5
    show _ = g' ω (asTest V (ψ n)) - g ω (asTest U (ψ n))
    rw [h5]; ring
  refine hr ω a.shift hlim fun m hm => ?_
  have hc := tendsto_nhds_unique hm hlim
  exact_mod_cast mul_right_cancel₀ P1187.commonPeriod_pos.ne' hc

theorem Gap3_of : CriticalFK.P1156.Gap3 := fun _ hk => shiftRecorded_of hk

#print axioms Gap3_of

end CriticalFK.P1236
