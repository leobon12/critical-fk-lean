import CriticalFK.S04DefsEstimates
import CriticalFK.P47Vague
import CriticalFK.P59Limits
import CriticalFK.P61Limits
import CriticalFK.P62Local

/-! Convergence in probability in the two conventions, Fatou for fractional moments, and masses
of compact disks against continuous cutoffs. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P94

/-- All inputs of the canonical critical area measure are proved. -/
theorem E2_1_proved : CriticalFK.S01.E2_1 :=
  P62.E2_1_of P56.A3_Masses_of P59.E1_Existence_of P59.E3_SH_of
    P61.F1_NoAtoms_of P61.F3_FullSupport_of

lemma inMeasure_of_inProbability {Ω T : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {l : Filter T} {X : T → Ω → ℝ} {Y : Ω → ℝ} (h : S04.InProbability P l X Y) :
    TendstoInMeasure P X l Y := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h (ε / 2) (half_pos hε))
    (fun _ => zero_le) fun t => measure_mono fun ω hω => ?_
  change ε ≤ |X t ω - Y ω| at hω
  change ε / 2 < |X t ω - Y ω|
  linarith

lemma inProbability_of_inMeasure {Ω T : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {l : Filter T} {X : T → Ω → ℝ} {Y : Ω → ℝ} (h : TendstoInMeasure P X l Y) :
    S04.InProbability P l X Y := by
  rw [tendstoInMeasure_iff_norm] at h
  intro ε hε
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h ε hε)
    (fun _ => zero_le) fun t => measure_mono fun ω hω => by
      change ε < |X t ω - Y ω| at hω
      exact hω.le

/-- Fatou along an almost surely convergent subsequence. -/
theorem fatou_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ≥0∞} (hX : ∀ n, AEMeasurable (X n) P) {M : Ω → ℝ≥0∞}
    (hM : ∀ᵐ ω ∂P, M ω < ⊤)
    (hl : TendstoInMeasure P (fun n ω => (X n ω).toReal) atTop (fun ω => (M ω).toReal))
    {p : ℝ} (hp : 0 < p) {C : ℝ≥0∞} (hC : ∀ n, ∫⁻ ω, X n ω ^ p ∂P ≤ C) :
    ∫⁻ ω, M ω ^ p ∂P ≤ C := by
  obtain ⟨ns, -, hns⟩ := hl.exists_seq_tendsto_ae
  calc
    _ ≤ ∫⁻ ω, liminf (fun n => X (ns n) ω ^ p) atTop ∂P := by
      apply lintegral_mono_ae
      filter_upwards [hns, hM] with ω hω hm
      have h1 := ((ENNReal.continuous_rpow_const (y := p)).tendsto _).comp
        (ENNReal.tendsto_ofReal hω)
      rw [ENNReal.ofReal_toReal hm.ne] at h1
      rw [← h1.liminf_eq]
      exact liminf_le_liminf (Eventually.of_forall fun n =>
        ENNReal.rpow_le_rpow ENNReal.ofReal_toReal_le hp.le)
    _ ≤ liminf (fun n => ∫⁻ ω, X (ns n) ω ^ p ∂P) atTop :=
      lintegral_liminf_le' fun n => (hX _).pow_const p
    _ ≤ liminf (fun _ : ℕ => C) atTop :=
      liminf_le_liminf (Eventually.of_forall fun n => hC _)
    _ = C := by simp

/-- A cutoff equal to one on the closed disk. -/
def bump (z : ℂ) {r s : ℝ} (hr : 0 < r) (hs : r < s) : ContDiffBump z := ⟨r, s, hr, hs⟩

def cutoff (z : ℂ) {r s : ℝ} (hr : 0 < r) (hs : r < s) : C(ℂ, ℝ) :=
  ⟨bump z hr hs, (bump z hr hs).continuous⟩

lemma cutoff_test (z : ℂ) {r s : ℝ} (hr : 0 < r) (hs : r < s) :
    S31.NonnegTest (Metric.closedBall z s) (cutoff z hr hs) :=
  ⟨(bump z hr hs).tsupport_eq.le, fun _ => (bump z hr hs).nonneg⟩

lemma cutoff_testIn (z : ℂ) {r s R : ℝ} (hr : 0 < r) (hs : r < s) (hR : s < R) :
    S01.TestIn (S01.diskWindow z R) (cutoff z hr hs) :=
  ⟨(bump z hr hs).hasCompactSupport,
    (cutoff_test z hr hs).1.trans (Metric.closedBall_subset_ball hR)⟩

lemma cutoff_integrable {z : ℂ} {r s R : ℝ} (hr : 0 < r) (hs : r < s) (hR : s < R)
    {μ : Measure ℂ} (hμ : S01.LocalMeasure (S01.diskWindow z R) μ) :
    Integrable (cutoff z hr hs) μ := by
  have hK := hμ.2 _ (isCompact_closedBall z s) (Metric.closedBall_subset_ball hR)
  have hi : IntegrableOn (cutoff z hr hs) (Metric.closedBall z s) μ :=
    Measure.integrableOn_of_bounded (M := 1) hK.ne
      (cutoff z hr hs).continuous.aestronglyMeasurable (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg ((cutoff_test z hr hs).2 x)]
        exact (bump z hr hs).le_one)
  rwa [integrableOn_iff_integrable_of_support_subset
    ((subset_tsupport _).trans (cutoff_test z hr hs).1)] at hi

lemma mass_le_cutoff {z : ℂ} {r s R : ℝ} (hr : 0 < r) (hs : r < s) (hR : s < R)
    {μ : Measure ℂ} (hμ : S01.LocalMeasure (S01.diskWindow z R) μ) :
    μ (Metric.closedBall z r) ≤ ENNReal.ofReal (∫ x, cutoff z hr hs x ∂μ) := by
  rw [ofReal_integral_eq_lintegral_ofReal (cutoff_integrable hr hs hR hμ)
    (ae_of_all _ (cutoff_test z hr hs).2), ← lintegral_indicator_one measurableSet_closedBall]
  apply lintegral_mono
  intro x
  by_cases hx : x ∈ Metric.closedBall z r
  · have h1 : cutoff z hr hs x = 1 := (bump z hr hs).one_of_mem_closedBall hx
    simp [indicator_of_mem hx, h1]
  · simp [indicator_of_notMem hx]

lemma cutoff_le_mass {z : ℂ} {r s R : ℝ} (hr : 0 < r) (hs : r < s) (hR : s < R)
    {μ : Measure ℂ} (hμ : S01.LocalMeasure (S01.diskWindow z R) μ) :
    ENNReal.ofReal (∫ x, cutoff z hr hs x ∂μ) ≤ μ (Metric.closedBall z s) := by
  rw [ofReal_integral_eq_lintegral_ofReal (cutoff_integrable hr hs hR hμ)
    (ae_of_all _ (cutoff_test z hr hs).2), ← lintegral_indicator_one measurableSet_closedBall]
  apply lintegral_mono
  intro x
  by_cases hx : x ∈ Metric.closedBall z s
  · have h1 : cutoff z hr hs x ≤ 1 := (bump z hr hs).le_one
    simpa [indicator_of_mem hx] using h1
  · have h1 : cutoff z hr hs x = 0 := by
      by_contra hn
      exact hx ((cutoff_test z hr hs).1 (subset_tsupport _ hn))
    simp [indicator_of_notMem hx, h1]

end CriticalFK.P94
