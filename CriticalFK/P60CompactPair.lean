import CriticalFK.P60LocalPair
import Mathlib.Topology.Separation.Basic

noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped Classical ENNReal

namespace CriticalFK.P60

open SmallGammaGeodesics.MeasPair

def PairConverges (P : Measure PlaneField) (μ : Measure ℂ) : Prop :=
  ∀ᵐ h ∂P, ∃ a : ℝ, Tendsto (fun n => ∫ x, h (LQGMetric.bumpTest n x) ∂μ)
    atTop (𝓝 a)

theorem regular_mono {μ ν : Measure ℂ} (hμ : GaussianLQG.IsRegular μ) (hν : ν ≤ μ) :
    GaussianLQG.IsRegular ν := by
  let := hμ.1
  have : IsFiniteMeasure ν := isFiniteMeasure_of_le μ hν
  obtain ⟨R, hR⟩ := hμ.2.1
  obtain ⟨C, α, hα, hb⟩ := hμ.2.2
  refine ⟨inferInstance, ⟨R, le_antisymm ((hν _).trans_eq hR) zero_le⟩,
    C, α, hα, ?_⟩
  intro u r hr h1
  exact (ENNReal.toReal_mono (measure_ne_top μ _) (hν _)).trans (hb u r hr h1)

theorem pairConverges_patch {P : Measure PlaneField} {V : Window}
    (ρ : Test V) (hAC : S01.PinnedAC P V ρ)
    {μ : Measure ℂ} (hμ : GaussianLQG.IsRegular μ)
    {K : Set ℂ} (hK : IsCompact K) (hKV : K ⊆ points V) (hμK : μ Kᶜ = 0) :
    PairConverges P μ := by
  let := hμ.1
  obtain ⟨δ, hδ, hδV⟩ := hK.exists_cthickening_subset_open V.isOpen hKV
  let R := hμ.2.1.choose
  have hR : μ (Metric.closedBall (0 : ℂ) R)ᶜ = 0 := hμ.2.1.choose_spec
  filter_upwards [pair_converges_on_patch ρ hAC hμ hK hKV hμK] with h ⟨a, ha⟩
  refine ⟨a, ha.congr' ?_⟩
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (2 : ℝ)⁻¹ < 1)
  filter_upwards [ht.eventually (gt_mem_nhds hδ)] with n hn
  have he := localTest_eq ((bumpMeas_support hμK hR n).trans
    ((Metric.cthickening_mono hn.le K).trans hδV))
  change restrictField V h (localTest V (bumpMeas n μ R)) = _
  rw [Lib.N21_2Fin.restrict_eval (show V ≤ (⊤ : Window) from le_top) h
    (localTest V (bumpMeas n μ R)) (planeTest (localTest V (bumpMeas n μ R))) rfl,
    he, pairing_bumpMeas n hR]

theorem pairConverges_union {P : Measure PlaneField} {K L : Set ℂ}
    (hK : IsCompact K) (hL : IsCompact L)
    (hk : ∀ μ, GaussianLQG.IsRegular μ → μ Kᶜ = 0 → PairConverges P μ)
    (hl : ∀ μ, GaussianLQG.IsRegular μ → μ Lᶜ = 0 → PairConverges P μ)
    {μ : Measure ℂ} (hμ : GaussianLQG.IsRegular μ) (hs : μ (K ∪ L)ᶜ = 0) :
    PairConverges P μ := by
  let := hμ.1
  have h1 : μ.restrict K Kᶜ = 0 := by
    rw [Measure.restrict_apply hK.measurableSet.compl]
    simp
  have h2 : μ.restrict Kᶜ Lᶜ = 0 := by
    rw [Measure.restrict_apply hL.measurableSet.compl]
    have he : Lᶜ ∩ Kᶜ = (K ∪ L)ᶜ := by ext x; simp [and_comm]
    rwa [he]
  have hr1 := regular_mono hμ (Measure.restrict_le_self (s := K))
  have hr2 := regular_mono hμ (Measure.restrict_le_self (s := Kᶜ))
  filter_upwards [hk _ hr1 h1, hl _ hr2 h2] with h ⟨a, ha⟩ ⟨b, hb⟩
  refine ⟨a + b, (ha.add hb).congr ?_⟩
  intro n
  exact integral_add_compl hK.measurableSet
    (integrable_apply_bumpTest h n hμ.2.1.choose_spec)

theorem pairConverges_compact {P : Measure PlaneField} {U : Window}
    (hAC : ∀ x ∈ points U, ∃ (V : Window) (ρ : Test V),
      x ∈ points V ∧ S01.PinnedAC P V ρ)
    {μ : Measure ℂ} (hμ : GaussianLQG.IsRegular μ)
    {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ points U) (hμK : μ Kᶜ = 0) :
    PairConverges P μ := by
  let p : Set ℂ → Prop := fun A => ∃ C : Set ℂ, IsCompact C ∧ A ⊆ C ∧
    ∀ ν, GaussianLQG.IsRegular ν → ν Cᶜ = 0 → PairConverges P ν
  have hp : p K := hK.induction_on (p := p) ?_ ?_ ?_ ?_
  · obtain ⟨C, _, hKC, hC⟩ := hp
    exact hC μ hμ (measure_mono_null (compl_subset_compl.mpr hKC) hμK)
  · refine ⟨∅, isCompact_empty, subset_rfl, ?_⟩
    intro ν _ hν
    have : ν = 0 := Measure.measure_univ_eq_zero.mp (by simpa using hν)
    subst ν
    exact Eventually.of_forall fun h => ⟨0, by simp⟩
  · rintro A B hAB ⟨C, hC, hBC, hc⟩
    exact ⟨C, hC, hAB.trans hBC, hc⟩
  · rintro A B ⟨C, hC, hAC, hc⟩ ⟨D, hD, hBD, hd⟩
    exact ⟨C ∪ D, hC.union hD, union_subset_union hAC hBD,
      fun ν hν hs => pairConverges_union hC hD hc hd hν hs⟩
  · intro x hx
    obtain ⟨V, ρ, hxV, hV⟩ := hAC x (hKU hx)
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp V.isOpen x hxV
    refine ⟨Metric.ball x (r / 2), mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ (by positivity)),
      Metric.closedBall x (r / 2), isCompact_closedBall _ _, Metric.ball_subset_closedBall, ?_⟩
    intro ν hν hs
    exact pairConverges_patch ρ hV hν (isCompact_closedBall _ _)
      ((Metric.closedBall_subset_ball (by linarith)).trans hball) hs

end CriticalFK.P60
