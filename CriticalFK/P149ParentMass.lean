import CriticalFK.P149PathEvent
import CriticalFK.P91Marking
import CriticalFK.P184Quantile

/-! The initial perimeter survives the coupling. This uses weak convergence
of finite measures, not convergence of boundary quantiles. -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P149
open S07

theorem goodSplit_parent_mass {γ : ℝ} {z : ℝ × ℝ} (h : GoodSplit γ z) :
    ∀ᵐ p ∂cutSampleLaw γ z,
      ((p.1.1.1.2.2 : Measure ℂ) univ).toReal = z.1 + z.2 := by
  have hγ : S04.Subcritical γ :=
    ⟨(Real.sqrt_lt' h.1.1).2 h.1.2.1, h.1.2.2⟩
  have hs : 0 < z.1 + z.2 := add_pos h.2.1.1 h.2.1.2
  have hm : ∀ᵐ p ∂S05.J γ z, S04.CircleLength p.1.1.2.2 (z.1 + z.2) := by
    exact (ae_map_iff (P91.measurable_mark _).aemeasurable
      ((P91.measurableSet_circleLength _).preimage measurable_fst.fst.snd.snd)).2
        ((P91.sampled_good hs (P91.diskLaw_good hγ hs)).mono fun _ hp => hp.1)
  have : SFinite (S05.squaredBessel (3 - 8 / S05.kappa γ)) := by
    unfold S05.squaredBessel
    split_ifs with hB
    · have := hB.choose_spec.1; infer_instance
    · infer_instance
  have : IsProbabilityMeasure ((2 : ℝ≥0∞)⁻¹ • Measure.dirac false +
      (2 : ℝ≥0∞)⁻¹ • Measure.dirac true) := ⟨by simp [ENNReal.inv_two_add_inv_two]⟩
  have : SFinite S05.fairSigns := by unfold S05.fairSigns; infer_instance
  have : SFinite (S05.branchLaw (S05.kappa γ)) := by
    unfold S05.branchLaw S05.branchSampleLaw
    infer_instance
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hm] with p hp
  rw [hp.2.1, ENNReal.toReal_ofReal hs.le]

theorem localBranch_initial_tendsto {b : ℕ → CriticalBranch} {c : CriticalBranch}
    (h : LocalBranchConverges b c) (hT : 0 < c.exploration.lifetime) :
    Tendsto (fun n => (b n).exploration.lengths.val 0) atTop
      (𝓝 (c.exploration.lengths.val 0)) := by
  have hcont : ContinuousAt c.exploration.lengths.val 0 := by
    apply continuousAt_iff_continuous_left'_right'.2
    exact ⟨by simp [ContinuousWithinAt],
      c.exploration.lengths.2.isRightContinuous 0⟩
  obtain ⟨l, _, hl⟩ := h.2.2.2.2.1 0 (by simpa using hT) hcont
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hl ε hε)
  exact ⟨N, fun n hn => by
    have hz : l n 0 = 0 := (l n).map_bot
    simpa only [hz] using (hN n hn 0 le_rfl).2.1⟩

theorem coupled_parent_mass {γ : ℕ → ℝ} {starts : ℕ → ℝ × ℝ}
    {z : ℝ × ℝ} {Q : Measure LimitSample}
    (hg : GoodSequence γ starts z) (hq : CoupledLimit γ starts Q) :
    ∀ᵐ w ∂Q, CornerRegular (branchPath (limitBranch w)) →
      (((limitBranch w).parent.disk.1.2.2 : Measure ℂ) univ).toReal =
        ((limitBranch w).exploration.lengths.val 0).1 +
        ((limitBranch w).exploration.lengths.val 0).2 := by
  have ha : ∀ᵐ w ∂Q, ∀ n : ℕ,
      (((approxBranch γ w n).parent.disk.1.2.2 : Measure ℂ) univ).toReal =
        (starts n).1 + (starts n).2 ∧
      (approxBranch γ w n).exploration.lengths.val 0 = starts n := by
    apply ae_all_iff.2
    intro n
    have hi : ∀ᵐ p ∂Q.map (fun w : LimitSample => w.1 n),
        ((p.1.1.1.2.2 : Measure ℂ) univ).toReal = (starts n).1 + (starts n).2 ∧
        (cutReadout (γ n) p).exploration.lengths.val 0 = starts n := by
      rw [hq.2.1 n]
      exact (goodSplit_parent_mass (hg.1 n)).and
        ((hg.1 n).2.2.2.2.2.2.2.1.2.2.mono fun _ hp => hp.1)
    exact ae_of_ae_map (((measurable_pi_apply n).comp measurable_fst).aemeasurable) hi
  filter_upwards [hq.2.2.2, ha] with w hw ha
  intro hreg
  have hlen := (continuous_fst.fst.snd.snd.tendsto _).comp hw.1.2.2.2.1
  have hν := P184.tot_tendsto hlen
  have h0 := localBranch_initial_tendsto hw.1 hreg.1
  apply tendsto_nhds_unique hν
  exact (((continuous_fst.tendsto _).comp h0).add
    ((continuous_snd.tendsto _).comp h0)).congr fun n => by
    change ((approxBranch γ w n).exploration.lengths.val 0).1 +
      ((approxBranch γ w n).exploration.lengths.val 0).2 =
        (((approxBranch γ w n).parent.disk.1.2.2 : Measure ℂ) univ).toReal
    rw [(ha n).1, (ha n).2]

theorem geometric_limit_parent_mass {z : ℝ × ℝ} {Q : Measure LimitSample}
    (h : IsGeometricLimit z Q) :
    ∀ᵐ w ∂Q,
      (((limitBranch w).parent.disk.1.2.2 : Measure ℂ) univ).toReal =
        ((limitBranch w).exploration.lengths.val 0).1 +
        ((limitBranch w).exploration.lengths.val 0).2 := by
  obtain ⟨γ, starts, hg, hq⟩ := h.2
  filter_upwards [coupled_parent_mass hg hq, geometric_limit_cornerRegular h] with w hw hr
  exact hw hr

end CriticalFK.P149
