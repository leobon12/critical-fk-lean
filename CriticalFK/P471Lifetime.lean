import CriticalFK.P471FixedSample
import CriticalFK.P149CornerLaw
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! The lifetime cannot gain mass when the target is prescribed. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P471
open S05 S44

theorem duration_le_liminf {d : MarkedD} {g : Geometry}
    {dn : ℕ → MarkedD} {gn : ℕ → Geometry}
    (h : ∀ S, ∀ᶠ n in atTop, ∃ H : CommonPrefix d (dn n) g (gn n) S,
      ∀ r ≤ S, quantumClock 2 d g r = quantumClock 2 (dn n) (gn n) (H.time r)) :
    duration 2 d g ≤ liminf (fun n => duration 2 (dn n) (gn n)) atTop := by
  apply iSup_le
  intro S
  apply le_liminf_of_le (by isBoundedDefault)
  filter_upwards [h S] with n hn
  obtain ⟨H, he⟩ := hn
  rw [he S le_rfl]
  exact le_iSup (fun t => ENNReal.ofReal (quantumClock 2 (dn n) (gn n) t)) (H.time S)

theorem fixed_readout_measurable (hreadout : CriticalReadout_measurable)
    (htransport : Q13_transport) {s u : ℝ} (hs : 0 < s)
    (hu : u ∈ Ioo (0 : ℝ) 1) (c : ℝ) :
    AEMeasurable (fun w => S07.branchPath (S07.cutReadout 2 (labelSample c u w)))
      ((K 2 s).prod (levelLaw c)) := by
  have hz : (s * u, s * (1 - u)) ∈ F04.positiveQuadrant :=
    ⟨mul_pos hs hu.1, mul_pos hs (sub_pos.2 hu.2)⟩
  have hr := (hreadout _ hz).2.1.comp_aemeasurable (hreadout _ hz).1
  rw [← fixed_sample_map htransport hs hu c] at hr
  exact hr.comp_aemeasurable (measurable_labelSample htransport c u).aemeasurable

theorem fixed_lifetime_bound (hreadout : CriticalReadout_measurable)
    (hpath : Q15_path) (happroach : Q17_approach) (htransport : Q13_transport)
    {s u : ℝ} (hs : 0 < s) (hu : u ∈ Ioo (0 : ℝ) 1) (c : ℝ) :
    (∫⁻ w, duration 2 (labelSample c u w).1 (labelSample c u w).2
      ∂(K 2 s).prod (levelLaw c)) ≤ ENNReal.ofReal (s / 2) := by
  obtain ⟨v, hv, hgood⟩ := forSplits_sequence hpath hs hu
  have hvs : ∀ n, v n ∈ Ioo (0 : ℝ) 1 := by
    have h := hv.2
    rw [ae_dirac_eq] at h
    exact fun n => ⟨(h.2.2.2.1 n).1, (h.2.2.2.1 n).2.1⟩
  let μ := (K 2 s).prod (levelLaw c)
  let f := fun n w => duration 2 (labelSample c (v n) w).1 (labelSample c (v n) w).2
  have hm : ∀ n, AEMeasurable (f n) μ := fun n =>
    (fixed_readout_measurable hreadout htransport hs (hvs n) c).fst
  have hb : ∀ n, (∫⁻ w, f n w ∂μ) ≤ ENNReal.ofReal (s / 2) := by
    intro n
    have hz : (s * v n, s * (1 - v n)) ∈ F04.positiveQuadrant :=
      ⟨mul_pos hs (hvs n).1, mul_pos hs (sub_pos.2 (hvs n).2)⟩
    have he : μ.map (fun w => S07.branchPath (S07.cutReadout 2
        (labelSample c (v n) w))) = S07.cornerLaw (s * v n, s * (1 - v n)) := by
      have hr := (hreadout _ hz).2.1.comp_aemeasurable (hreadout _ hz).1
      rw [← fixed_sample_map htransport hs (hvs n) c] at hr
      rw [← (hgood n).2.1, ← fixed_sample_map htransport hs (hvs n) c]
      exact (AEMeasurable.map_map_of_aemeasurable
        hr
        (measurable_labelSample htransport c (v n)).aemeasurable).symm
    have hi := (P149.L5_1_of.2 _ hz).2.2
    have ht : s * v n + s * (1 - v n) = s := by ring
    rw [ht, ← he, lintegral_map' measurable_fst.aemeasurable
      (fixed_readout_measurable hreadout htransport hs (hvs n) c)] at hi
    exact hi
  apply le_trans (lintegral_mono_ae ?_)
    ((lintegral_liminf_le' (u := (atTop : Filter ℕ)) hm).trans ?_)
  · exact (fixed_sequence_clock happroach htransport hv c).mono fun w hw =>
      duration_le_liminf hw
  · exact liminf_le_of_frequently_le (Frequently.of_forall hb)

theorem fixed_lifetime_finite (hreadout : CriticalReadout_measurable)
    (hpath : Q15_path) (happroach : Q17_approach) (htransport : Q13_transport)
    {s u : ℝ} (hs : 0 < s) (hu : u ∈ Ioo (0 : ℝ) 1) (c : ℝ) :
    ∀ᵐ w ∂(K 2 s).prod (levelLaw c),
      duration 2 (labelSample c u w).1 (labelSample c u w).2 < ⊤ :=
  ae_lt_top' (fixed_readout_measurable hreadout htransport hs hu c).fst
    ((fixed_lifetime_bound hreadout hpath happroach htransport hs hu c).trans_lt
      ENNReal.ofReal_lt_top).ne

#print axioms fixed_lifetime_finite
end CriticalFK.P471
