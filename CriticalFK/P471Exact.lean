import CriticalFK.P756Agree
import CriticalFK.P472Stop
import CriticalFK.P474SampleLengths
import CriticalFK.P471Stops
import CriticalFK.P471Plan

/-! The stored path has the raw split at every fixed time and at every selected jump time, for every split. For the good splits near the given one
this is their marked law (`P472.at_fixed`, `P472.all_states`); the raw splits are shifted copies of each other. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P471
open S05 S44
open S07 (cutReadout branchPath CornerRegular MatchedJumps IsJump MarkedPastLaw)

/-- The stored path has the raw split at the time `t` (or both vanish after the end). -/
def ExactAt (p : S07.CutSample) (t : ℝ≥0) : Prop :=
  (cutReadout 2 p).exploration.lengths.val t = rawSplit 2 p.1 p.2 t

theorem ExactAt.split {p : S07.CutSample} {t : ℝ≥0} (h : ExactAt p t) (ht : (t : ℝ≥0∞) < duration 2 p.1 p.2) :
    (pinchRun 2 p.1 p.2).lengths.val t = splitAt 2 p.1 p.2 (completeAt 2 p.1 p.2 t) :=
  (show _ = rawSplit 2 p.1 p.2 t from h).trans (ite_eq_left ht)

theorem exact_of_split {p : S07.CutSample} {t : ℝ≥0} (h : P472.HasSplit (cutReadout 2 p) t) : ExactAt p t := by
  obtain ⟨c, hc, -, hs⟩ := h
  have hc' : (if (t : ℝ≥0∞) < duration 2 p.1 p.2 then some (stateAt 2 p.1 p.2 (completeAt 2 p.1 p.2 t)) else none) = some c := hc
  by_cases ht : (t : ℝ≥0∞) < duration 2 p.1 p.2
  · rw [ite_eq_left ht] at hc'
    obtain rfl := Option.some.inj hc'
    exact hs.symm.trans (ite_eq_left ht : rawSplit 2 p.1 p.2 t = _).symm
  · rw [ite_eq_right ht] at hc'
    exact absurd hc' (by simp)

theorem exact_dead {p : S07.CutSample} (hr : CornerRegular (branchPath (cutReadout 2 p))) {t : ℝ≥0}
    (ht : ¬ (t : ℝ≥0∞) < duration 2 p.1 p.2) : ExactAt p t :=
  (hr.2.2.2.2.2.1 t (not_lt.1 ht)).trans (ite_eq_right ht : rawSplit 2 p.1 p.2 t = 0).symm

/-- The event of an exact random time is measurable up to a null set. -/
theorem exact_null (hcrit : CritMap_exists) (hreadout : CriticalReadout_measurable) {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant)
    {T : S07.CutSample → ℝ≥0} (hT : AEMeasurable T (cutLaw z)) : NullMeasurableSet {p | ExactAt p (T p)} (cutLaw z) := by
  have := cutLaw_probability hz
  have := J_probability hz
  have := critLaw_prob
  have h1 : ∀ᵐ p ∂cutLaw z, P112.Marks p.1 := Measure.quasiMeasurePreserving_fst.ae ((J_marks_fine hz).mono fun _ h => h.1)
  have h2 : ∀ᵐ p ∂cutLaw z, P106.Gen p.2 := Measure.quasiMeasurePreserving_snd.ae (critLaw_gen hcrit)
  obtain ⟨P, hP⟩ := P474.rawSamples_version (cutLaw z) Prod.fst Prod.snd measurable_fst measurable_snd (h1.and h2)
  obtain ⟨F, hF, heF⟩ := P.rawSplit_version 2 (cutLaw z)
  have m1 : AEMeasurable (fun p => rawSplit 2 p.1 p.2 (T p)) (cutLaw z) := by
    refine (hF.comp_aemeasurable (aemeasurable_id.prodMk hT)).congr ?_
    filter_upwards [hP, heF] with p a b
    show F p (T p) = _
    rw [b, a.1, a.2]
  have m2 : AEMeasurable (fun p => (cutReadout 2 p).exploration.lengths.val (T p)) (cutLaw z) := by
    have m : Measurable fun q : LengthPath × ℝ≥0 => q.1.val q.2 := P104.measurable_eval measurable_fst measurable_snd
    exact m.comp_aemeasurable ((P114.measurable_lengths.comp_aemeasurable
      (P231.measurable_explore.comp_aemeasurable (hreadout z hz).1)).prodMk hT)
  exact nullMeasurableSet_eq_fun m2 m1

/-- **Exact times.** `T` is a measurable time of the stored lengths, either fixed or almost surely a selected jump. -/
theorem exact_times (hcrit : CritMap_exists) (hreadout : CriticalReadout_measurable) (htransport : Q13_transport)
    (hdense : Q13_dense) (hpath : Q15_path) (hpast : Q14_times) (happroach : Q17_approach) (hclock : Q17_clock)
    {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) {T : E → ℝ≥0} (hT : Measurable T)
    (hsel : (∃ t, ∀ e, T e = t) ∨ ∀ᵐ p ∂cutLaw z, Survives (cutReadout 2 p).exploration (T (cutReadout 2 p).exploration) →
      SelectedJump (cutReadout 2 p).exploration (T (cutReadout 2 p).exploration)) :
    ∀ᵐ p ∂cutLaw z, ExactAt p (T (cutReadout 2 p).exploration) := by
  obtain ⟨s, u, hs, hu, rfl⟩ : ∃ s u : ℝ, 0 < s ∧ u ∈ Ioo (0 : ℝ) 1 ∧ z = (s * u, s * (1 - u)) := by
    have h0 : 0 < z.1 + z.2 := add_pos hz.1 hz.2
    have h1 : (z.1 + z.2) * (z.1 / (z.1 + z.2)) = z.1 := mul_div_cancel₀ _ h0.ne'
    refine ⟨z.1 + z.2, z.1 / (z.1 + z.2), h0,
      ⟨div_pos hz.1 h0, (div_lt_one h0).2 (lt_add_of_pos_right _ hz.2)⟩, Prod.ext h1.symm ?_⟩
    show z.2 = (z.1 + z.2) * (1 - z.1 / (z.1 + z.2))
    rw [mul_sub, h1]; ring
  obtain ⟨v, hv, hgood⟩ := forSplits_sequence (R := GoodComparisonSplit) (fun s hs => by
    filter_upwards [hpath s hs, hpast s hs] with v h1 h2
    exact ⟨h1.1, h1.2, h2⟩) hs hu
  have hv' := hv.2
  rw [ae_dirac_eq] at hv'
  have hvs : ∀ n, v n ∈ Ioo (0 : ℝ) 1 := fun n => ⟨(hv'.2.2.2.1 n).1, (hv'.2.2.2.1 n).2.1⟩
  have hzn : ∀ n, (s * v n, s * (1 - v n)) ∈ F04.positiveQuadrant := fun n =>
    ⟨mul_pos hs (hvs n).1, mul_pos hs (sub_pos.2 (hvs n).2)⟩
  have hself : ∀ᵐ p ∂cutLaw (s * u, s * (1 - u)), CornerRegular (branchPath (cutReadout 2 p)) ∧ MatchedJumps (cutReadout 2 p) := by
    have h := hclock _ (splitLaw_dirac hz)
    rw [cutMix_dirac] at h
    exact h.mono fun p hp => ⟨hp.1, hp.2.2.1⟩
  have hTm : AEMeasurable (fun p : S07.CutSample => T (cutReadout 2 p).exploration) (cutLaw (s * u, s * (1 - u))) :=
    hT.comp_aemeasurable (P231.measurable_explore.comp_aemeasurable (hreadout _ hz).1)
  have hN := exact_null hcrit hreadout hz hTm
  have hmap := fixed_sample_map htransport hs hu 0
  -- the good splits: fixed times and all jumps
  have hlens : ∀ n, ∀ᵐ p ∂cutLaw (s * v n, s * (1 - v n)), P472.Lens (cutReadout 2 p) := fun n =>
    (hgood n).2.2.1.mono fun _ h => ⟨h.2.2.1, h.1, h.2.2.2⟩
  have hjump : ∀ n, ∀ᵐ w ∂(K 2 s).prod (levelLaw 0), ∀ j, IsJump (branchPath (cutReadout 2 (labelSample 0 (v n) w))) j →
      ExactAt (labelSample 0 (v n) w) j.1 := fun n => by
    have := cutLaw_probability (hzn n)
    refine fixed_sample_ae htransport hs (hvs n) 0 (R := fun p => ∀ j, IsJump (branchPath (cutReadout 2 p)) j → ExactAt p j.1) ?_
    filter_upwards [P472.all_states (hreadout _ (hzn n)).1 (hgood n).2.2.2 (hlens n), hlens n] with p h1 h2 j hj
    obtain ⟨m, ⟨ch, k1, k2, -⟩, -⟩ := h2.1.2 j hj
    exact k2 ▸ exact_of_split (h1.2 m ch k1 (k2 ▸ hj.2.1))
  have hfix : ∀ t : ℝ≥0, ∀ᵐ w ∂(K 2 s).prod (levelLaw 0), ∀ n,
      (t : ℝ≥0∞) < (branchPath (cutReadout 2 (labelSample 0 (v n) w))).1 → ExactAt (labelSample 0 (v n) w) t := fun t =>
    ae_all_iff.2 fun n => by
      have := cutLaw_probability (hzn n)
      exact fixed_sample_ae htransport hs (hvs n) 0
        (R := fun p => (t : ℝ≥0∞) < (branchPath (cutReadout 2 p)).1 → ExactAt p t)
        ((P472.at_fixed (hreadout _ (hzn n)).1 (hgood n).2.2.2 (hlens n) t).mono fun p h ht => exact_of_split (h ht))
  have hreg : ∀ n, u < v n ∧ ∀ᵐ p ∂cutLaw (s * v n, s * (1 - v n)), CornerRegular (branchPath (cutReadout 2 p)) :=
    fun n => ⟨(hgood n).1, (hgood n).2.2.1.mono fun _ h => h.1⟩
  -- transfer to the prescribed label
  have hbase : ∀ᵐ w ∂(K 2 s).prod (levelLaw 0), ∀ t : ℝ≥0, (t : ℝ≥0∞) < duration 2 (labelSample 0 u w).1 (labelSample 0 u w).2 →
      ((∀ n, (t : ℝ≥0∞) < (branchPath (cutReadout 2 (labelSample 0 (v n) w))).1 → ExactAt (labelSample 0 (v n) w) t) ∨
        SelectedJump (cutReadout 2 (labelSample 0 u w)).exploration t) → ExactAt (labelSample 0 u w) t := by
    filter_upwards [fixed_sample_ae htransport hs hu 0 hself, ae_all_iff.2 hjump,
      fixed_exact hcrit hdense hpath happroach htransport hs hu hv hreg 0,
      P756.near_eventually hcrit hdense hpath happroach htransport hclock hs hu hv
        (fun n => ⟨(hgood n).1, (hgood n).2.2.1.mono fun _ h => ⟨h.1, h.2.2.1⟩⟩) 0] with w h1 h2 h3 h4 t ht hor
    obtain ⟨n, hn, hN⟩ := ((h3 t ht).and (h4 t ht)).exists
    have key : ExactAt (labelSample 0 (v n) w) t := by
      rcases hor with h | ⟨m, c, hc, hct⟩
      · exact h n hN.alive
      · obtain ⟨a, -, hj, -⟩ := h1.2.1 m c hc
        rw [hct] at hj
        exact h2 n (t, a) ((hN.shift.isJump ht hN.alive le_rfl).2 hj)
    have h5 := hn t le_rfl (key.split hN.alive)
    show (pinchRun 2 _ _).lengths.val t = _
    rw [stored_sample h1.1 ht, h5]
    exact (ite_eq_left ht).symm
  have hw : ∀ᵐ w ∂(K 2 s).prod (levelLaw 0),
      ExactAt (labelSample 0 u w) (T (cutReadout 2 (labelSample 0 u w)).exploration) := by
    have hor : ∀ᵐ w ∂(K 2 s).prod (levelLaw 0),
        Survives (cutReadout 2 (labelSample 0 u w)).exploration (T (cutReadout 2 (labelSample 0 u w)).exploration) →
        ((∀ n, ((T (cutReadout 2 (labelSample 0 u w)).exploration : ℝ≥0) : ℝ≥0∞) < (branchPath (cutReadout 2 (labelSample 0 (v n) w))).1 →
            ExactAt (labelSample 0 (v n) w) (T (cutReadout 2 (labelSample 0 u w)).exploration)) ∨
          SelectedJump (cutReadout 2 (labelSample 0 u w)).exploration (T (cutReadout 2 (labelSample 0 u w)).exploration)) := by
      rcases hsel with ⟨t, ht⟩ | hsel
      · filter_upwards [hfix t] with w h _
        left
        rw [ht]; exact h
      · exact (fixed_sample_ae htransport hs hu 0 hsel).mono fun w h k => Or.inr (h k)
    filter_upwards [hbase, hor, fixed_sample_ae htransport hs hu 0 hself] with w h1 h2 h3
    by_cases ht : ((T (cutReadout 2 (labelSample 0 u w)).exploration : ℝ≥0) : ℝ≥0∞) <
        duration 2 (labelSample 0 u w).1 (labelSample 0 u w).2
    · exact h1 _ ht (h2 ht)
    · exact exact_dead h3.1 ht
  have hL := measurable_labelSample htransport 0 u
  rw [← hmap] at hN ⊢
  rw [ae_iff]
  have hc : NullMeasurableSet {p | ¬ ExactAt p (T (cutReadout 2 p).exploration)}
      (((K 2 s).prod (levelLaw 0)).map (labelSample 0 u)) := hN.compl
  rw [Measure.map_apply₀ hL.aemeasurable hc]
  exact ae_iff.1 hw

#print axioms exact_times
end CriticalFK.P471
