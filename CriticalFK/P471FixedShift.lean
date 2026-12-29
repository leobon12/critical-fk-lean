import CriticalFK.P471CompletedShift
import CriticalFK.P471FixedGeometry
import CriticalFK.P471FixedClock

/-! Local uniform comparison of the length paths at nearby target labels. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P471
open S04 S05 S44

theorem clock_above {d : MarkedD} {g : Geometry} {T : ℝ≥0}
    (hT : (T : ℝ≥0∞) < duration 2 d g) :
    ∃ S : ℝ≥0, (T : ℝ) < quantumClock 2 d g S := by
  obtain ⟨S, hS⟩ := lt_iSup_iff.1 hT
  exact ⟨S, ENNReal.coe_lt_ofReal.1 hS⟩

/-- The two facts together: the shift, and the times at which the completed lengths are the raw split. -/
theorem fixed_shift_both (hcrit : CritMap_exists) (hdense : Q13_dense)
    (hpath : Q15_path) (happroach : Q17_approach) (htransport : Q13_transport)
    {s u : ℝ} {v : ℕ → ℝ} (hs : 0 < s) (hu : u ∈ Ioo (0 : ℝ) 1)
    (hv : LabelSequence (Measure.dirac (s, u, v)))
    (hgood : ∀ n, u < v n ∧
      ∀ᵐ p ∂cutLaw (s * v n, s * (1 - v n)),
        S07.CornerRegular (S07.branchPath (S07.cutReadout 2 p))) (c : ℝ) :
    ∀ᵐ w ∂(K 2 s).prod (levelLaw c),
      let p := labelSample c u w
      ∀ T : ℝ≥0, (T : ℝ≥0∞) < duration 2 p.1 p.2 →
        ∀ᶠ n in atTop, ∀ t ≤ T,
          (pinchRun 2 (labelSample c (v n) w).1 (labelSample c (v n) w).2).lengths.val t =
            ((completedLengths p t).1 + s * (v n - u), (completedLengths p t).2 - s * (v n - u)) ∧
          ((pinchRun 2 (labelSample c (v n) w).1 (labelSample c (v n) w).2).lengths.val t =
              splitAt 2 (labelSample c (v n) w).1 (labelSample c (v n) w).2
                (completeAt 2 (labelSample c (v n) w).1 (labelSample c (v n) w).2 t) →
            completedLengths p t = splitAt 2 p.1 p.2 (completeAt 2 p.1 p.2 t)) := by
  have hv' := hv.2
  rw [ae_dirac_eq] at hv'
  have hvs : ∀ n, v n ∈ Ioo (0 : ℝ) 1 :=
    fun n => ⟨(hv'.2.2.2.1 n).1, (hv'.2.2.2.1 n).2.1⟩
  have hq : Tendsto (fun n => s * (v n - u)) atTop (𝓝 0) := by
    simpa using (hv'.2.2.2.2.sub_const u).const_mul s
  have hreg : ∀ n, ∀ᵐ w ∂(K 2 s).prod (levelLaw c),
      S07.CornerRegular (S07.branchPath (S07.cutReadout 2 (labelSample c (v n) w))) :=
    fun n => fixed_sample_ae htransport hs (hvs n) c (hgood n).2
  filter_upwards [fixed_marks hs hu c, fixed_gen hcrit htransport hs hu c,
    fixed_collar_data hs hu c,
    fixed_clock_regular hcrit hdense hpath happroach htransport hs hu c,
    fixed_sequence_clock happroach htransport hv c,
    ae_all_iff.2 (fun n => fixed_marks hs (hvs n) c),
    ae_all_iff.2 (fun n => fixed_gen hcrit htransport hs (hvs n) c),
    ae_all_iff.2 hreg] with w hd hg hdata hclock hpre hdn hgn hreg
  let p := labelSample c u w
  change ∀ T : ℝ≥0, (T : ℝ≥0∞) < duration 2 p.1 p.2 → _
  intro T hT
  obtain ⟨S, hS⟩ := clock_above hT
  have hS' : (T : ℝ) < quantumClock 2 p.1 p.2 (S + 1) :=
    hS.trans_le (hclock.2.1 le_self_add)
  obtain ⟨O, hrel, hO1, -⟩ := target_relation hd hg.tame hg.full0
    hdata.2.2.2.2.1 hdata.2.2.2.2.2 (S + 1)
  have hsmall := eventually_label_interval hs hdata.2.2.1 hd.2.1 hrel.opn hrel.mem hq
  filter_upwards [hpre (S + 1), hsmall] with n hn hsmall t ht
  obtain ⟨H, he⟩ := hn
  have ht' : (t : ℝ) < quantumClock 2 p.1 p.2 (S + 1) :=
    (NNReal.coe_le_coe.2 ht).trans_lt hS'
  have hqn : 0 < s * (v n - u) := mul_pos hs (sub_pos.2 (hgood n).1)
  have hqs : s * (v n - u) < s := by
    nlinarith [(hvs n).2, hu.1]
  have hlab : (labelSample c (v n) w).1.2 = boundaryLabel (P104.LM 2 (parentHalf p.1)) p.1.2 (s * (v n - u) / s) := by
    change boundaryLabel (w.1.1.2.2 : Measure ℂ) w.1.2 (v n) =
      boundaryLabel (P104.LM 2 (parentHalf p.1))
        (boundaryLabel (w.1.1.2.2 : Measure ℂ) w.1.2 u) (s * (v n - u) / s)
    rw [hdata.2.1]
    exact label_difference hs hdata.2.2.1 hdata.2.2.2.1
  have hS1 : 0 < S + 1 := by positivity
  exact ⟨H.completed_shift hd (hdn n) hg (hgn n) rfl he hclock.1 hS1 hrel hO1 hdata.1 hs hdata.2.2.1 hqn hqs hsmall
      hlab (hreg n) ht',
    H.completed_exact hd (hdn n) hg (hgn n) rfl he hclock.1 hS1 hrel hO1 hdata.1 hs hdata.2.2.1 hqn hqs hsmall
      hlab (hreg n) ht'⟩

/-- **The stored paths towards the nearby labels are shifted copies of the completed lengths**, up to every time before the end. -/
theorem fixed_local_shift (hcrit : CritMap_exists) (hdense : Q13_dense)
    (hpath : Q15_path) (happroach : Q17_approach) (htransport : Q13_transport)
    {s u : ℝ} {v : ℕ → ℝ} (hs : 0 < s) (hu : u ∈ Ioo (0 : ℝ) 1)
    (hv : LabelSequence (Measure.dirac (s, u, v)))
    (hgood : ∀ n, u < v n ∧
      ∀ᵐ p ∂cutLaw (s * v n, s * (1 - v n)),
        S07.CornerRegular (S07.branchPath (S07.cutReadout 2 p))) (c : ℝ) :
    ∀ᵐ w ∂(K 2 s).prod (levelLaw c),
      let p := labelSample c u w
      ∀ T : ℝ≥0, (T : ℝ≥0∞) < duration 2 p.1 p.2 →
        ∀ᶠ n in atTop, ∀ t ≤ T,
          (pinchRun 2 (labelSample c (v n) w).1 (labelSample c (v n) w).2).lengths.val t =
            ((completedLengths p t).1 + s * (v n - u), (completedLengths p t).2 - s * (v n - u)) :=
  (fixed_shift_both hcrit hdense hpath happroach htransport hs hu hv hgood c).mono
    fun _ hw T hT => (hw T hT).mono fun _ hn t ht => (hn t ht).1

/-- **Exact times.** Where the nearby stored paths have their raw splits, the completed lengths are the raw split. -/
theorem fixed_exact (hcrit : CritMap_exists) (hdense : Q13_dense)
    (hpath : Q15_path) (happroach : Q17_approach) (htransport : Q13_transport)
    {s u : ℝ} {v : ℕ → ℝ} (hs : 0 < s) (hu : u ∈ Ioo (0 : ℝ) 1)
    (hv : LabelSequence (Measure.dirac (s, u, v)))
    (hgood : ∀ n, u < v n ∧
      ∀ᵐ p ∂cutLaw (s * v n, s * (1 - v n)),
        S07.CornerRegular (S07.branchPath (S07.cutReadout 2 p))) (c : ℝ) :
    ∀ᵐ w ∂(K 2 s).prod (levelLaw c),
      let p := labelSample c u w
      ∀ T : ℝ≥0, (T : ℝ≥0∞) < duration 2 p.1 p.2 →
        ∀ᶠ n in atTop, ∀ t ≤ T,
          (pinchRun 2 (labelSample c (v n) w).1 (labelSample c (v n) w).2).lengths.val t =
              splitAt 2 (labelSample c (v n) w).1 (labelSample c (v n) w).2
                (completeAt 2 (labelSample c (v n) w).1 (labelSample c (v n) w).2 t) →
            completedLengths p t = splitAt 2 p.1 p.2 (completeAt 2 p.1 p.2 t) :=
  (fixed_shift_both hcrit hdense hpath happroach htransport hs hu hv hgood c).mono
    fun _ hw T hT => (hw T hT).mono fun _ hn t ht => (hn t ht).2

/-- The completed lengths have the raw splits at almost every time before the end. -/
theorem fixed_completed_ae (hcrit : CritMap_exists) (hdense : Q13_dense)
    (hpath : Q15_path) (happroach : Q17_approach) (htransport : Q13_transport)
    {s u : ℝ} (hs : 0 < s) (hu : u ∈ Ioo (0 : ℝ) 1) (c : ℝ) :
    ∀ᵐ w ∂(K 2 s).prod (levelLaw c),
      let p := labelSample c u w
      ∀ᵐ r : ℝ, 0 < r → (r.toNNReal : ℝ≥0∞) < duration 2 p.1 p.2 →
        completedLengths p r.toNNReal = splitAt 2 p.1 p.2 (completeAt 2 p.1 p.2 r.toNNReal) := by
  obtain ⟨v, hv, hgood⟩ := forSplits_sequence hpath hs hu
  have hv' := hv.2
  rw [ae_dirac_eq] at hv'
  have hvs : ∀ n, v n ∈ Ioo (0 : ℝ) 1 :=
    fun n => ⟨(hv'.2.2.2.1 n).1, (hv'.2.2.2.1 n).2.1⟩
  have hgood' : ∀ n, u < v n ∧ ∀ᵐ p ∂cutLaw (s * v n, s * (1 - v n)),
      S07.CornerRegular (S07.branchPath (S07.cutReadout 2 p)) :=
    fun n => ⟨(hgood n).1, ((hgood n).2.2).mono fun _ h => h.1⟩
  filter_upwards [fixed_exact hcrit hdense hpath happroach htransport hs hu hv hgood' c,
    fixed_sequence_clock happroach htransport hv c,
    ae_all_iff.2 (fun n => fixed_sample_ae htransport hs (hvs n) c (hgood' n).2)] with w hw hpre hreg
  filter_upwards [ae_all_iff.2 fun n => stored_ae (regular_ne (hreg n))] with r hr h0 hT
  obtain ⟨S, hS⟩ := clock_above hT
  obtain ⟨n, hn, H, he⟩ := ((hw _ hT).and (hpre S)).exists
  exact hn _ le_rfl (hr n h0 (H.before_lifetime he hS))

#print axioms fixed_shift_both
#print axioms fixed_completed_ae
#print axioms fixed_local_shift
end CriticalFK.P471
