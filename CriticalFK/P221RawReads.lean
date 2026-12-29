import CriticalFK.P221RawFresh
import CriticalFK.P221MeanReaders

/-! Mean recovery at every nonempty raw node. The transfer event is expressed
by countably many ambient test evaluations, so it is measurable before a
random component is selected. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set IGBlueprint LQGMetric
open scoped Classical
namespace CriticalFK.P221
open S10 P211

def ambientReads {U : Window} (D : Window) (m : ℝ) (h : Fld U) : Prop :=
  ∀ j : ℕ, ∃ M : ℕ, ∀ n, M ≤ n → ∀ i, P211.Fst D n i →
    |P211.ev U (P211.lt i) h - m| ≤ 1 / ((j : ℝ) + 1)

theorem ambientReads_iff {U D : Window} (hDU : D ≤ U) (m : ℝ) (h : Fld U) :
    ambientReads D m h ↔ P211.Reads D m (restrictField D h) := by
  unfold ambientReads P211.Reads
  refine forall_congr' fun j => exists_congr fun M => forall_congr' fun n =>
    imp_congr_right fun _ => forall_congr' fun i => imp_congr_right fun hi => ?_
  rw [P211.ev_restrict hDU hi.1.1]

theorem measurableSet_ambientReads (U : Window) :
    MeasurableSet {x : Window × ℝ × Fld U | ambientReads x.1 x.2.1 x.2.2} := by
  simp only [ambientReads, ofPred_forall, ofPred_exists]
  refine .iInter fun j => .iUnion fun M => .iInter fun n => .iInter fun _ =>
    .iInter fun i => P212.meas_imp (P211.meas_fst measurable_fst n i) ?_
  apply measurableSet_le _ measurable_const
  exact (((P211.measurable_ev U _).comp (measurable_snd.comp measurable_snd)).sub
    (measurable_fst.comp measurable_snd)).abs

/-- No active flag is required: freshly revealed children still have their
Gaussian mean even when the original stopping rule has already fired. -/
theorem raw_nodes_read {U : Window} {c : ℝ}
    (hs : TwoValuedFamilySpec twoValuedFamily)
    (hU : DW U) (hne : (points U).Nonempty) :
    ∀ᵐ h ∂gffLaw U (fun _ => c * heightGap), ∀ a : List ℕ,
      (points (sweepNode U c h a).domain).Nonempty →
        P211.Reads (sweepNode U c h a).domain
          ((sweepNode U c h a).mean * heightGap) (sweepNode U c h a).field := by
  have hUa := P202.admissible_of_dirichlet hU.1
  have hP := P202.isProbability_gff hUa (c * heightGap)
  have hSB := LQGMetric.standardBorelSpace_distOn U
  have hall : ∀ᵐ h ∂gffLaw U (fun _ => c * heightGap), ∀ n, ∀ a : Gen n,
      h ∈ rawAlive U c a.val →
        ambientReads (rawDom U c a.val h) (rawMean U c a.val h) h := by
    refine ae_all_iff.mpr fun n => ?_
    obtain ⟨hF, hD⟩ := raw_gen_all (c := c) hs hU hne n
    exact transfer measurable_id hUa (raw_past_gen hs n) hF hD
      (measurableSet_ambientReads U) fun V hVU hV m ν _ hν => by
        have hR := P211.ae_reads (P202.admissible_of_dirichlet hV.1) m
        rw [← hν] at hR
        filter_upwards [ae_of_ae_map
          (Lib.N2_3R.measurable_restrictField hVU).aemeasurable hR] with h hh
        exact (ambientReads_iff hVU m h).mpr hh
  filter_upwards [hall] with h hh a ha
  have hm : h ∈ rawAlive U c a := ha
  have hr := hh a.length ⟨a, rfl⟩ hm
  simp only [rawDom, rawMean, ite_eq_left hm] at hr
  rw [P211.field_restrict]
  exact (ambientReads_iff (P214.sweepNode_domain_subset_root U c h a) _ h).mp hr

end CriticalFK.P221
