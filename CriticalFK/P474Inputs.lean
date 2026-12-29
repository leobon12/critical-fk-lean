import CriticalFK.P474Targets
import CriticalFK.S44StatementsField
import CriticalFK.S44Bridge
import CriticalFK.P112Pinch
import CriticalFK.P149BoundaryLaw
import CriticalFK.P99Limit
import CriticalFK.P101DiskLaw
import CriticalFK.P202Dirichlet
import CriticalFK.S10Checks

/-! Input-law facts, including the exceptional value of `crit`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P474
open S07

theorem disk_limit : S04.L4_4_limit :=
  P99.L4_4_limit_of P149.local_chaos P149.untilted_limit P149.vanishing_tilt

theorem disk_prob {s : ℝ} (hs : 0 < s) : IsProbabilityMeasure (S05.K 2 s) :=
  P101.K_prob disk_limit (Or.inr rfl) hs

theorem marked_prob {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) :
    IsProbabilityMeasure (S05.J 2 z) :=
  P101.J_prob disk_limit (Or.inr rfl) (add_pos hz.1 hz.2) _

theorem field_prob (c : ℝ) : IsProbabilityMeasure (S44.levelLaw c) :=
  P202.isProbability_gff
    (P202.admissible_of_dirichlet S10.round_isDirichletDomain) c

theorem signed_prob {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) (c : ℝ) :
    IsProbabilityMeasure (signedInputLaw z c) := by
  have := marked_prob hz
  have := field_prob c
  unfold signedInputLaw
  infer_instance

theorem cut_prob {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) :
    IsProbabilityMeasure (S44.cutLaw z) := by
  have := marked_prob hz
  have := S44.critLaw_prob
  unfold S44.cutLaw
  infer_instance

theorem crit_fair : ∀ᵐ h ∂gffLaw hWin (fun _ => 0), P100.Fair (S44.crit h) := by
  by_cases H : ∃ G, S44.IsCritMap G
  · exact (S44.crit_spec H).2.2.mono fun _ h => h.fine.fair
  · exact ae_of_all _ fun h => by
      rw [S44.crit, dite_eq_right H]
      exact ⟨⟨continuous_const, fun _ => le_rfl⟩, rfl⟩

theorem critLaw_fair : ∀ᵐ g ∂S44.critLaw, P100.Fair g := by
  refine S44.ae_critLaw ?_ crit_fair
  exact (P103.measurableSet_tame.inter
    (((measurable_pi_apply 0).comp P112.measurable_full)
      (measurableSet_singleton (0 : ℂ)))).nullMeasurableSet

theorem fresh_marks {s : ℝ} (hs : 0 < s) {d : S05.D}
    (hd : S04.CircleLength d.1.2.2 s) (hx : d.2 ∈ S04.boundaryCircle)
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : P112.Marks (freshMarked d u) := by
  refine ⟨hx, P91.label_mem _ hx _, fun k => ?_⟩
  have h1 := P91.turn_label hs hd hx ⟨hu.1.le, hu.2⟩
  change d.2 = S04.boundaryLabel d.1.2.2 d.2 u at k
  rw [← k] at h1
  have h2 : S04.turn d.2 d.2 = 0 := by
    simp [S04.turn, div_self (P91.circle_ne hx)]
  rw [h2, P91.cdf_zero] at h1
  exact hu.1.ne h1

theorem ae_marked {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) :
    ∀ᵐ d ∂S05.J 2 z, P112.Marks d := by
  have hs : 0 < z.1 + z.2 := add_pos hz.1 hz.2
  have hu : z.1 / (z.1 + z.2) ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos hz.1 hs, (div_lt_one hs).2 (lt_add_of_pos_right _ hz.2)⟩
  have hS : MeasurableSet {d : S05.MarkedD | P112.Marks d} :=
    (P91.measurableSet_circle.preimage measurable_fst.snd).inter
      ((P91.measurableSet_circle.preimage measurable_snd).inter
        (measurableSet_eq_fun measurable_fst.snd measurable_snd).compl)
  change ∀ᵐ d ∂(S04.sampledRootLaw 2 (z.1 + z.2)).map
    (fun p => (p, S04.boundaryLabel p.1.2.2 p.2 (z.1 / (z.1 + z.2)))), _
  rw [ae_map_iff (P91.measurable_mark _).aemeasurable hS]
  exact (P91.sampled_good hs (P149.critical_boundary_good hs)).mono
    fun d hd => fresh_marks hs hd.1 hd.2 hu

theorem split_reconstruct {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) :
    ((z.1 + z.2) * (z.1 / (z.1 + z.2)),
      (z.1 + z.2) * (1 - z.1 / (z.1 + z.2))) = z := by
  have hs : z.1 + z.2 ≠ 0 := (add_pos hz.1 hz.2).ne'
  apply Prod.ext <;> simp only
  · field_simp
  · field_simp; ring

theorem cuttingLaw (h : S44.P5_3) {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) :
    S44.CriticalReadoutMeasurable z ∧
      CriticalMarkedCuttingLaw (S44.cutLaw z) (cutReadout 2) z ∧
      ∀ᵐ p ∂S44.cutLaw z, S44.GoodCutBranch (cutReadout 2 p) := by
  have hs := add_pos hz.1 hz.2
  have H := h (z.1 + z.2) (z.1 / (z.1 + z.2)) hs (div_pos hz.1 hs)
    ((div_lt_one hs).2 (lt_add_of_pos_right _ hz.2))
  simpa only [split_reconstruct hz, S44.GoodCutBranch] using H

theorem signed_good (ht : S44.Q13_transport) (h : S44.P5_3)
    {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) (c : ℝ) :
    ∀ᵐ w ∂signedInputLaw z c,
      P112.Marks w.1 ∧ P100.Fair (S44.signedSample c w).2 ∧
        S44.GoodCutBranch (S44.branchInField w.1 c w.2) := by
  have := marked_prob hz
  have := S44.critLaw_prob
  have H : ∀ᵐ p ∂S44.cutLaw z,
      P112.Marks p.1 ∧ P100.Fair p.2 ∧ S44.GoodCutBranch (cutReadout 2 p) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_marked hz),
      Measure.quasiMeasurePreserving_snd.ae critLaw_fair,
      (cuttingLaw h hz).2.2] with p hp hf hg using ⟨hp, hf, hg⟩
  rw [← (ht.2.2 z hz c).2] at H
  exact ae_of_ae_map (ht.2.2 z hz c).1 H

theorem signed_diagonal (ht : S44.Q13_transport) (h : S44.P5_3)
    {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) (c : ℝ) :
    ∀ᵐ w ∂signedInputLaw z c,
      CompatibleBranches (S44.branchInField w.1 c w.2) (S44.branchInField w.1 c w.2) ∧
      S44.NoCommonChildAfter (S44.branchInField w.1 c w.2) (S44.branchInField w.1 c w.2) :=
  (signed_good ht h hz c).mono fun _ hw =>
    diagonal_compatibility hw.1 hw.2.1.1 hw.2.1.2 hw.2.2.2.2.2.2.1

end CriticalFK.P474
