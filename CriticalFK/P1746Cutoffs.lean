import CriticalFK.P546PlanDefs
import CriticalFK.P1413Class
import CriticalFK.P342Handin
import CriticalFK.P02LocalMetric
import CriticalFK.P02Weyl
import IGBlueprint.Lib.N79_2Proper

/-! P1746: the event T of the local fields, and its large prototype probability. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1746
open I01 P546 P02

/-- The annulus 3/4 < |z| < 4, which lies in the buffers of both geometries. -/
def ringWindow : Window :=
  ⟨{z : ℂ | 3/4 < ‖z‖ ∧ ‖z‖ < 4},
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)⟩

theorem ring_le : ringWindow ≤ trialWindow := fun z hz =>
  ⟨lt_trans (by norm_num) hz.1, lt_trans hz.2 (by norm_num)⟩

/-- Pairs at distance ρ, the first one in a compact annulus. -/
def farPairs (ρ : ℝ) : Set (trialWindow × trialWindow) :=
  {p | 13/20 ≤ ‖p.1.1‖ ∧ ‖p.1.1‖ ≤ 4 ∧ dist p.2.1 p.1.1 = ρ}

/-- Pairs near the attachment circles (radii 5/2 and 13/5). -/
def circlePairs : Set (ringWindow × ringWindow) :=
  {p | (5/2 ≤ ‖p.1.1‖ ∧ ‖p.1.1‖ ≤ 13/5) ∧ 5/2 ≤ ‖p.2.1‖ ∧ ‖p.2.1‖ ≤ 13/5}

theorem prod_val_inducing {U V : Window} : Topology.IsInducing fun p : U × V => (p.1.1, p.2.1) :=
  Topology.IsInducing.subtypeVal.prodMap Topology.IsInducing.subtypeVal

theorem compact_pairs {U V : Window} {C : Set (ℂ × ℂ)} (hC : IsClosed C) {R : ℝ}
    (hR : C ⊆ Metric.closedBall 0 R) (hUV : ∀ p ∈ C, p.1 ∈ (U : Set ℂ) ∧ p.2 ∈ (V : Set ℂ)) :
    IsCompact {p : U × V | (p.1.1, p.2.1) ∈ C} := by
  refine prod_val_inducing.isCompact_preimage' ((isCompact_closedBall _ _).of_isClosed_subset hC hR) fun p hp => ?_
  exact ⟨(⟨p.1, (hUV p hp).1⟩, ⟨p.2, (hUV p hp).2⟩), rfl⟩

theorem farPairs_compact {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ 1/10) : IsCompact (farPairs ρ) := by
  have key : ∀ p ∈ {p : ℂ × ℂ | 13/20 ≤ ‖p.1‖ ∧ ‖p.1‖ ≤ 4 ∧ dist p.2 p.1 = ρ}, 11/20 ≤ ‖p.2‖ ∧ ‖p.2‖ ≤ 41/10 := by
    rintro ⟨u, v⟩ ⟨a, b, c⟩
    simp only at a b c ⊢
    rw [dist_eq_norm] at c
    have e1 := norm_sub_norm_le u v
    have e2 := norm_sub_norm_le v u
    rw [norm_sub_rev u v] at e1
    constructor <;> linarith
  refine compact_pairs (R := 5) (C := {p : ℂ × ℂ | 13/20 ≤ ‖p.1‖ ∧ ‖p.1‖ ≤ 4 ∧ dist p.2 p.1 = ρ}) ?_ ?_ ?_
  · exact (isClosed_le continuous_const continuous_fst.norm).inter ((isClosed_le continuous_fst.norm continuous_const).inter
      (isClosed_eq (continuous_snd.dist continuous_fst) continuous_const))
  · intro p hp
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    exact max_le (by linarith [hp.2.1]) (by linarith [(key p hp).2])
  · intro p hp
    have h := key p hp
    exact ⟨⟨by linarith [hp.1], by linarith [hp.2.1]⟩, ⟨by linarith [h.1], by linarith [h.2]⟩⟩

theorem circlePairs_compact : IsCompact circlePairs := by
  refine compact_pairs (R := 5) (C := {p : ℂ × ℂ | (5/2 ≤ ‖p.1‖ ∧ ‖p.1‖ ≤ 13/5) ∧ 5/2 ≤ ‖p.2‖ ∧ ‖p.2‖ ≤ 13/5}) ?_ ?_ ?_
  · exact ((isClosed_le continuous_const continuous_fst.norm).inter (isClosed_le continuous_fst.norm continuous_const)).inter
      ((isClosed_le continuous_const continuous_snd.norm).inter (isClosed_le continuous_snd.norm continuous_const))
  · intro p hp
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    exact max_le (by linarith [hp.1.2]) (by linarith [hp.2.2])
  · intro p hp
    exact ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩

/-- The fields on which the cutoffs a, b hold. -/
def cutoffSet (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric) (ρ a b : ℝ) : Set (S15.LocalPair trialWindow) :=
  {f | (∀ p ∈ farPairs ρ, ENNReal.ofReal a ≤ S02.localMetric ξ D trialWindow f.1 p) ∧
    ∀ p ∈ circlePairs, S02.localMetric ξ D ringWindow (restrictField ringWindow f.1) p ≤ ENNReal.ofReal b}

theorem cutoffSet_measurable {ξ : Ioi (0 : ℝ)} {D : ST2.DGMetric} (hD : ST2.IsCriticalDG ξ D) (ρ a b : ℝ) :
    MeasurableSet (cutoffSet ξ D ρ a b) := by
  have hM := (P02.L2_10_of.2 ξ D hD).1
  have c1 : IsClosed {m : Distance trialWindow | ∀ p ∈ farPairs ρ, ENNReal.ofReal a ≤ m p} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun p => isClosed_iInter fun _ => isClosed_le continuous_const (continuous_eval_const p)
  have c2 : IsClosed {m : Distance ringWindow | ∀ p ∈ circlePairs, m p ≤ ENNReal.ofReal b} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun p => isClosed_iInter fun _ => isClosed_le (continuous_eval_const p) continuous_const
  exact (((hM.measurable trialWindow).comp measurable_fst) c1.measurableSet).inter
    (((hM.measurable ringWindow).comp ((Lib.N2_3R.measurable_restrictField ring_le).comp measurable_fst)) c2.measurableSet)

theorem trial_closure : closure (points trialWindow) ⊆ Metric.closedBall 0 5 :=
  closure_minimal (fun z hz => by rw [Metric.mem_closedBall, dist_zero_right]; exact hz.2.le) Metric.isClosed_closedBall

/-- The metrics of the two annuli are length metrics for almost all prototype fields. -/
theorem prototype_metrics {ξ : Ioi (0 : ℝ)} {D : ST2.DGMetric} (hD : ST2.IsCriticalDG ξ D) :
    ∀ᵐ f ∂S15.prototypePairLaw trialWindow 6, IsLocalLengthMetric (S02.localMetric ξ D trialWindow f.1) ∧
      IsLocalLengthMetric (S02.localMetric ξ D ringWindow (restrictField ringWindow f.1)) := by
  have hM := (P02.L2_10_of.2 ξ D hD).1
  have hne : (points trialWindow).Nonempty := ⟨1, by change 1/2 < ‖(1:ℂ)‖ ∧ ‖(1:ℂ)‖ < 5; norm_num⟩
  obtain ⟨σ, hσ⟩ := P40.exists_pin trialWindow hne
  obtain ⟨hp, hac⟩ := P1413.class_locallyAC σ hσ
  have h := (hM.local_length _ trialWindow _ hac).and
    (hM.local_length _ ringWindow _ (locallyAC_restrict _ _ hac ring_le))
  have hcl := (P342.U8_2_localclass_of trialWindow 6 σ
    ((isCompact_closedBall _ _).of_isClosed_subset isClosed_closure trial_closure)
    (trial_closure.trans (Metric.closedBall_subset_ball (by norm_num))) hσ).2.2.1
  exact hcl.ae_le (Measure.quasiMeasurePreserving_fst.ae h)

theorem prototype_finite (U : Window) (R : ℝ) : IsFiniteMeasure (S15.prototypePairLaw U R) := by
  have := P342.exterior_prob R
  unfold S15.prototypePairLaw; infer_instance

theorem ring_connected : IsConnected (ringWindow : Set ℂ) :=
  ⟨⟨1, by change 3/4 < ‖(1:ℂ)‖ ∧ ‖(1:ℂ)‖ < 4; norm_num⟩,
    IGBlueprint.Lib.N79_2.isPreconnected_annulus (by norm_num) (by norm_num)⟩

/-- For such fields all large n are good cutoffs 1/(n+1), n+1. -/
theorem exists_cutoff {ξ : Ioi (0 : ℝ)} {D : ST2.DGMetric} {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ 1/10)
    {f : S15.LocalPair trialWindow} (hf : IsLocalLengthMetric (S02.localMetric ξ D trialWindow f.1) ∧
      IsLocalLengthMetric (S02.localMetric ξ D ringWindow (restrictField ringWindow f.1))) :
    ∃ n : ℕ, f ∈ cutoffSet ξ D ρ (1 / (n + 1 : ℝ)) (n + 1) := by
  obtain ⟨e, he, hea⟩ : ∃ e : ℝ≥0∞, 0 < e ∧ ∀ p ∈ farPairs ρ, e ≤ S02.localMetric ξ D trialWindow f.1 p := by
    rcases (farPairs ρ).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun p hp => by rw [h] at hp; exact hp.elim⟩
    · obtain ⟨p, hp, hmin⟩ := (farPairs_compact h0 h1).exists_isMinOn h (S02.localMetric ξ D trialWindow f.1).continuous.continuousOn
      refine ⟨_, pos_iff_ne_zero.2 fun hz => ?_, fun q hq => hmin hq⟩
      have h2 : p.1 = p.2 := hf.1.metric.2.1 _ _ hz
      have h3 := hp.2.2
      rw [h2, dist_self] at h3
      exact h0.ne h3
  obtain ⟨s, hs, hsb⟩ : ∃ s : ℝ≥0∞, s < ∞ ∧ ∀ p ∈ circlePairs,
      S02.localMetric ξ D ringWindow (restrictField ringWindow f.1) p ≤ s := by
    rcases circlePairs.eq_empty_or_nonempty with h | h
    · exact ⟨0, ENNReal.zero_lt_top, fun p hp => by rw [h] at hp; exact hp.elim⟩
    · obtain ⟨p, hp, hmax⟩ := circlePairs_compact.exists_isMaxOn h
        (S02.localMetric ξ D ringWindow (restrictField ringWindow f.1)).continuous.continuousOn
      exact ⟨_, hf.2.finite ring_connected p.1 p.2, fun q hq => hmax hq⟩
  obtain ⟨n₁, hn₁⟩ := ENNReal.exists_inv_nat_lt he.ne'
  obtain ⟨n₂, hn₂⟩ := ENNReal.exists_nat_gt hs.ne
  refine ⟨max n₁ n₂, fun p hp => le_trans ?_ (hea p hp), fun p hp => (hsb p hp).trans (hn₂.le.trans ?_)⟩
  · refine le_trans ?_ hn₁.le
    rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.inv_le_inv]
    rw [← ENNReal.ofReal_natCast]
    refine ENNReal.ofReal_le_ofReal ?_
    have : (n₁ : ℝ) ≤ (max n₁ n₂ : ℕ) := by exact_mod_cast le_max_left _ _
    linarith
  · rw [← ENNReal.ofReal_natCast]
    refine ENNReal.ofReal_le_ofReal ?_
    have : (n₂ : ℝ) ≤ (max n₁ n₂ : ℕ) := by exact_mod_cast le_max_right _ _
    linarith

theorem cutoffSet_mono {ξ : Ioi (0 : ℝ)} {D : ST2.DGMetric} {ρ : ℝ} :
    Monotone fun n : ℕ => cutoffSet ξ D ρ (1 / (n + 1 : ℝ)) (n + 1) := by
  intro n m hnm f hf
  have h : (n : ℝ) ≤ m := by exact_mod_cast hnm
  exact ⟨fun p hp => (ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le (by positivity) (by linarith))).trans (hf.1 p hp),
    fun p hp => (hf.2 p hp).trans (ENNReal.ofReal_le_ofReal (by linarith))⟩

/-- The cutoffs. -/
theorem cutoffs {ξ : Ioi (0 : ℝ)} {D : ST2.DGMetric} (hD : ST2.IsCriticalDG ξ D) {ρ : ℝ} (h0 : 0 < ρ)
    (h1 : ρ ≤ 1/10) {ε : ℝ} (hε : 0 < ε) : ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      S15.prototypePairLaw trialWindow 6 (cutoffSet ξ D ρ a b)ᶜ ≤ ENNReal.ofReal ε := by
  have hfin := prototype_finite trialWindow 6
  let T : ℕ → Set (S15.LocalPair trialWindow) := fun n => cutoffSet ξ D ρ (1 / (n + 1 : ℝ)) (n + 1)
  have hnull : S15.prototypePairLaw trialWindow 6 (⋂ n, (T n)ᶜ) = 0 := by
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [prototype_metrics hD] with f hf hn
    obtain ⟨n, h⟩ := exists_cutoff h0 h1 hf
    exact mem_iInter.1 hn n h
  have ht := tendsto_measure_iInter_atTop (μ := S15.prototypePairLaw trialWindow 6) (s := fun n => (T n)ᶜ)
    (fun n => (cutoffSet_measurable hD _ _ _).compl.nullMeasurableSet)
    (fun n m h => compl_subset_compl.2 (cutoffSet_mono h)) ⟨0, measure_ne_top _ _⟩
  rw [hnull] at ht
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))).exists
  exact ⟨1 / (n + 1 : ℝ), n + 1, by positivity, by positivity, hn.le⟩

end CriticalFK.P1746
