import CriticalFK.P464Base

/-! P464, `Q13_grid`, 27: **at almost every capacity the tip of the trunk is not on the real line** (`ae_gen`, `gen_grid`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint
open scoped NNReal ENNReal Classical
namespace CriticalFK.P464
open IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Kmv IGBlueprint.Lib.N4_5L
open IGBlueprint.Lib.N7_3Fin (Facts)

/-- The two gaps, continuous for every curve. -/
def gp (s : Side) (c : Curve) (t : ℝ) : ℝ :=
  if N4_1Stage.DriveCont (sW c) then (sW c).V s 0 t.toNNReal - (sW c).W t.toNNReal else 0

theorem gp_cont (s : Side) (c : Curve) : Continuous (gp s c) := by
  unfold gp; by_cases h : N4_1Stage.DriveCont (sW c)
  · simp only [ite_eq_left h]
    exact ((h.2 s 0).comp continuous_real_toNNReal).sub (h.1.comp continuous_real_toNNReal)
  · simp only [ite_eq_right h]; exact continuous_const

theorem gp_meas (s : Side) (t : ℝ) : Measurable fun c => gp s c t := by
  have h1 := measurable_stageOf w1
  exact Measurable.ite (h1 N4_1Stage.measurableSet_driveCont)
    (((N4_1Stage.measurable_V_at s 0 _).comp h1).sub ((N4_1Stage.measurable_W_at _).comp h1)) measurable_const

theorem gp_joint (s : Side) : Measurable fun q : Curve × ℝ => gp s q.1 q.2 :=
  (measurable_uncurry_of_continuous_of_measurable (u := fun t c => gp s c t) (gp_cont s) (gp_meas s)).comp measurable_swap

theorem ae_gen : ∀ᵐ s ∂(volume : Measure ℝ), 0 < s → ∀ᵐ c ∂chordal 4 w1, c ∈ Gc s.toNNReal := by
  have hw := N5_2.ready_of_legal w1_legal
  obtain ⟨e, X, h, ⟨hXm, ⟨F, B, hC⟩, hfg⟩, -, hlaw⟩ : IsCoupledLaw 4 w1 (coupled 4 w1) :=
    Classical.epsilon_spec (n2_3.1 4 four.1 w1 hw.1).1.exists
  have hP : IsProbabilityMeasure e.law := hC.1
  have hhm : Measurable h := hC.2.1.2.1
  have hfa := ae_facts four hw hC hXm hfg
  have hXp := N37_3.aemeasurable_pathPair four.1 hw.1
  rw [← hlaw] at hXp
  have hXh : Measurable fun ω => (X ω, h ω) := hXm.prodMk hhm
  have hm : AEMeasurable (fun ω => (X ω).path) e.law := by
    have := (measurable_fst.comp_aemeasurable hXp).comp_measurable hXh
    exact this
  have hmap : e.law.map (fun ω => (X ω).path) = chordal 4 w1 := by
    rw [← N4_5ZT.paired_fst four.1 hw.1]
    unfold paired
    rw [← hlaw, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hXp,
      AEMeasurable.map_map_of_aemeasurable (measurable_fst.comp_aemeasurable hXp) hXh.aemeasurable]
    rfl
  have key : ∀ᵐ c ∂chordal 4 w1, ∀ᵐ t ∂(volume : Measure ℝ), 0 < t → gp .left c t < 0 ∧ 0 < gp .right c t := by
    have hms : MeasurableSet {q : Curve × ℝ | 0 < q.2 → gp .left q.1 q.2 < 0 ∧ 0 < gp .right q.1 q.2} := by
      have e1 : {q : Curve × ℝ | 0 < q.2 → gp .left q.1 q.2 < 0 ∧ 0 < gp .right q.1 q.2} =
          {q | 0 < q.2}ᶜ ∪ ({q | gp .left q.1 q.2 < 0} ∩ {q | 0 < gp .right q.1 q.2}) := by
        ext q; simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_inter_iff]; tauto
      rw [e1]
      exact (measurableSet_lt measurable_const measurable_snd).compl.union
        ((measurableSet_lt (gp_joint _) measurable_const).inter (measurableSet_lt measurable_const (gp_joint _)))
    have hms2 : MeasurableSet {c : Curve | ∀ᵐ t ∂(volume : Measure ℝ), 0 < t → gp .left c t < 0 ∧ 0 < gp .right c t} := by
      have := measurable_measure_prodMk_left (ν := (volume : Measure ℝ)) hms.compl
      exact this (measurableSet_singleton 0)
    rw [← hmap]
    refine (ae_map_iff hm hms2).2 ?_
    filter_upwards [hfa, hC.2.1.1.2.2.2.2] with ω a b
    have hr := run_of a.1 b
    have hlt : (X ω).life = ⊤ := a.2 w1_legal
    have hs : stageOf w1 (X ω).path = X ω := stageOf_path (regular_of_facts a.1 (by rw [hlt]; exact ENNReal.zero_lt_top)) a.1
    obtain ⟨-, hL, hR, -, -, cL, cR⟩ := hr.2.2.1
    have hd : N4_1Stage.DriveCont (X ω) := ⟨a.1.frozen.1, a.1.frozen.2.1⟩
    have nL := cL ⟨0, Nat.one_pos⟩
    have nR := cR ⟨0, Nat.one_pos⟩
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 nL, measure_eq_zero_iff_ae_notMem.1 nR] with t h1 h2 h0
    have hfin : (t.toNNReal : ℝ≥0∞) < (X ω).life := by rw [hlt]; exact ENNReal.coe_lt_top
    have h3 := (hL ⟨0, Nat.one_pos⟩ _ hfin).1
    have h4 := (hR ⟨0, Nat.one_pos⟩ _ hfin).1
    have h5 : (X ω).W t.toNNReal ≠ (X ω).toDrive.left w1 ⟨0, Nat.one_pos⟩ t.toNNReal := fun k => h1 ⟨h0.le, hfin, k⟩
    have h6 : (X ω).W t.toNNReal ≠ (X ω).toDrive.right w1 ⟨0, Nat.one_pos⟩ t.toNNReal := fun k => h2 ⟨h0.le, hfin, k⟩
    unfold gp sW
    rw [hs, ite_eq_left hd, ite_eq_left hd]
    exact ⟨sub_neg.2 (lt_of_le_of_ne h3 h5.symm), sub_pos.2 (lt_of_le_of_ne h4 h6)⟩
  have hms : MeasurableSet {q : Curve × ℝ | 0 < q.2 → gp .left q.1 q.2 < 0 ∧ 0 < gp .right q.1 q.2} := by
    have e1 : {q : Curve × ℝ | 0 < q.2 → gp .left q.1 q.2 < 0 ∧ 0 < gp .right q.1 q.2} =
        {q | 0 < q.2}ᶜ ∪ ({q | gp .left q.1 q.2 < 0} ∩ {q | 0 < gp .right q.1 q.2}) := by
      ext q; simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_inter_iff]; tauto
    rw [e1]
    exact (measurableSet_lt measurable_const measurable_snd).compl.union
      ((measurableSet_lt (gp_joint _) measurable_const).inter (measurableSet_lt measurable_const (gp_joint _)))
  have hpr := ch_prob w1_legal
  have h2 := (Measure.ae_ae_comm (p := fun c t => 0 < t → gp .left c t < 0 ∧ 0 < gp .right c t) hms).1 key
  filter_upwards [h2] with t ht h0
  filter_upwards [ht] with c hc
  obtain ⟨h3, h4⟩ := hc h0
  unfold gp at h3 h4
  split_ifs at h3 h4 with hd
  · exact ⟨h3, h4⟩
  · exact absurd h3 (lt_irrefl _)

/-- A mesh size all of whose multiples are good. -/
theorem gen_grid : ∃ a : ℝ≥0, 0 < a ∧ ∀ n k : ℕ, 0 < k → ∀ᵐ c ∂chordal 4 w1, c ∈ Gc ((k : ℝ≥0) / 2 ^ n * a) := by
  have h : ∀ n k : ℕ, ∀ᵐ s ∂(volume : Measure ℝ), 0 < k → 0 < s → ∀ᵐ c ∂chordal 4 w1, c ∈ Gc ((k : ℝ≥0) / 2 ^ n * s.toNNReal) := fun n k => by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact ae_of_all _ fun s h => absurd h (lt_irrefl _)
    have hr : (0 : ℝ) < (k : ℝ) / 2 ^ n := by positivity
    have hq : Measure.QuasiMeasurePreserving (fun s : ℝ => (k : ℝ) / 2 ^ n * s) volume volume := by
      refine ⟨by fun_prop, ?_⟩
      rw [Real.map_volume_mul_left hr.ne']
      exact Measure.smul_absolutelyContinuous
    filter_upwards [hq.ae ae_gen] with s hs _ h0
    have := hs (mul_pos hr h0)
    rwa [Real.toNNReal_mul hr.le, show ((k : ℝ) / 2 ^ n).toNNReal = (k : ℝ≥0) / 2 ^ n by
      rw [← Real.toNNReal_coe (r := (k : ℝ≥0) / 2 ^ n)]; push_cast; rfl] at this
  have h1 : ∀ᵐ s ∂(volume : Measure ℝ), ∀ n k : ℕ, 0 < k → 0 < s → ∀ᵐ c ∂chordal 4 w1, c ∈ Gc ((k : ℝ≥0) / 2 ^ n * s.toNNReal) :=
    ae_all_iff.2 fun n => ae_all_iff.2 fun k => h n k
  have h2 : (volume : Measure ℝ) (Ioo 0 1) ≠ 0 := by rw [Real.volume_Ioo]; norm_num
  obtain ⟨s, hs, hs1⟩ := (frequently_ae_mem_iff.2 h2).and_eventually h1 |>.exists
  exact ⟨s.toNNReal, Real.toNNReal_pos.2 hs.1, fun n k hk => hs1 n k hk hs.1⟩

end CriticalFK.P464
