import CriticalFK.P750Core
import CriticalFK.P471Plan
import CriticalFK.P471RandomTargets
import CriticalFK.P471FixedGeometry
import CriticalFK.P471JumpStates
import CriticalFK.P472Stop

/-! P750: the nearby targets are separated at a negative jump (`Gap1` of the plan of P471). -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P750
open S05 S44 P471
open S04 (CircleLength boundaryLabel boundaryCircle)
open P114 (lab)
open S07 (MatchedJumps IntrinsicClock CornerRegular cutReadout branchPath IsJump)

/-- The fork of two prescribed labels, on the common sample space. -/
theorem fork_labels (hfork : Q13_fork) {s u v : ℝ} (hs : 0 < s) (hu : u ∈ Ioo (0 : ℝ) 1)
    (hv : v ∈ Ioo (0 : ℝ) 1) (hne : v ≠ u) (c : ℝ) :
    ∀ᵐ w ∂(K 2 s).prod (levelLaw c),
      let p := labelSample c v w; let p' := labelSample c u w
      ∃ n ch, rawCut 2 (S07.geometricMarks p.1.1.2 p.1.2) p.2 n = some ch ∧ ch.positive = false ∧
        ∃ t, SameUntil p.1.1.2 p.1.2 p'.1.2 p.2 p'.2 ch.time t ∧
          ∃ z : ℂ, ‖z‖ = 1 ∧ ch.chart z = p'.1.2 := by
  have := P471.K_probability hs
  have : IsProbabilityMeasure (levelLaw c) := P202.isProbability_gff Lib.N31_1Fin.dwin_adm c
  let f : S05.D → ℂ × ℂ × ℂ := fun p =>
    (p.2, boundaryLabel p.1.2.2 p.2 v, boundaryLabel p.1.2.2 p.2 u)
  have hf : Measurable f := measurable_snd.prodMk
    ((P91.measurable_mark v).snd.prodMk (P91.measurable_mark u).snd)
  have hν : TwoTargets ((K 2 s).map f) := by
    refine ⟨(Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance,
      (ae_map_iff hf.aemeasurable measurableSet_twoTargets).mpr ?_⟩
    filter_upwards [K_parent_boundary hs] with p hp
    exact ⟨label_goodMarks hs hp.2.2.1 hp.2.2.2 hv, label_goodMarks hs hp.2.2.1 hp.2.2.2 hu,
      fun he => hne (label_injective hs hp.2.2.1 hp.2.2.2 ⟨hv.1.le, hv.2⟩ ⟨hu.1.le, hu.2⟩ he)⟩
  have h := hfork c _ hν
  have he : ((K 2 s).prod (levelLaw c)).map (Prod.map f id) =
      ((K 2 s).map f).prod (levelLaw c) := by
    rw [← Measure.map_prod_map (K 2 s) (levelLaw c) hf measurable_id, Measure.map_id]
  rw [← he] at h
  filter_upwards [ae_of_ae_map (hf.prodMap measurable_id).aemeasurable h] with w hw
  obtain ⟨n, ch, h1, h2, -, t, h3, h4⟩ := hw
  exact ⟨n, ch, h1, h2, t, h3, _, h4.1.2.1, h4.2.1⟩

/-- The states at the jump times are good, and their splits are the values of the stored path. -/
theorem fixed_jump_states (hread : CriticalReadout_measurable) (htransport : Q13_transport)
    {s u : ℝ} (hs : 0 < s) (hu : u ∈ Ioo (0 : ℝ) 1)
    (hG : GoodComparisonSplit (s * u, s * (1 - u))) (c : ℝ) :
    ∀ᵐ w ∂(K 2 s).prod (levelLaw c), ∀ j,
      IsJump (branchPath (cutReadout 2 (labelSample c u w))) j →
      ∃ b, (cutReadout 2 (labelSample c u w)).exploration.remaining j.1 = some b ∧
        P114.Reg b.disk.1.2.2 ∧
        P472.sp (b.disk, b.target) = (cutReadout 2 (labelSample c u w)).exploration.lengths.val j.1 := by
  have hz : (s * u, s * (1 - u)) ∈ F04.positiveQuadrant :=
    ⟨mul_pos hs hu.1, mul_pos hs (sub_pos.2 hu.2)⟩
  have := P471.cutLaw_probability hz
  refine fixed_sample_ae htransport hs hu c (R := fun p => ∀ j,
    IsJump (branchPath (cutReadout 2 p)) j →
      ∃ b, (cutReadout 2 p).exploration.remaining j.1 = some b ∧ P114.Reg b.disk.1.2.2 ∧
        P472.sp (b.disk, b.target) = (cutReadout 2 p).exploration.lengths.val j.1) ?_
  filter_upwards [ae_post_regular_all_jumps (hread _ hz).1 hG.2.2 (hG.2.1.mono fun _ h => h.1)
      (hG.2.1.mono fun _ h => h.2.2.1) (hG.2.1.mono fun _ h => h.2.2.2),
    P472.all_states (hread _ hz).1 hG.2.2 (hG.2.1.mono fun _ h => ⟨h.2.2.1, h.1, h.2.2.2⟩),
    hG.2.1] with p h1 h2 h3 j hj
  obtain ⟨b, hb, hr⟩ := h1 j hj
  obtain ⟨n, ⟨ch, k1, k2, -⟩, -⟩ := h3.2.2.1.2 j hj
  obtain ⟨b', hb', -, hs'⟩ := h2.2 n ch k1 (k2 ▸ hj.2.1)
  rw [k2] at hb' hs'
  obtain rfl : b' = b := Option.some.inj (hb'.symm.trans hb)
  exact ⟨b', hb, hr, hs'⟩

/-- The comparison for two fixed labels. -/
theorem fixed_comparison (hcrit : CritMap_exists) (hread : CriticalReadout_measurable)
    (htransport : Q13_transport) (hdense : Q13_dense) (hfork : Q13_fork) (hpath : Q15_path) (happroach : Q17_approach) {s u v : ℝ} (hs : 0 < s)
    (hu : u ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1) (huv : u < v)
    (hG : GoodComparisonSplit (s * v, s * (1 - v))) (c : ℝ) :
    ∀ᵐ w ∂(K 2 s).prod (levelLaw c),
      let p := labelSample c u w
      let b := branchPath (cutReadout 2 (labelSample c v w))
      ∃ t r : ℝ≥0, r < t ∧ (r : ℝ≥0∞) < duration 2 p.1 p.2 ∧ (t : ℝ≥0∞) < b.1 ∧
        min (b.2.val t).1 (b.2.val t).2 ≤ s * (v - u) ∧
        ‖completedLengths p r‖ ≤ ‖b.2.val t‖ + ‖Function.leftLim b.2.val t‖ + 2 * s * (v - u) := by
  have hz : (s * v, s * (1 - v)) ∈ F04.positiveQuadrant :=
    ⟨mul_pos hs hv.1, mul_pos hs (sub_pos.2 hv.2)⟩
  filter_upwards [fork_labels hfork hs hu hv huv.ne' c, fixed_marks hs hu c, fixed_marks hs hv c,
    fixed_gen hcrit htransport hs hu c, fixed_gen hcrit htransport hs hv c,
    fixed_toured htransport hs hu c, fixed_toured htransport hs hv c, fixed_collar_data hs hv c,
    fixed_sample_ae htransport hs hv c hG.2.1, fixed_jump_states hread htransport hs hv hG c,
    fixed_sample_ae htransport hs hv c (cutLaw_late hcrit hdense hz),
    fixed_sample_ae htransport hs hv c (cutLaw_rich hcrit hdense hz),
    fixed_completed_ae hcrit hdense hpath happroach htransport hs hu c]
    with w h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  obtain ⟨n, ch, k1, k2, t0, k3, z, hz1, hz2⟩ := h1
  obtain ⟨c1, c2, c3, c4, -, -⟩ := h8
  set ν := P104.LM 2 (parentHalf (labelSample c v w).1) with hν
  have ev : (labelSample c v w).1.2 = boundaryLabel ν w.1.2 v := by rw [← c2]; rfl
  have eu : (labelSample c u w).1.2 = boundaryLabel ν w.1.2 u := by rw [← c2]; rfl
  have hroot : lab ν (labelSample c v w).1.2 s false (s * v) = (labelSample c v w).1.1.2 := by
    unfold lab
    rw [ev, P114.label_add hs c3 c4]
    have : v + (if false = true then s * v else -(s * v)) / s = 0 := by
      simp only [Bool.false_eq_true, ite_false]; field_simp; ring
    rw [this, P114.label_zero]; rfl
  have hlab : (labelSample c u w).1.2 = lab ν (labelSample c v w).1.2 s false (s * (v - u)) := by
    unfold lab
    rw [ev, P114.label_add hs c3 c4, eu]
    congr 1
    simp only [Bool.false_eq_true, ite_false]; field_simp; ring
  obtain ⟨t, a3, a4, a, ha, hcmp⟩ := comparison (d := (labelSample c v w).1)
    (d' := (labelSample c u w).1) (g := (labelSample c v w).2) (g' := (labelSample c u w).2)
    h3 h2 rfl rfl h5 h4 h7 h6 h9.1 h9.2.2.1 h9.2.2.2 h11 h12 h10 c1 hs c3
    (m := s * v) (q := s * (v - u)) (mul_pos hs (sub_pos.2 huv))
    (mul_lt_mul_of_pos_left (by linarith [hu.1]) hs) (by nlinarith [hv.2]) hroot hlab k1 k2 k3 hz1 hz2
  -- a time just before the cut at which both paths have their raw splits
  obtain ⟨r, ⟨hrt, hr1, hr2⟩, har⟩ := ((frequently_after ha ((stored_ae (regular_ne h9.1)).and h13)).and_eventually
    self_mem_nhdsWithin).exists
  have hr0 : (0 : ℝ) < r := NNReal.coe_pos.2 (zero_le.trans_lt har)
  rw [Real.toNNReal_coe] at hr1 hr2
  obtain ⟨a2, a5⟩ := hcmp r har hrt (hr1 hr0 ((ENNReal.coe_lt_coe.2 hrt).trans a3))
  exact ⟨t, r, hrt, a2, a3, a4, by rw [hr2 hr0 a2, mul_assoc]; exact a5⟩

/-- **The nearby target is separated at a negative jump, where one side is short.** -/
theorem Gap1_of : CriticalFK.P471.Gap1 := by
  intro hcrit hread htransport hdense hfork h15 h14 h17 s u hs hu c
  have hS : ForSplits GoodComparisonSplit := fun s hs => by
    filter_upwards [h15 s hs, h14 s hs] with v h1 h2
    exact ⟨h1.1, h1.2, h2⟩
  obtain ⟨v, hv, hvu⟩ := forSplits_sequence hS hs hu
  refine ⟨v, hv, hvu, ae_all_iff.2 fun n => ?_⟩
  have h := hv.2
  rw [ae_dirac_eq] at h
  have hn := (show _ from h : 0 < s ∧ 0 < u ∧ u < 1 ∧ (∀ n, 0 < v n ∧ v n < 1 ∧ v n ≠ u) ∧ _).2.2.2.1 n
  exact fixed_comparison hcrit hread htransport hdense hfork h15 h17 hs hu ⟨hn.1, hn.2.1⟩ (hvu n).1 (hvu n).2 c

#print axioms Gap1_of
end CriticalFK.P750
