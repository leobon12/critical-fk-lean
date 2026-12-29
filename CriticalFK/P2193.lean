import CriticalFK.P2193Main
import CriticalFK.P2024Plan
import CriticalFK.P1860Cut
import CriticalFK.P974SingleJumps

/-! P2193: **`Gap2_of`**. Almost every critical cut, for a random split, has the properties `Fair` (P2193Main). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2193
open S07 S09
open F04.Jumps (leftPath rightPath measurable_leftPath measurable_rightPath)

/-- The regularity behind L5.5a, for a random split. -/
theorem path_regular (h5 : S44.P5_3) {σ : Measure (ℝ × ℝ)} (hσ : S44.SplitLaw σ) : ∀ᵐ p ∂S44.cutMix σ, P143.Regular (branchPath (cutReadout 2 p)) := by
  have := P474.cutMix_prob hσ
  have hf := P474.cutMix_branchPath_aemeasurable h5 hσ
  have hl := P474.cutMix_path_law h5 hσ
  have : IsProbabilityMeasure (σ.bind cornerLaw) := by
    rw [← hl]; exact (Measure.isProbabilityMeasure_map_iff hf).2 inferInstance
  let G : Set CornerPath := {v | ∃ y : ℝ≥0 × ℝ≥0, (y.2 : ℝ≥0∞) < v.1 ∧ P143.PairBad (leftPath v.2).val (rightPath v.2).val y.1 y.2}
  have hG : NullMeasurableSet Gᶜ (σ.bind cornerLaw) := by
    refine NullMeasurableSet.compl ?_
    apply MoT.Pf.S18_N7m.nullMeasurableSet_proj (Y := ℝ≥0 × ℝ≥0) (σ.bind cornerLaw)
      (E := {p : CornerPath × (ℝ≥0 × ℝ≥0) | (p.2.2 : ℝ≥0∞) < p.1.1 ∧ P143.PairBad (leftPath p.1.2).val (rightPath p.1.2).val p.2.1 p.2.2})
    exact (measurableSet_lt measurable_snd.snd.coe_nnreal_ennreal measurable_fst.fst).inter
      (P143.meas_pairBad (measurable_leftPath.comp measurable_fst.snd) (measurable_rightPath.comp measurable_fst.snd) measurable_snd.fst measurable_snd.snd)
  have H : ∀ᵐ v ∂σ.bind cornerLaw, v ∈ Gᶜ := by
    apply P474.ae_bind_of_nullMeasurable (P165.measurable_cornerLaw P149.L5_1_of) hG
    filter_upwards [hσ.2] with z hz
    filter_upwards [P143.corner_good P149.L5_1_of.1 (P149.L5_1_of.2 z hz).1] with v hv
    rintro ⟨y, h1, h2⟩
    exact hv _ _ h1 h2
  rw [← hl] at H
  filter_upwards [ae_of_ae_map hf H] with p hp
  exact P143.regular_of fun s t ht hb => hp ⟨(s, t), ht, hb⟩

/-- The rim of a disk lies in its closure. -/
theorem rim_of {h : HField} {d : S05.MarkedD} {g : S05.Geometry} (S : P472.Smp h d g) (i : ℕ) (c : S05.PinchDisk S05.D)
    (hc : (cutReadout 2 (d, g)).exploration.offspring i = some c) (q : ℝ) : c.image q ∈ P2024.shut c := by
  have hC := P147.child_chart S.marks S.crit.gen.tame S.crit.gen.full0 hc
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 (show (S05.rawCut 2 d g i).map (S05.pinchChild 2 d g) = some c from hc)
  obtain ⟨-, -, h3, -⟩ := P112.pinch_run S.marks S.crit.gen.tame S.crit.gen.full0 hx
  have hy : (S05.pinchChild 2 d g x).prime q ∈ Metric.closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 (le_of_eq (P91.label_mem _ h3 _))
  rw [← closure_ball (0 : ℂ) one_ne_zero] at hy
  have hcont : ContinuousOn (S05.pinchChild 2 d g x).chart (closure (Metric.ball (0 : ℂ) 1)) := by
    rw [closure_ball (0 : ℂ) one_ne_zero]; exact hC.cont
  exact hcont.image_closure (mem_image_of_mem _ hy)

theorem fair_mix (h5 : S44.P5_3) (hx : S44.P5_3_mixed) (hl : S09.LabelInput_critical) (hd : S44.Q13_dense) (hc : S44.Q17_clock)
    {σ : Measure (ℝ × ℝ)} (hσ : S44.SplitLaw σ) : ∀ᵐ p ∂S44.cutMix σ, Fair (cutReadout 2 p) := by
  filter_upwards [P472.ae_smp (P474.critMap_exists_of h5) P460.Q13_trunk_of (P460.Q13_loops_of P201.U6_1a_new)
      (P460.Q13_meet_of P201.U6_1a_new) hd hc hσ, hx σ hσ, hl σ hσ, path_regular h5 hσ] with p ⟨h, g₀, S, e⟩ hm hL hR
  have e1 : cutReadout 2 p = cutReadout 2 (p.1, g₀) := P472.same_run e
  exact ⟨hL, hm.2.1, fun j hj => (P143.jump_clauses hL.1 hR j hj).1, fun j hj => (P143.jump_clauses hL.1 hR j hj).2.1, hm.2.2.2.2.1, hm.2.2.2.2.2, hm.2.2.1, hm.2.2.2.1,
    fun n c hn q => by rw [e1] at hn; exact rim_of S n c hn q⟩

/-- **Neighbours in one branch**, almost surely. The hypotheses are named statements (all proved). -/
theorem Gap2_of (h5 : S44.P5_3) (hx : S44.P5_3_mixed) (hl : S09.LabelInput_critical) (hd : S44.Q13_dense) (hc : S44.Q17_clock) : CriticalFK.P2024.Gap2 :=
  fun _ hσ => (fair_mix h5 hx hl hd hc hσ).mono fun _ h => h.neighbour

end CriticalFK.P2193

#print axioms CriticalFK.P2193.Gap2_of
