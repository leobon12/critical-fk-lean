import CriticalFK.P2211Class
import CriticalFK.P2211Law
import CriticalFK.P2040Plan
import CriticalFK.P2075

/-! P2211: **`P2040.Gap6`** (loops of two copies). Almost every copy is `Ok` (`ok_every`); the copies fall into finitely many classes with partners for the callers near O₁ (`pals_classes`, from
`P2006.Frames` and `K13.Knows`); two copies of one class have the same loops (`same_loops`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2211
open CriticalFK.I01
open P1552
open P598 (Inside)
open P2006 (Few Twins exists_room)

theorem gap6 (H : Named) (h68 : CriticalFK.S10.L6_8) : CriticalFK.P2040.Gap6 := by
  have hF := H.field
  have fr : P2006.Frames := P2075.Gap4_of H.steps.base.loops H.steps.base.walls h68 hF
  intro O₁ O X hO₁ hOX _ hO Ω _ x T F L hb q hq U hU κ hκ hK
  obtain ⟨p1, p2, p3, -⟩ := hF .free Ω x hb.1 .marks (by decide)
  have i1 : IsProbabilityMeasure x.primary.law := by
    rw [← p2]; exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 p1
  have i2 : IsProbabilityMeasure (fieldInputLaw .marks x) := (Measure.isProbabilityMeasure_map_iff p3).2 p1
  have i3 := hq.markov
  have i4 := hκ.1
  rcases Classical.em (Inside X U) with hXU | hXU
  swap
  · intro i5 a₀
    exact ae_of_all _ fun l => ae_of_all _ fun ω h => absurd h hXU
  have hOU : Inside O U := ⟨hOX.1, hOX.2.trans (subset_closure.trans hXU.2)⟩
  obtain ⟨O', b1, b2, b3⟩ := exists_room hO hOU
  obtain ⟨N, P, Q, c1, c2, c3, c4, -⟩ := H24.split hXU
  choose Q' d1 d2 d3 using fun i => exists_room (c4 i) (c3 i)
  choose Q'' e1 e2 e3 using fun i => exists_room (d1 i) (d3 i)
  have a1 := onCopies_typical (κ := κ) (U := U) (ok_every H hb.1 hq)
  have a2 := fr O₁ O hO₁ hO Ω _ x T F L hb q hq U hU κ hκ hK
  have a3 := fr O O' b2 b1 Ω _ x T F L hb q hq U hU κ hκ hK
  intro i5 a₀
  have a4 := fun i => fr (Q i) (Q' i) (d2 i) (d1 i) Ω _ x T F L hb q hq U hU κ hκ hK
  have a5 := fun i => fr (Q' i) (Q'' i) (e2 i) (e1 i) Ω _ x T F L hb q hq U hU κ hκ hK
  filter_upwards [a1, a2, a3, ae_all_iff.2 a4, ae_all_iff.2 a5, @hK i5] with l l1 l2 l3 l4 l5 l6
  filter_upwards [l1, l2, l3, ae_all_iff.2 l4, ae_all_iff.2 l5, l6] with ω m1 m2 m3 m4 m5 m6 _
  have hX : points X ⊆ ⋃ i, points (Q i) := (show points X = _ from c1).subset.trans (iUnion_mono fun i => subset_closure.trans (c2 i).2)
  have key := pals_classes (Q := Q) (Q' := Q') hX c4 (m2 hOU).1 (fun i => (m4 i (d3 i)).1) (fun i => (m5 i (e3 i)).2) (fun i => m6 _ _ (d2 i) (d3 i) (d1 i)) (m3 b3).2
  obtain ⟨M, c, hc⟩ := key
  exact ⟨M, c, fun s t e V V' hV hV' => same_loops (m1 s) (m1 t) hV hV' (subset_closure.trans hO₁.2) (subset_closure.trans hOX.2) (hc s t e)⟩

/-- **`P2040.Gap6`.** All hypotheses are named earlier statements. -/
theorem Gap6_of (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9) (h61 : CriticalFK.S10.P6_1) (h68 : CriticalFK.S10.L6_8)
    (hsg : CriticalFK.S43.U6_1a_signs) (hl : CriticalFK.S10.P5_7_line) (ha : CriticalFK.S07.P5_7a) (h1 : CriticalFK.S48.TreeExists)
    (h3 : CriticalFK.S48.FanTheorem) (p53 : CriticalFK.S07.P5_3) (p57 : CriticalFK.S07.P5_7_repaired) (h53 : CriticalFK.S44.P5_3) (hm : CriticalFK.S44.P5_3_mixed)
    (hd : CriticalFK.S44.Q13_dense) (hk : CriticalFK.S44.Q17_clock) (hf : CriticalFK.S44.Q13_fork) (q6 : CriticalFK.S44.CriticalReadout_measurable) (q7 : CriticalFK.S44.Q17_law) :
    CriticalFK.P2040.Gap6 :=
  gap6 ⟨P2161.steps_of hC h9 h61 (P202.U6_1c_disk_of P201.U6_1a_new) P200.U6_1c_removal_of hsg hl ha p53 p57 h53 hm hd hk hf q6 q7, h1, h3⟩ h68

end CriticalFK.P2211
#print axioms CriticalFK.P2211.Gap6_of
