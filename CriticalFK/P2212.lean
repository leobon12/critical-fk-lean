import CriticalFK.P2212List
import CriticalFK.P2212Law
import CriticalFK.P2074
import CriticalFK.P2076

/-! P2212: **`P2040.Gap7`** (finite list). X is covered by finitely many connected windows Q i, each in a chain Q i ⊂ Y i ⊂ Z i ⊂ W i ⊂ R i of windows in U; O lies in one chain and is disjoint from the
others. In each chain `hull_finite` lists what a route has found, `key_finite` lists the pasts in O, `regs_pools` the traces of the regions and of the large loops; `listed_of` puts them together. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2212
open CriticalFK.I01
open P1552
open P598 (Inside)
open P2006 (exists_room)

theorem gap7 (H : Named) : CriticalFK.P2040.Gap7 := by
  have hF := H.base.field
  have B := H.base.steps.base
  have sl : P2006.Slots := P2073.Gap2_of B.loops B.walls hF
  have pr : P2006.Pairs := P2074.Gap3_of B.loops B.walls
  have fr := H.frames
  have cr := P2077.Gap6_of hF sl pr fr (P2076.Gap5_of B.loops B.walls H.small hF)
  have inn := P2006.inner_classes hF sl pr fr
  have gl := P2211.gap6 H.base H.small
  intro P O₁ O₂ O X hP h12 h2O hOX cO₁ cO Ω _ x T F L hb q hq U hU κ hκ hK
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
  have tr : ∀ {A B C : Window}, Inside A B → Inside B C → Inside A C := fun h h' => ⟨h.1, h.2.trans (subset_closure.trans h'.2)⟩
  have hOU := tr hOX hXU
  have h1O := tr h12 h2O
  obtain ⟨O', b1, b2, b3⟩ := exists_room cO hOU
  obtain ⟨O'', b1', b2', b3'⟩ := exists_room b1 b3
  obtain ⟨O₂', d1, d2, d3⟩ := exists_room cO₁ h12
  have d4 : Inside O₂' U := tr d3 (tr h2O hOU)
  -- the chains
  obtain ⟨N, A, R, c1, c2, c3, c4, c5⟩ := H24.split hXU
  choose Q q1 q2 q3 using fun i => H24.hold (c4 i) (c2 i).1 (c2 i).2
  choose Y y1 y2 y3 using fun i => H24.hold (c4 i) (q3 i).1 (q3 i).2
  choose Z z1 z2 z3 using fun i => H24.hold (c4 i) (y3 i).1 (y3 i).2
  choose W w1 w2 w3 using fun i => H24.hold (c4 i) (z3 i).1 (z3 i).2
  choose R' r1 r2 r3 using fun i => exists_room (c4 i) (c3 i)
  have iQY : ∀ i, Inside (Q i) (Y i) := fun i => ⟨(q3 i).1, y2 i⟩
  have iYZ : ∀ i, Inside (Y i) (Z i) := fun i => ⟨(y3 i).1, z2 i⟩
  have iZW : ∀ i, Inside (Z i) (W i) := fun i => ⟨(z3 i).1, w2 i⟩
  have iYW : ∀ i, Inside (Y i) (W i) := fun i => tr (iYZ i) (iZW i)
  have sub : ∀ {A B : Window}, Inside A B → points A ⊆ points B := fun h => subset_closure.trans h.2
  have place : ∀ i, points O ⊆ points (W i) ∨ Disjoint (onSphere O) (onSphere (Z i)) := by
    rcases (points O).eq_empty_or_nonempty with h0 | h0
    · exact fun i => .inl (h0 ▸ empty_subset _)
    obtain ⟨i₀, hi₀⟩ := H24.one_part c1 c2 c5 cO h0 (sub hOX)
    have hA : ∀ i, points (A i) ⊆ points (Q i) := fun i => subset_closure.trans (q2 i)
    intro i
    by_cases hi : i = i₀
    · subst hi
      exact .inl ((show points O ⊆ points (A i) from hi₀).trans ((hA i).trans ((sub (iQY i)).trans (sub (iYW i)))))
    · refine .inr (disjoint_left.2 ?_)
      rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, e⟩
      obtain rfl := OnePoint.coe_injective e
      exact disjoint_left.1 (c5 i i₀ hi) (subset_closure (sub (z3 i) hb)) (subset_closure (sub (q3 i₀) (hA i₀ (hi₀ ha))))
  have a1 := onCopies_typical (κ := κ) (U := U) (fair_ae H Ω _ x T F L hb q hq)
  have a2 := fr P O₁ hP cO₁ Ω _ x T F L hb q hq U hU κ hκ hK
  have a3 := fr O₁ O h1O cO Ω _ x T F L hb q hq U hU κ hκ hK
  have a4 := fr O O' b2 b1 Ω _ x T F L hb q hq U hU κ hκ hK
  have a5 := cr O O' b2 b1 Ω _ x T F L hb q hq U hU κ hκ hK
  have a6 := inn O' O'' b2' b1' Ω _ x T F L hb q hq U hU κ hκ hK
  have a7 := regs_pools H hP cO₁ X Ω _ x T F L hb q hq U hU κ hκ hK
  have a8 := regs_pools H h1O cO X Ω _ x T F L hb q hq U hU κ hκ hK
  have a9 := regs_pools H d2 d1 X Ω _ x T F L hb q hq U hU κ hκ hK
  intro i5 a₀
  have e1 := fun i => cr (W i) (R i) (w3 i) (c4 i) Ω _ x T F L hb q hq U hU κ hκ hK
  have e2 := fun i => inn (R i) (R' i) (r2 i) (r1 i) Ω _ x T F L hb q hq U hU κ hκ hK
  have e3 := fun i => gl (Y i) (W i) (R i) (iYW i) (w3 i) (y1 i) (w1 i) Ω _ x T F L hb q hq U hU κ hκ hK
  have e4 := fun i => out_of B.loops B.walls H.small B.line H.curve B.clock (iYZ i) (z1 i) Ω _ x T F L hb q hq U hU κ hκ hK
  have e5 := fun i => fr (W i) (R i) (w3 i) (c4 i) Ω _ x T F L hb q hq U hU κ hκ hK
  have e6 := fun i => regs_pools H (iQY i) (y1 i) (R i) Ω _ x T F L hb q hq U hU κ hκ hK
  filter_upwards [a1, a2, a3, a4, a5, a6, a7, a8, a9, ae_all_iff.2 e1, ae_all_iff.2 e2, ae_all_iff.2 e3, ae_all_iff.2 e4, ae_all_iff.2 e5, ae_all_iff.2 e6] with l l1 l2 l3 l4 l5 l6 l7 l8 l9 k1 k2 k3 k4 k5 k6
  filter_upwards [l1, l2, l3, l4, l5, l6, l7, l8, l9, ae_all_iff.2 k1, ae_all_iff.2 k2, ae_all_iff.2 k3, ae_all_iff.2 k4, ae_all_iff.2 k5, ae_all_iff.2 k6]
    with ω G m2 m3 m4 m5 m6 m7 m8 m9 n1 n2 n3 n4 n5 n6 _
  have h1U := tr h1O hOU
  refine listed_of G (Q := Q) (sub hP) h12.1 cO₁ (sub d3) d3.1 ?_ (m7 h1U hXU) (m8 hOU hXU) (m9 d4 hXU) (fun M hM => ?_) fun M hM i => ?_
  · exact (show points X = _ from c1).subset.trans (iUnion_mono fun i => subset_closure.trans (q2 i))
  · exact key_finite G (sub hP) h12.1 (sub b2) ((m5 b3).and (m6 b3')) (m2 h1U).1 (m3 hOU).1 (m4 b3).1 hM
  · obtain ⟨M', g1, g2, g3⟩ := n4 i (tr (z3 i) (c3 i))
    exact hull_finite G (sub hP) h12.1 (sub (iQY i)) (sub (iYW i)) (sub (iZW i)) (sub (w3 i)) (sub (w3 i)) (q1 i) (y3 i).1 (place i)
      ((n1 i (c3 i)).and ((n2 i (r3 i)).and (n3 i (c3 i)))) (m2 h1U).1 (m3 hOU).1 (n5 i (c3 i)).1 hM g1 g2 g3 (n6 i (tr (y3 i) (c3 i)) (c3 i))

/-- **`P2040.Gap7`.** All hypotheses are named earlier statements. -/
theorem Gap7_of (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9) (h61 : CriticalFK.S10.P6_1) (h68 : CriticalFK.S10.L6_8)
    (hsg : CriticalFK.S43.U6_1a_signs) (hl : CriticalFK.S10.P5_7_line) (ha : CriticalFK.S07.P5_7a) (h1 : CriticalFK.S48.TreeExists)
    (h3 : CriticalFK.S48.FanTheorem) (p53 : CriticalFK.S07.P5_3) (p57 : CriticalFK.S07.P5_7_repaired) (h53 : CriticalFK.S44.P5_3) (hm : CriticalFK.S44.P5_3_mixed)
    (hd : CriticalFK.S44.Q13_dense) (hc : CriticalFK.S44.Q16_curve) (hk : CriticalFK.S44.Q17_clock) (hf : CriticalFK.S44.Q13_fork)
    (q6 : CriticalFK.S44.CriticalReadout_measurable) (q7 : CriticalFK.S44.Q17_law) : CriticalFK.P2040.Gap7 :=
  gap7 ⟨⟨P2161.steps_of hC h9 h61 (P202.U6_1c_disk_of P201.U6_1a_new) P200.U6_1c_removal_of hsg hl ha p53 p57 h53 hm hd hk hf q6 q7, h1, h3⟩, h68, hc⟩

end CriticalFK.P2212
#print axioms CriticalFK.P2212.Gap7_of
