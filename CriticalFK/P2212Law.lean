import CriticalFK.P2212State
import CriticalFK.P2072
import CriticalFK.P2073
import CriticalFK.P2075
import CriticalFK.P2038
import CriticalFK.P463Transport
import CriticalFK.P2209
import CriticalFK.P2160
import CriticalFK.P1552Glue

/-! P2212, part 5: **almost every copy is `Fair`**, and the finite lists of traces for the copies of a pool (`regs_pools`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2212
open CriticalFK.I01
open P1552
open P598 (Inside)
open P2006 (Few Twins exists_room)

/-- The earlier statements which are used. -/
structure Named : Prop where
  base : P2211.Named
  small : CriticalFK.S10.L6_8
  curve : CriticalFK.S44.Q16_curve

theorem Named.frames (H : Named) : P2006.Frames := P2075.Gap4_of H.base.steps.base.loops H.base.steps.base.walls H.small H.base.field

theorem fair_ae (H : Named) : P598.ForSurfaces fun _ _ x _ _ => ∀ q, K13.IsExploration q (inputLaw x) → ∀ᵐ w ∂K13.jointInput x q, Fair w := by
  intro Ω _ x T F L hb q hq
  have hF := H.base.field
  have B := H.base.steps.base
  have i1 := K13.surface_finite hb.1
  have hr := P2075.joint_ae B.loops B.walls H.small hF hb.1 hq
    (R := fun J => ∀ (d : S11.DepthReader) r C, S11.CanonicalCaller d J r C → P227.Fine ⊥ C.node.domain C.node.mean C.node.field)
    (P1896.fine_ae P201.U6_1a_new B.walls.1 B.walls.2.1 ⊥)
  filter_upwards [P2211.ok_every H.base hb.1 hq, P2073.Gap2_of B.loops B.walls hF Ω _ x T F L hb q hq, hr, tour_ae hF hb.1 hq,
    P2072.Gap1_of hF B.loops B.sides B.walls B.signs B.line B.branches B.cuts B.mixed B.dense B.clock B.fork B.readout B.law Ω _ x T F L hb q hq,
    P2038.Gap3_of B.loops B.walls B.line P463.Q13_transport_of H.curve B.clock Ω _ x T F L hb q hq, P2160.once_every H.base.steps.once hb.1 hq,
    P1992.lower hF hb.1 hq (P2209.starts_ae B.cuts B.dense B.clock hq)] with w a1 a2 a3 a4 a5 a6 a7 a8
  exact ⟨a1, a2, fun n hn => (a3.2 _ _ _ (a2 n hn).pres.1).1.1, a4, a5, a6, a7, fun n hn j k => by
    have h1 := a8 n j hn
    have h2 := a8 n k hn
    exact congrArg (K13.quantum w.2.1 n).embed (h1.trans h2.symm)⟩

/-- **Finitely many traces in X**, for all copies of a pool. -/
theorem regs_pools (H : Named) {K K' : Window} (hK : Inside K K') (cK : IsPreconnected (K' : Set ℂ)) (X : Window) :
    P2006.OnPools fun U ω => Inside K' U → Inside X U → (Regs K K' X ω).Finite := by
  have fr := H.frames
  have hF := H.base.field
  intro Ω _ x T F L hb q hq U hU κ hκ hK'
  obtain ⟨p1, p2, p3, -⟩ := hF .free Ω x hb.1 .marks (by decide)
  have i1 : IsProbabilityMeasure x.primary.law := by
    rw [← p2]; exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 p1
  have i2 : IsProbabilityMeasure (fieldInputLaw .marks x) := (Measure.isProbabilityMeasure_map_iff p3).2 p1
  have i3 := hq.markov
  have i4 := hκ.1
  rcases Classical.em (Inside X U) with hXU | hXU
  swap
  · intro i5 a₀
    exact ae_of_all _ fun l => ae_of_all _ fun ω _ h => absurd h hXU
  obtain ⟨N, P, Q, c1, c2, c3, c4, -⟩ := H24.split hXU
  choose Q' d1 d2 d3 using fun i => exists_room (c4 i) (c3 i)
  choose Q'' e1 e2 e3 using fun i => exists_room (d1 i) (d3 i)
  have a1 := onCopies_typical (κ := κ) (U := U) (P2211.ok_every H.base hb.1 hq)
  have a2 := fr K K' hK cK Ω _ x T F L hb q hq U hU κ hκ hK'
  intro i5 a₀
  have a4 := fun i => fr (Q i) (Q' i) (d2 i) (d1 i) Ω _ x T F L hb q hq U hU κ hκ hK'
  have a5 := fun i => fr (Q' i) (Q'' i) (e2 i) (e1 i) Ω _ x T F L hb q hq U hU κ hκ hK'
  filter_upwards [a1, a2, ae_all_iff.2 a4, ae_all_iff.2 a5, @hK' i5] with l l1 l2 l4 l5 l6
  filter_upwards [l1, l2, ae_all_iff.2 l4, ae_all_iff.2 l5, l6] with ω m1 m2 m4 m5 m6 hKU _
  have hX : points X ⊆ ⋃ i, points (Q i) := (show points X = _ from c1).subset.trans (iUnion_mono fun i => subset_closure.trans (c2 i).2)
  exact regs_finite m1 (doms_finite (Q := Q) (Q' := Q') hX c4 (m2 hKU).1 (fun i => (m4 i (d3 i)).1) (fun i => (m5 i (e3 i)).2) fun i => m6 _ _ (d2 i) (d3 i) (d1 i))

end CriticalFK.P2212
#print axioms CriticalFK.P2212.fair_ae
#print axioms CriticalFK.P2212.regs_pools
