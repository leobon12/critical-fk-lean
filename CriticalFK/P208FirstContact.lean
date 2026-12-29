import CriticalFK.P205Side
import CriticalFK.P208LocalGerms
import CriticalFK.P208Contact
import CriticalFK.P208Arms
import Mathlib.Topology.Order.Compact

noncomputable section
open MeasureTheory Set Filter Topology
open IGBlueprint hiding Wall
namespace CriticalFK.P208
open S10

/-- A continuous path starting on one side has a first boundary contact
before any interior time at which it meets the boundary. -/
theorem first_hit_twoSides {T A B : Set Sph} (hs : P209.TwoSides T A B)
    (hT : IsClosed T) (b : Curve) (hstart : b.start ∈ A)
    {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) (hhit : b.run v ∈ T) :
    ∃ t ∈ Ioo (0 : ℝ) 1, b.run t ∈ T ∧ ∀ u ∈ Ioo (0 : ℝ) t, b.run u ∈ A := by
  let H : Set ℝ := Icc 0 v ∩ b.run ⁻¹' T
  have hc : IsCompact H := isCompact_Icc.inter_right
    (hT.preimage (Lib.N17_2Window.continuous_run b))
  obtain ⟨t, htH, htmin⟩ := hc.exists_isLeast ⟨v, ⟨⟨hv.1.le, le_rfl⟩, hhit⟩⟩
  have ht0 : 0 < t := lt_of_le_of_ne htH.1.1 (by
    intro he
    exact hs.disjA.le_bot ⟨hstart, by simpa only [mem_preimage, ← he, Curve.start] using htH.2⟩)
  refine ⟨t, ⟨ht0, htH.1.2.trans_lt hv.2⟩, htH.2, ?_⟩
  intro u hu
  have hdis : Disjoint (b.run '' Icc 0 u) T := by
    apply disjoint_left.mpr
    rintro z ⟨r, hr, rfl⟩ hz
    have hrH : r ∈ H := ⟨⟨hr.1, hr.2.trans (hu.2.le.trans htH.1.2)⟩, hz⟩
    exact (not_lt_of_ge (htmin hrH)) (hr.2.trans_lt hu.2)
  have hconn : IsPreconnected (b.run '' Icc 0 u) :=
    isPreconnected_Icc.image _ (Lib.N17_2Window.continuous_run b).continuousOn
  rcases hs.side_of hconn hdis with hA | hB
  · exact hA ⟨u, ⟨hu.1.le, le_rfl⟩, rfl⟩
  · exact (hs.disj.le_bot ⟨hstart, hB ⟨0, ⟨le_rfl, hu.1.le⟩, rfl⟩⟩).elim

/-- A complementary arm meeting a valid outer wall creates the exact
first-contact event tested by L6.4. -/
theorem firstContact_of_arm_meeting {x : DoubleSample} (hW : x.outer.Valid)
    (s : Side) (hstart : x.arm.start ∈ x.outer.side s)
    (hfinish : x.arm.finish ∈ x.outer.side s)
    (hmeet : (x.arm.trace ∩ x.outer.loop.trace).Nonempty) : FirstContact x s := by
  obtain ⟨z, ⟨t, ht, rfl⟩, hz⟩ := hmeet
  obtain ⟨B, hs⟩ := P205.side_twoSides hW s
  have ht0 : 0 < t := lt_of_le_of_ne ht.1 (by
    intro he
    exact hs.disjA.le_bot ⟨hstart, by simpa only [← he, Curve.start] using hz⟩)
  have ht1 : t < 1 := lt_of_le_of_ne ht.2 (by
    intro he
    exact hs.disjA.le_bot ⟨hfinish, by simpa only [he, Curve.finish] using hz⟩)
  obtain ⟨v, hv, hhit, hbefore⟩ :=
    first_hit_twoSides hs (loop_trace_closed x.outer) x.arm hstart ⟨ht0, ht1⟩ hz
  exact ⟨v, hv.1, hv.2, hhit, hbefore⟩

/-- A proper observed arc lying in one side leaves every intersection with
the outer loop to its complementary arm. End contacts cannot be artificial. -/
theorem firstContact_of_properArc {J : AuxiliaryField} {W V : Wall}
    (hW : W.Valid) (hV : V.Valid) {B : Window} {a : ArcData}
    (ha : ProperArc B V a.arc) (s : Side)
    (hside : a.arc.trace ⊆ W.side s)
    (hmeet : (V.loop.trace ∩ W.loop.trace).Nonempty) :
    FirstContact (J, W, V, a) s := by
  have hs := complementaryArm_spec hV ha.2.2.1
  apply firstContact_of_arm_meeting (x := (J, W, V, a)) hW s
  · change (complementaryArm V a.arc).start ∈ W.side s
    rw [hs.2.1]
    exact hside ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  · change (complementaryArm V a.arc).finish ∈ W.side s
    rw [hs.2.2.1]
    exact hside ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  · obtain ⟨z, hzV, hzW⟩ := hmeet
    rw [← hs.2.2.2.1] at hzV
    rcases hzV with hb | ha
    · exact ⟨z, hb, hzW⟩
    · obtain ⟨_, htwo⟩ := P205.side_twoSides hW s
      exact (htwo.disjA.le_bot ⟨hside ha, hzW⟩).elim

end CriticalFK.P208
