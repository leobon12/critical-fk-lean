import CriticalFK.P204Complement
import IGBlueprint.Lib.N12_2FinCut
import IGBlueprint.Lib.N8_4FinTail
import IGBlueprint.Lib.N15_1Gaps

/-! Geometry of nonterminal extensions. Constant initial cuts are included. -/
noncomputable section
open Set Filter Topology
open IGBlueprint hiding Wall
namespace CriticalFK.P204
open S10

theorem properPrefix_parameter {c a : Curve} (hp : a.Prefix c) (hne : a ≠ c) :
    ∃ t : ℝ, 0 ≤ t ∧ t < 1 ∧ a = c.part 0 t := by
  obtain ⟨t, ht, he⟩ := hp
  refine ⟨t, ht.1, lt_of_le_of_ne ht.2 ?_, he.symm⟩
  intro h
  exact hne (he.symm.trans (h ▸ Lib.N1_1.part_zero_one c))

/-- A nonterminal prefix may be constant, but its remaining tail is simple. -/
theorem properPrefix_after_simple {c a : Curve} (hc : c.Simple)
    (hp : a.Prefix c) (hne : a ≠ c) : (c.after a).Simple := by
  obtain ⟨t, ht, ht', rfl⟩ := properPrefix_parameter hp hne
  rw [Lib.N12_2Fin.after_part hc ⟨ht, ht'.le⟩]
  exact Lib.N4_5B.simple_part hc ht ht' le_rfl

/-- Extending along an arm whose interior avoids the past preserves
simplicity, even if the extension has zero length. -/
theorem join_initialPart_simple {a c : Curve} (ha : a.Simple) (hc : c.Simple)
    (he : a.finish = c.start) (hd : c.openTrace ⊆ a.traceᶜ)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) : (a.join (c.part 0 t)).Simple := by
  have hm : a.finish = (c.part 0 t).start := by
    rw [Lib.N31_6.start_part]
    exact he
  rcases ht.eq_or_lt with h0 | h0
  · rw [← h0, Lib.N7_3Fin.part_same]
    change (a.join (Curve.const c.start)).Simple
    rw [← he, Lib.N8_4Fin.join_const]
    exact ha
  · refine Lib.N7_3Fin.simple_join hm ha
      (Lib.N4_5B.simple_part hc le_rfl h0 ht'.le) ?_
    intro z hza hzc
    rw [Lib.N15_1.trace_part c le_rfl ht ht'.le] at hzc
    obtain ⟨u, hu, rfl⟩ := hzc
    rcases hu.1.eq_or_lt with hu0 | hu0
    · rw [← hu0, Lib.N31_6.start_part]
    · exact (hd ⟨u, ⟨hu0, hu.2.trans_lt ht'⟩, rfl⟩ hza).elim

/-- The future's interior is in the slit complement of the entire retained
extension, not merely of the initial arc. -/
theorem tail_initialPart_in_slit {a c : Curve} (hc : c.Simple)
    (he : a.finish = c.start) (hd : c.openTrace ⊆ a.traceᶜ)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) :
    (c.part t 1).openTrace ⊆ (a.join (c.part 0 t)).traceᶜ := by
  have hm : a.finish = (c.part 0 t).start := by
    rw [Lib.N31_6.start_part]
    exact he
  rw [Lib.N15_1.openTrace_part' hc ht ht' le_rfl, Lib.N7_3Fin.trace_join hm,
    Lib.N15_1.trace_part c le_rfl ht ht'.le]
  rintro _ ⟨u, hu, rfl⟩ (hza | ⟨v, hv, heq⟩)
  · exact hd ⟨u, ⟨ht.trans_lt hu.1, hu.2⟩, rfl⟩ hza
  · have := hc ⟨hv.1, hv.2.trans ht'.le⟩
      ⟨ht.trans hu.1.le, hu.2.le⟩ heq
    linarith [hv.2, hu.1]

theorem trace_initialPart_tail (c : Curve) {t : ℝ} (ht : t ∈ unitInterval) :
    (c.part 0 t).trace ∪ (c.part t 1).trace = c.trace := by
  rw [Lib.N15_1.trace_part c le_rfl ht.1 ht.2,
    Lib.N15_1.trace_part c ht.1 ht.2 le_rfl, ← image_union]
  have h : Icc (0 : ℝ) t ∪ Icc t 1 = unitInterval := by
    ext u
    constructor
    · rintro (hu | hu)
      · exact ⟨hu.1, hu.2.trans ht.2⟩
      · exact ⟨ht.1.trans hu.1, hu.2⟩
    · intro hu
      rcases le_total u t with hut | htu
      · exact Or.inl ⟨hu.1, hut⟩
      · exact Or.inr ⟨htu, hu.2⟩
  rw [h]
  rfl

/-- Geometric support of the stopped complementary arm. These are
deterministic facts; the SLE law identification is a separate obligation. -/
theorem stopped_complement_geometry {W : Wall} (hW : W.Valid) {a : Curve}
    (ha : DirectedOn W a) {S : PrefixStop} (hS : S.Valid)
    (hlive : complementaryArm W a ∈ S.live) :
    let c := complementaryArm W a
    let e := a.join (S.cut c)
    let f := c.after (S.cut c)
    e.Simple ∧ f.Simple ∧ e.start = a.start ∧ f.start = e.finish ∧
      f.finish = e.start ∧ f.trace ∪ e.trace = W.loop.trace ∧
      f.openTrace ⊆ e.traceᶜ := by
  have hc := complementaryArm_simple hW ha
  have hs := complementaryArm_spec hW ha
  have hd := complementaryArm_in_slit hW ha
  obtain ⟨t, ht, ht', hcut⟩ := properPrefix_parameter
    (hS.2.2 _ hlive.1).1 hlive.2
  dsimp only
  rw [hcut, Lib.N12_2Fin.after_part hc ⟨ht, ht'.le⟩]
  have hm : a.finish = ((complementaryArm W a).part 0 t).start := by
    rw [Lib.N31_6.start_part]
    exact hs.2.1.symm
  refine ⟨join_initialPart_simple (directedOn_simple hW ha) hc hs.2.1.symm hd ht ht',
    Lib.N4_5B.simple_part hc ht ht' le_rfl, Lib.N31_6.start_join hm, ?_, ?_, ?_,
    tail_initialPart_in_slit hc hs.2.1.symm hd ht ht'⟩
  · rw [Lib.N31_6.start_part, Lib.N31_6.finish_join hm, Lib.N31_6.finish_part]
  · rw [Lib.N31_6.finish_part, Lib.N31_6.start_join hm]
    exact hs.2.2.1
  · rw [Lib.N7_3Fin.trace_join hm, union_comm a.trace,
      ← union_assoc, union_comm ((complementaryArm W a).part t 1).trace,
      trace_initialPart_tail _ ⟨ht, ht'.le⟩]
    exact hs.2.2.2.1

end CriticalFK.P204
