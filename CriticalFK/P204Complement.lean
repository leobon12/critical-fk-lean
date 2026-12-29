import CriticalFK.P204Boundary
import IGBlueprint.Lib.N15_8FinArc

/-! The complementary arm is uniquely determined by the observed arc and
the parent loop trace. Its selection introduces no additional choice. -/
noncomputable section
open Set Filter Topology
open IGBlueprint hiding Wall
namespace CriticalFK.P204
open S10

theorem complementary_trace {a b : Curve} (ha : a.Simple)
    (h0 : b.start = a.finish) (h1 : b.finish = a.start)
    (hd : Disjoint a.openTrace b.openTrace) :
    b.trace = (b.trace ∪ a.trace) \ a.openTrace := by
  have hend : ∀ z ∈ a.openTrace, z ≠ a.start ∧ z ≠ a.finish := by
    intro z hz
    rw [Lib.N9_3Fin.openTrace_simple ha] at hz
    simpa only [mem_insert_iff, mem_singleton_iff, not_or] using hz.2
  ext z
  constructor
  · intro hz
    refine ⟨Or.inl hz, fun hz' => ?_⟩
    rcases Lib.N9_3Fin.trace_split b hz with hz | rfl | rfl
    · exact hd.le_bot ⟨hz', hz⟩
    · exact (hend _ hz').2 h0
    · exact (hend _ hz').1 h1
  · rintro ⟨hz | hz, hn⟩
    · exact hz
    · rcases Lib.N9_3Fin.trace_split a hz with hz | rfl | rfl
      · exact (hn hz).elim
      · rw [← h1]; exact Lib.N15_8Fin.finish_mem b
      · rw [← h0]; exact Lib.N15_8Fin.start_mem b

theorem complementary_unique {a b c : Curve} (ha : a.Simple)
    (hb : b.Simple) (hc : c.Simple)
    (hb0 : b.start = a.finish) (hb1 : b.finish = a.start)
    (hc0 : c.start = a.finish) (hc1 : c.finish = a.start)
    (ht : b.trace ∪ a.trace = c.trace ∪ a.trace)
    (hdb : Disjoint a.openTrace b.openTrace)
    (hdc : Disjoint a.openTrace c.openTrace) : b = c := by
  apply Lib.N15_8Fin.ext_trace hb hc (hb0.trans hc0.symm)
  rw [complementary_trace ha hb0 hb1 hdb, ht,
    ← complementary_trace ha hc0 hc1 hdc]

theorem complementaryArm_trace {W : Wall} (hW : W.Valid) {a : Curve}
    (ha : DirectedOn W a) :
    (complementaryArm W a).trace = W.loop.trace \ a.openTrace := by
  have h := complementaryArm_spec hW ha
  rw [complementary_trace (directedOn_simple hW ha) h.2.1 h.2.2.1 h.2.2.2.2,
    h.2.2.2.1]

theorem complementaryArm_eq_of_trace {W V : Wall}
    (hW : W.Valid) (hV : V.Valid) {a : Curve}
    (hWa : DirectedOn W a) (hVa : DirectedOn V a)
    (ht : W.loop.trace = V.loop.trace) :
    complementaryArm W a = complementaryArm V a := by
  apply Lib.N15_8Fin.ext_trace (complementaryArm_simple hW hWa)
    (complementaryArm_simple hV hVa)
  · exact (complementaryArm_spec hW hWa).2.1.trans
      (complementaryArm_spec hV hVa).2.1.symm
  · rw [complementaryArm_trace hW hWa, complementaryArm_trace hV hVa, ht]

end CriticalFK.P204
