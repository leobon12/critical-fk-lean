import CriticalFK.P2072Down
import CriticalFK.P1862Close
import CriticalFK.P2006Plan
import CriticalFK.P1552Glue
import CriticalFK.K13OneLaw
import CriticalFK.P460Trunk

/-! P2072: **the callers which the tour visits are the active ones** (`P2006.Gap1`). The facts of `Room` hold for almost every tour (`room_ae`), then
`visited_iff`. The hypotheses are named earlier statements. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical
namespace CriticalFK.P2072
open K13 P1832 P1862 P1901 P1864

/-- The earlier statements which are used. -/
theorem room_ae (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9) (h61 : CriticalFK.S10.P6_1)
    (hsg : CriticalFK.S43.U6_1a_signs)
    (hl : CriticalFK.S10.P5_7_line) (ha : CriticalFK.S07.P5_7a) (h53 : CriticalFK.S44.P5_3) (hm : CriticalFK.S44.P5_3_mixed)
    (hd : CriticalFK.S44.Q13_dense) (hk : CriticalFK.S44.Q17_clock) (hf : CriticalFK.S44.Q13_fork)
    (q6 : CriticalFK.S44.CriticalReadout_measurable) (q7 : CriticalFK.S44.Q17_law) : P1862.Typical Room := by
  have hG : P1862.Typical Good := good_of P472.limit4
    (P1900.Gap1_of hC h9 h61 (P202.U6_1c_disk_of P201.U6_1a_new) P200.U6_1c_removal_of P201.U6_1a_new hsg) (P1901.Gap2_of hsg hC h61)
    (P1902.Gap3_of hC h61) (P1903.Gap4_of hl ha hm) (P1904.Gap5_of h53 hm hd hk hf)
    (P1905.Gap6_of P472.limit4 P201.U6_1a_new P201.U6_2a_full P221.L6_5_closed hl P1719.critMap ha P460.Q13_trunk_of (P460.Q13_loops_of P201.U6_1a_new)
      (P460.Q13_meet_of P201.U6_1a_new) hd hk q6 q7)
  intro Λ q hp hΛ hq
  filter_upwards [hG Λ q hp hΛ hq, facts_ae hC h61 hΛ hq, tame_met hC h61 hΛ hq, fulls_ae hC h61 hΛ hq, conn_ae hC h61 hΛ hq, halfs_ae hC h61 hΛ hq,
    halfConn_ae hC h61 hΛ hq, inn_ae hC h61 hΛ hq, mean_int_ae hC h61 hΛ hq, transfer P472.limit4 (whole_fresh hl ha hm) Λ q hp hΛ hq]
    with r a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, fun n hn => (a9 n hn).elim fun z hz => a10 n hn z hz⟩

/-- **FOUND.** -/
theorem Gap1_of (hF : CriticalFK.I01.FieldInputMeasurable) (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9) (h61 : CriticalFK.S10.P6_1)
    (hsg : CriticalFK.S43.U6_1a_signs)
    (hl : CriticalFK.S10.P5_7_line) (ha : CriticalFK.S07.P5_7a) (h53 : CriticalFK.S44.P5_3) (hm : CriticalFK.S44.P5_3_mixed)
    (hd : CriticalFK.S44.Q13_dense) (hk : CriticalFK.S44.Q17_clock) (hf : CriticalFK.S44.Q13_fork)
    (q6 : CriticalFK.S44.CriticalReadout_measurable) (q7 : CriticalFK.S44.Q17_law) : CriticalFK.P2006.Gap1 := by
  intro Ω _ x T F L hb q hq
  have iq := hq.markov
  have hin := hF .free Ω x hb.1 .marks (by decide)
  have i0 := hin.1
  have ip : IsProbabilityMeasure (I01.fieldInputLaw .marks x) := (Measure.isProbabilityMeasure_map_iff hin.2.2.1).2 i0
  have e := P599.map_compProd_pull (I01.fieldInputLaw .marks x) (q.comap Prod.fst measurable_fst) q measurable_fst.aemeasurable
    (ae_of_all _ fun u => rfl)
  have il : IsProbabilityMeasure (I01.inputLaw x) := by
    rw [← P1868.inputLaw_fst hF hb.1]; exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 ip
  have h : ∀ᵐ r ∂(I01.inputLaw x ⊗ₘ q), Room r :=
    room_ae hC h9 h61 hsg hl ha h53 hm hd hk hf q6 q7 _ q il (K13.surface_onSphere hb.1) hq
  rw [← P1868.inputLaw_fst hF hb.1, ← e] at h
  refine (ae_of_ae_map (f := fun s : P1552.Full => (s.1.1, s.2)) (p := fun r => Room r) (by fun_prop) h).mono fun w hw V hV n => ?_
  exact visited_iff hw hV.1 (fun a => (hV.2 a).2) n

end CriticalFK.P2072
#print axioms CriticalFK.P2072.Gap1_of
