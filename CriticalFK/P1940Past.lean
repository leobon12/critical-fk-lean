import CriticalFK.P1717
import CriticalFK.P1718Main
import CriticalFK.P1719Main
import CriticalFK.P1720Main
import CriticalFK.P660Good

/-! P1940, part 2: what is used of one step (`P650.law`). `fresh`: the fields of the pieces are independent of the disk, the place of the target, the path and
the disks and charts of the pieces (the disk is added to `P650.past`). `disks`: the disks of the pieces are independent of the place and the path. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1940
open S44 (levelLaw)
open P650
open P1720 (q0 e1 meas_e1 meas_q0 raw_law exists_ver gw_ae Gw e1_inj E1 fresh_through turns_law same_past fld_eq same_turn std_E1)

/-- What is known before the fields of the pieces, with the disk. -/
def past' (w : Smp) : S05.D × ((S07.CornerPath × (ℕ → S05.D)) × (ℕ → ℕ → ℂ)) := (w.1.1,past w)

theorem fresh' (hf : CriticalFK.S44.Q13_fresh) (hC : CriticalFK.S44.CritMap_exists) (hR : Roots) (hM : ChartsMeas) :
    law.map (fun w => (past' w,fld w)) = (law.map past').prod (Measure.infinitePi fun _ : ℕ => levelLaw 0) := by
  obtain ⟨V⟩ := exists_ver hC
  have := standard_smp
  have := standard_fld
  have := std_E1
  have ap : AEMeasurable past' law := measurable_fst.fst.aemeasurable.prodMk (past_meas hR hM)
  have af : AEMeasurable fld law := AEMeasurable.of_eval hM.1
  obtain ⟨w0, -⟩ := (gw_ae hC).exists
  let _ : Nonempty Smp := ⟨w0⟩
  have mq : Measurable fun w => e1 (q0 w) := meas_e1.comp meas_q0
  have hl : law.map (fun w => (e1 (q0 w), V.raw w)) = (law.map fun w => e1 (q0 w)).prod (Measure.infinitePi fun _ : ℕ => levelLaw 0) := by
    have h := congrArg (Measure.map (Prod.map e1 id)) (raw_law V hf)
    have h2 := Measure.map_prod_map (law.map q0) (Measure.infinitePi fun _ : ℕ => levelLaw 0) meas_e1 measurable_id
    rw [Measure.map_id, Measure.map_map meas_e1 meas_q0] at h2
    rw [Measure.map_map (meas_e1.prodMap measurable_id) (meas_q0.prodMk V.meas_raw), ← h2] at h
    exact h
  let s : E1 → Smp := Function.invFunOn (fun w => e1 (q0 w)) Gw
  have hs : ∀ w ∈ Gw, smp w = smp (s (e1 (q0 w))) ∧ P1720.ex w.2 = P1720.ex (s (e1 (q0 w))).2 := fun w hw => by
    have h : ∃ a ∈ Gw, (fun w => e1 (q0 w)) a = e1 (q0 w) := ⟨w, hw, rfl⟩
    exact e1_inj hw (Function.invFunOn_mem h) (Function.invFunOn_eq h).symm
  refine fresh_through mq.aemeasurable V.meas_raw.aemeasurable hl ap af (Ψ := fun e => past' (s e)) (R := fun e f n => P1720.turn (s e) n (f n))
    (fun e => turns_law (s e)) ?_ ?_
  · filter_upwards [gw_ae hC] with w hw
    exact Prod.ext (congrArg (fun p : P475.Cs => p.1.1) (hs w hw).1) (same_past (hs w hw).1 (hs w hw).2)
  · filter_upwards [gw_ae hC, V.ok_ae] with w hw hk
    funext n
    rw [fld_eq V hk n, same_turn (hs w hw).1 (hs w hw).2 n]

/-- The path is as the windows need it. -/
structure Fine (v : S07.CornerPath) : Prop where
  good : P660.PathGood v
  ranks : P660.AllRanks v
  rank : v ∈ P660.RankSet

/-- **One step.** -/
structure Known : Prop where
  roots : Roots
  fits : FitsAE
  charts : ChartsMeas
  start : ∀ᵐ w ∂law, S07.sidePath (path w) .left 0 = w.1.2.1
  fine : ∀ᵐ w ∂law, Fine (path w)
  fresh : law.map (fun w => (((w.1.1,w.1.2.1),past w),fld w)) =
    (law.map fun w => ((w.1.1,w.1.2.1),past w)).prod (Measure.infinitePi fun _ : ℕ => levelLaw 0)
  disks : law.map (fun w => ((w.1.2.1,path w),dsk w)) = (law.map fun w => (w.1.2.1,path w)).prod (Measure.infinitePi fun _ : ℕ => S05.K 2 1)

/-- A function of the known part may be added to it. -/
theorem add_known {Ω A B F : Type} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace F] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : Ω → A} {f : Ω → F} {π : Measure F} [IsProbabilityMeasure π] (ap : AEMeasurable p μ) (af : AEMeasurable f μ)
    (h : μ.map (fun w => (p w,f w)) = (μ.map p).prod π) {g : A → B} (mg : Measurable g) {q : Ω → B} (e : ∀ᵐ w ∂μ, q w = g (p w)) :
    μ.map (fun w => (q w,f w)) = (μ.map q).prod π := by
  have : IsProbabilityMeasure (μ.map p) := (Measure.isProbabilityMeasure_map_iff ap).2 inferInstance
  have h1 : μ.map q = (μ.map p).map g := by
    rw [AEMeasurable.map_map_of_aemeasurable mg.aemeasurable ap]; exact Measure.map_congr e
  have h2 : μ.map (fun w => (q w,f w)) = (μ.map fun w => (p w,f w)).map (Prod.map g id) := by
    rw [AEMeasurable.map_map_of_aemeasurable (mg.prodMap measurable_id).aemeasurable (ap.prodMk af)]
    exact Measure.map_congr (e.mono fun w hw => Prod.ext hw rfl)
  have h3 := Measure.map_prod_map (μ.map p) π mg measurable_id
  rw [Measure.map_id] at h3
  rw [h2, h, ← h3, h1]

theorem known_of (h1 : CriticalFK.S44.P5_3) (h2 : CriticalFK.S44.TourUnique) (h3 : CriticalFK.S44.Q13_fresh) (h4 : CriticalFK.S44.Q17_return)
    (h5 : CriticalFK.S44.Q17_clock) : Known := by
  have hC := P1719.critMap
  have r : Roots := P1717.Gap1_of h1 h2 h3 h4 h5
  have f : FitsAE := P1718.Gap2_of hC h2 h1 h4 r
  have m : ChartsMeas := P1719.Gap3_of r f
  have m0 : Measurable fun v : S07.CornerPath => S07.sidePath v .left 0 := P142.measurable_side .left 0
  have s : ∀ᵐ w ∂law, S07.sidePath (path w) .left 0 = w.1.2.1 := by
    filter_upwards [start_ae h1 r.1] with w hw
    exact congrArg Prod.fst hw
  have hp := split_prob r
  have pl : law.map path = S07.uniformSplitLaw 1 := by
    have e := congrArg (Measure.map Prod.fst) r.2.2
    rwa [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (r.1.prodMk (AEMeasurable.of_eval r.2.1)), Measure.map_fst_prod,
      measure_univ, one_smul] at e
  have ad : AEMeasurable dsk law := AEMeasurable.of_eval (dsk_meas r)
  refine ⟨r, f, m, s, ?_, ?_, ?_⟩
  · have k1 := P660.rankSet_ae
    rw [← pl] at k1
    filter_upwards [ae_of_ae_map r.1 k1, pres_inp.quasiMeasurePreserving.ae (P1717.reg_ae h5)] with w h3 h2
    have hc : S07.CornerRegular (path w) := h2.2
    refine ⟨P660.pathGood_of hc, P660.allRanks_of hc.2.1 (fun n hn m hm he => h3.1 n m hn hm he) fun hf => ?_, h3⟩
    obtain ⟨N, hN⟩ := hf.bddAbove
    obtain ⟨n, h4, h5⟩ := h3.2 (N + 1)
    exact absurd (hN h5) (by omega)
  · have ap : AEMeasurable past' law := measurable_fst.fst.aemeasurable.prodMk (past_meas r m)
    refine add_known ap (AEMeasurable.of_eval m.1) (fresh' h3 hC r m)
      (g := fun x => ((x.1,S07.sidePath x.2.1.1 .left 0),x.2)) ((measurable_fst.prodMk (m0.comp measurable_snd.fst.fst)).prodMk measurable_snd) ?_
    filter_upwards [s] with w hw
    exact Prod.ext (Prod.ext rfl hw.symm) rfl
  · refine add_known r.1 ad (by rw [disks_of r, pl]) (g := fun v => (S07.sidePath v .left 0,v)) (m0.prodMk measurable_id) ?_
    filter_upwards [s] with w hw
    exact Prod.ext hw.symm rfl

end CriticalFK.P1940
#print axioms CriticalFK.P1940.known_of
