import CriticalFK.P1718Piece
import CriticalFK.P650Plan
import CriticalFK.P201Loops
import CriticalFK.P460Trunk
import CriticalFK.P460LoopsMain

/-! P1718: **pieces are parts of the disk**, `P650.Gap2`. The redrawn disk `dsk w n` and the scaled disk `unit c` of the piece have the same class,
so the automorphism `P157.mv (unit c, dsk w n)` carries field, root, length and area of one to the other. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1718
open S04 (boundaryLabel CircleLength)
open P650 (Smp pc br path unit dsk cht rt law Fits)
open S05 (PinchDisk unitField)

variable {w : Smp} {n : ℕ} {c : PinchDisk S05.D}

/-- A field on the strip is known from its reading in the unit disk. -/
theorem strip_inj {h h' : S04.StripField} (e : S09.unitChart h = S09.unitChart h') : h = h' := by
  have key : ∀ k : S04.StripField, chg 2 quantumStrip S04.compactify (S09.unitChart k) = k := fun k => by
    unfold S09.unitChart
    rw [chg_comp 2 P189.conf_logUncayley P107.conf_compactify]
    have he : EqOn ((fun z => Complex.log (S04.uncayley z)) ∘ S04.compactify) id (points quantumStrip) := fun z hz => P107.expand_compactify hz
    exact (S03S2.chg_congr' 2 he k).trans (chg_id 2 k)
  rw [← key h, e, key h']

/-- **The piece on one sample.** -/
theorem fits_of (hP : Piece w.1.1 c) (hd : P158.Fine w.1.1.1) (hO : P475.OK (dsk w n)) (hk : P107.Ok (dsk w n))
    (hr : P107.root 2 (dsk w n) = rt w n) (h : pc w n = some c) : Fits w n c := by
  have hr' : P107.root 2 (unit c) = P107.root 2 (dsk w n) := by
    rw [hr]; unfold rt; rw [h]
  have hu : P107.Ok (unit c) := P157.root_bad hk hr'
  have hc : cht w n = c.chart ∘ P157.mv (unit c, dsk w n) := by unfold cht; rw [h]
  have hm := P157.mv_onto (unit c, dsk w n)
  have hf : MoT.Conf (cht w n) dWin dWin := by rw [hc]; exact hP.conf.comp hm.conf
  have hb : points dWin = Metric.ball (0 : ℂ) 1 := P189.points_disk
  have hi : cht w n '' Metric.ball 0 1 = c.chart '' Metric.ball 0 1 := by
    have := hm.2.image_eq
    rw [hb] at this
    rw [hc, image_comp, this]
  have hp2 : 0 < c.perimeter ^ 2 := pow_pos hP.per 2
  have hlog : Real.log (c.perimeter ^ 2) / 2 = Real.log c.perimeter := by rw [Real.log_pow]; push_cast; ring
  refine ⟨hP.per, hf, ?_, ⟨?_, ?_, ?_, scale_form hP.per hO.form⟩, fun t _ => ?_, ?_⟩
  · rw [hc]; exact hP.cont.comp (P157.mv_cont _) (P157.mv_closed _)
  · have := hf.diff; rwa [hb] at this
  · have := hf.inj; rwa [hb] at this
  · -- the field, compared in the unit disk
    have f1 : unitField 2 (dsk w n).1 = chg 2 dWin (P157.mv (unit c, dsk w n)) (unitField 2 (unit c).1) := P157.mv_field hu hk hr'
    have f2 : unitField 2 c.disk.1 = chg 2 dWin c.chart (unitField 2 w.1.1.1) := by rw [hP.disk]; exact P104.unit_pulled 2 _ hP.conf
    have sh : ∀ D : S04.DiskState, unitField 2 (S08.scaleDisk (c.perimeter ^ 2) D) = shift (unitField 2 D) (Real.log c.perimeter) := fun D => by
      rw [P494.scaleDisk_eq hp2, hlog]; exact P65.chg_shift 2 P189.conf_logUncayley _ _
    have f3 : unitField 2 (S08.scaleDisk (c.perimeter ^ 2) (dsk w n).1) = chg 2 dWin (cht w n) (unitField 2 w.1.1.1) := by
      rw [sh, f1, ← P65.chg_shift 2 hm.conf, ← sh, hP.back, f2, chg_comp 2 hP.conf hm.conf, hc]
    have f4 := P484.unitChart_cut hf w.1.1.1.1
    have f5 : S09.unitChart (S08.scaleDisk (c.perimeter ^ 2) (dsk w n).1).1 = S09.unitChart (chg 2 quantumStrip
        (fun z => Complex.log (S04.uncayley (cht w n (S04.compactify z)))) w.1.1.1.1) := f3.trans f4.symm
    exact strip_inj f5
  · obtain ⟨s, hs, hl⟩ := hO.len
    rw [hc, hP.label t]
    exact congrArg c.chart (label_eq hu hk hr' hs hl _)
  · rw [hi, hP.area hd]
    have e1 := (class_eq hu hk hr').2.1
    have hae := P107.ae_closed (P107.ok_supported hk).1
    have e2 : ((unit c).1.2.1 : Measure ℂ) = ((dsk w n).1.2.1 : Measure ℂ).map (P157.mv (unit c, dsk w n)) :=
      e1.trans (Measure.map_congr (hae.mono fun z hz => (mv_th _ _ hz).symm))
    have m1 : AEMeasurable (P157.mv (unit c, dsk w n)) ((dsk w n).1.2.1 : Measure ℂ) :=
      ⟨_, P88.measurable_autMap (th (unit c) (dsk w n)), hae.mono fun z hz => mv_th _ _ hz⟩
    have m2 := hP.aem hd
    have e3 : ((dsk w n).1.2.1 : Measure ℂ).restrict (Metric.ball 0 1) = ((dsk w n).1.2.1 : Measure ℂ) :=
      Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; exact hk.1.2.1)
    rw [e3, hc]
    congr 1
    rw [e2] at m2 ⊢
    exact AEMeasurable.map_map_of_aemeasurable m2 m1

/-- **`P650.Gap2`** from named statements of S44. -/
theorem Gap2_of (h1 : CriticalFK.S44.CritMap_exists) (h2 : CriticalFK.S44.TourUnique) (h3 : CriticalFK.S44.P5_3)
    (h4 : CriticalFK.S44.Q17_return) : CriticalFK.P650.Gap2 := by
  intro r
  have hR := P650.ae_always (P475.always_reg P201.U6_1a_new P460.Q13_trunk_of h1 h2 P463.Q13_transport_of
    (P460.Q13_loops_of P201.U6_1a_new) h3 h4)
  have hD : ∀ᵐ w ∂law, ∀ n, P475.OK (dsk w n) := by
    have := P650.split_prob r
    refine ae_all_iff.2 fun n => ?_
    have aX : AEMeasurable (fun w => (path w, dsk w)) law := r.1.prodMk (AEMeasurable.of_eval (P650.dsk_meas r))
    have q : ∀ᵐ x ∂law.map (fun w => (path w, dsk w)), P475.OK (x.2 n) := by
      rw [P650.disks_of r]
      exact ((measurePreserving_eval_infinitePi (fun _ : ℕ => S05.K 2 1) n).comp measurePreserving_snd).quasiMeasurePreserving.ae
        (P475.ae_OK one_pos)
    exact ae_of_ae_map aX q
  filter_upwards [hR, P650.disk_ae (P158.K_fine one_pos), hD, P650.class_ae r] with w a b d e n c h
  obtain ⟨m, hm⟩ := pc_kid h
  exact fits_of (piece_of a hm) b (d n) (e n).1 (e n).2 h

end CriticalFK.P1718
