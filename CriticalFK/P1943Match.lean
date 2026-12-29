import CriticalFK.P1943Fork
import CriticalFK.P1864Chart
import CriticalFK.P1718Main

/-! P1943: **from the cut disk to the redrawn disk.** The branch in the redrawn disk `dsk w n`, of length 1, with the field `fld w n`, is the branch in
the cut disk, in other units and seen through an automorphism of the disk. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1943
open P1854 S07 S05
open S04 (DiskAut autMap boundaryLabel CircleLength)
open P231 (GoodNode Match)

section
variable {A : DiskAut} {d d' : MarkedD} {J J' : Fld dWin}

theorem trunk_le (h : GoodNode 0 d J) (t : ℝ≥0) : ‖(S44.branchInField d 0 J).exploration.geometry.trunk t‖ ≤ 1 :=
  P100.trace_le h.sound.fin.fair h.marks _

/-- Corresponding inputs. -/
theorem follows_match (h : GoodNode 0 d J) (h' : GoodNode 0 d' J') (m : Match A d d' J J') :
    Follows 1 (autMap A) id 0 (S44.branchInField d' 0 J') (S44.branchInField d 0 J) := by
  have hi : ∀ z w : ℂ, ((z : ℂ) : OnePoint ℂ) = w → z = w := fun z w => OnePoint.coe_injective.eq_iff.1
  obtain ⟨e, k⟩ := P1864.branch_scalar h h' m (f := fun z => (z : OnePoint ℂ)) (f' := fun z => (autMap A z : OnePoint ℂ)) fun _ _ => rfl
  have h0 : ∀ u : ℝ≥0, 0 + (1 : ℝ).toNNReal * u = u := fun u => by rw [Real.toNNReal_one, one_mul, zero_add]
  refine ⟨?_, fun a u => ?_, fun u a hj => ?_, fun u a c hj hc => ?_⟩
  · rw [e, ENNReal.ofReal_one, one_mul, ENNReal.coe_zero, zero_add]
  · rw [h0, e, one_mul]
  · rw [h0]; exact hi _ _ (k u a (e ▸ hj)).1
  · rw [h0]
    have hj' : IsJump (branchPath (S44.branchInField d 0 J)) (u,a) := e ▸ hj
    obtain ⟨n, ⟨x, a1, a2, a3⟩, -⟩ := h.matched.2 _ hj'
    have hx := P474.jumpComponent_of_offspring h.matched a1 a3
    rw [show x.time = u from a2] at hx
    obtain ⟨b1, b2, b3⟩ := (k u a hj').2 x c hx hc
    refine ⟨x, hx, b2, b1, ?_⟩
    rw [image_id]
    have b3' : (fun z : ℂ => (z : OnePoint ℂ)) '' (x.chart '' Metric.ball 0 1) = (fun z : ℂ => (z : OnePoint ℂ)) '' (autMap A '' (c.chart '' Metric.ball 0 1)) := by
      rw [image_image (fun z : ℂ => (z : OnePoint ℂ)) (autMap A)]; exact b3
    exact (OnePoint.coe_injective.image_injective) b3'
end

section
variable {w : P650.Smp} {n : ℕ} {c : PinchDisk S05.D}
open P650 (dsk fld cht pc unit rt)

/-- What is known of the piece and of its redrawn disk. -/
structure Redrawn (w : P650.Smp) (n : ℕ) (c : PinchDisk S05.D) : Prop where
  piece : P1718.Piece w.1.1 c
  ok : P475.OK (dsk w n)
  cls : P107.Ok (dsk w n)
  root : P107.root 2 (dsk w n) = rt w n

theorem cht_eq (h : pc w n = some c) {z : ℂ} (hz : ‖z‖ ≤ 1) : cht w n z = c.chart (autMap (P1718.th (unit c) (dsk w n)) z) := by
  have hc : cht w n = c.chart ∘ P157.mv (unit c, dsk w n) := by unfold cht; rw [h]
  rw [hc]; exact congrArg c.chart (P1718.mv_th _ _ hz)

theorem match_of (R : Redrawn w n c) (h : pc w n = some c) (hs : S44.cutConst 0 c = 0) (q : ℝ) :
    Match (P1718.th (unit c) (dsk w n)) (freshMarked c.disk q) (freshMarked (scaled c.perimeter (dsk w n)) q)
      (pullAdd dWin c.chart (fun _ => 0) w.1.2.2) (fld w n) := by
  have hr' : P107.root 2 (unit c) = P107.root 2 (dsk w n) := by
    rw [R.root]; unfold rt; rw [h]
  have hu : P107.Ok (unit c) := P157.root_bad R.cls hr'
  have hm := P157.mv_onto (unit c, dsk w n)
  have hb : points dWin = Metric.ball (0 : ℂ) 1 := P189.points_disk
  have hp2 : 0 < c.perimeter ^ 2 := pow_pos R.piece.per 2
  have hlog : Real.log (c.perimeter ^ 2) / 2 = Real.log c.perimeter := by rw [Real.log_pow]; push_cast; ring
  have he : EqOn (P157.mv (unit c, dsk w n)) (autMap (P1718.th (unit c) (dsk w n))) (points dWin) := fun z hz => by
    rw [hb] at hz; exact P1718.mv_th _ _ (mem_ball_zero_iff.1 hz).le
  obtain ⟨c1, -, -⟩ := P1718.class_eq hu R.cls hr'
  obtain ⟨s, hs0, hl⟩ := R.ok.len
  have hy1 : ‖(dsk w n).2‖ = 1 := R.cls.1.1
  have hlab : ∀ t, ‖boundaryLabel ((dsk w n).1.2.2 : Measure ℂ) (dsk w n).2 t‖ ≤ 1 := fun t => (P91.label_mem _ hy1 _).le
  refine ⟨?_, ?_, c1, ?_⟩
  · have f1 : unitField 2 (dsk w n).1 = MoT.chg 2 dWin (P157.mv (unit c, dsk w n)) (unitField 2 (unit c).1) := P157.mv_field hu R.cls hr'
    have sh : ∀ D : S04.DiskState, unitField 2 (S08.scaleDisk (c.perimeter ^ 2) D) = shift (unitField 2 D) (Real.log c.perimeter) := fun D => by
      rw [P494.scaleDisk_eq hp2, hlog]; exact P65.chg_shift 2 P189.conf_logUncayley _ _
    show unitField 2 (S08.scaleDisk (c.perimeter ^ 2) (dsk w n).1) = MoT.chg 2 dWin (autMap _) (unitField 2 c.disk.1)
    rw [sh, f1, ← P65.chg_shift 2 hm.conf, ← sh, R.piece.back]
    exact MoT.S03S2.chg_congr' 2 he _
  · have hf : fld w n = pullAdd dWin (cht w n) (fun _ => 0) w.1.2.2 := by
      unfold fld; rw [h]; simp only [hs, neg_zero]
    have hk := P88.conf_aut (P1718.th (unit c) (dsk w n))
    rw [hf]
    show _ = pullAdd dWin (autMap _) (fun _ => 0) (pullAdd dWin c.chart (fun _ => 0) w.1.2.2)
    rw [Lib.N4_6FieldCompose.pullAdd_comp R.piece.conf.diff R.piece.conf.inj R.piece.conf.maps continuousOn_const hk.diff hk.inj hk.maps continuousOn_const]
    simp only [add_zero]
    refine Lib.PullAddCongr.pullAdd_congr (fun z hz => ?_) _ _
    rw [hb] at hz
    exact cht_eq h (mem_ball_zero_iff.1 hz).le
  · show autMap _ (boundaryLabel ((S08.scaleDisk (c.perimeter ^ 2) (dsk w n).1).2.2 : Measure ℂ) (dsk w n).2 q) = boundaryLabel (c.disk.1.2.2 : Measure ℂ) c.disk.2 q
    rw [P494.label_scale hp2, ← P1718.mv_th _ _ (hlab q), P1718.label_eq hu R.cls hr' hs0 hl q]
    show boundaryLabel ((unit c).1.2.2 : Measure ℂ) c.disk.2 q = _
    rw [← P494.label_scale hp2 (unit c).1, R.piece.back]

/-- The redrawn disk with the target q. -/
structure Again (w : P650.Smp) (n : ℕ) (c : PinchDisk S05.D) (q : ℝ) : Prop where
  unit : GoodNode 0 (freshMarked (dsk w n) q) (fld w n)
  timed : Timed (ray (dsk w n) (fld w n) q)
  units : GoodNode 0 (freshMarked (scaled c.perimeter (dsk w n)) q) (fld w n)
  child : Node (freshMarked c.disk q) (pullAdd dWin c.chart (fun _ => 0) w.1.2.2)

/-- From the redrawn disk to the piece. -/
theorem follows_redrawn (R : Redrawn w n c) (h : pc w n = some c) (hs : S44.cutConst 0 c = 0) {q : ℝ} (Q : Again w n c q) :
    Follows c.perimeter (autMap (P1718.th (unit c) (dsk w n))) id 0 (ray (dsk w n) (fld w n) q)
      (S44.branchInField (freshMarked c.disk q) 0 (pullAdd dWin c.chart (fun _ => 0) w.1.2.2)) := by
  have F := follows_comp (follows_match Q.child.good Q.units (match_of R h hs q)) one_pos R.piece.per (units_of R.piece.per Q.unit Q.timed)
    (g := autMap (P1718.th (unit c) (dsk w n))) (fun _ _ _ => rfl) fun _ _ => rfl
  rwa [one_mul] at F

theorem live_redrawn (R : Redrawn w n c) (h : pc w n = some c) (hs : S44.cutConst 0 c = 0) {q : ℝ} (Q : Again w n c q) :
    ∃ r, (branchPath (S44.branchInField (freshMarked c.disk q) 0 (pullAdd dWin c.chart (fun _ => 0) w.1.2.2))).2.val r ≠ 0 := by
  refine ⟨0, fun he => ?_⟩
  have hp := Q.timed.1.2.2.2.1 0 (by simpa using Q.timed.1.1)
  have e := (follows_redrawn R h hs Q).sides .left 0
  rw [mul_zero, add_zero] at e
  have e0 : sidePath (branchPath (S44.branchInField (freshMarked c.disk q) 0 (pullAdd dWin c.chart (fun _ => 0) w.1.2.2))) .left 0 = 0 := by
    show ((branchPath (S44.branchInField (freshMarked c.disk q) 0 (pullAdd dWin c.chart (fun _ => 0) w.1.2.2))).2.val 0).1 = 0
    rw [he]; rfl
  rw [e0] at e
  exact (mul_pos R.piece.per hp.1).ne e
end

end CriticalFK.P1943
