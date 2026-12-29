import CriticalFK.P1718Class
import CriticalFK.P650Split
import CriticalFK.P158Cuts

/-! P1718: what is known of a piece of the disk for a regular input (`P475.Reg`): its chart, its disk, its perimeter, its labels, its area. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1718
open S04 (boundaryLabel CircleLength)
open P650 (Smp pc br path unit)
open S05 (IsComponentChart PinchDisk)

/-- The piece `c` as a cut disk of `d`. -/
structure Piece (d : S05.D) (c : PinchDisk S05.D) : Prop where
  chart : ∃ U, IsComponentChart U c.chart ∧ U ⊆ IGBlueprint.D
  cont : ContinuousOn c.chart (Metric.closedBall 0 1)
  disk : c.disk.1 = S05.pulledDisk 2 d.1 c.chart
  per : 0 < c.perimeter
  len : CircleLength (c.disk.1.2.2 : Measure ℂ) c.perimeter
  prime : ∀ q, c.prime q = boundaryLabel (c.disk.1.2.2 : Measure ℂ) c.disk.2 ((if S48.forward c then q else -q) / c.perimeter)

theorem pc_kid {w : Smp} {n : ℕ} {c : PinchDisk S05.D} (h : pc w n = some c) : ∃ m, P475.kid 0 w.1.1 w.1.2.2 w.1.2.1 m = some c := by
  unfold pc at h
  split at h
  · exact absurd h (by simp)
  · unfold S07.jumpComponent at h
    split_ifs at h with h1
    exact ⟨_, h⟩

theorem piece_of {b u : ℝ} {d : S05.D} {J : Fld dWin} (R : P475.Reg b d u J) {m : ℕ} {c : PinchDisk S05.D}
    (h : P475.kid b d J u m = some c) : Piece d c := by
  have hO := R.kids m c h
  have hfine := (P475.gm_fine R.ok R.frac R.good).1
  obtain ⟨s, hs, hl⟩ := hO.len
  obtain ⟨x, hx, e⟩ := P475.kid_raw h
  obtain ⟨c1, -, rfl⟩ := P100.raw_iff.1 hx
  have k := c1.chart (P475.ok_marks R.ok R.frac) hfine.fair
  have hp : c.perimeter = ((c.disk.1.2.2 : Measure ℂ) univ).toReal := by rw [e]; rfl
  have hp' : c.perimeter = s := by rw [hp, hl.2.1, ENNReal.toReal_ofReal hs.le]
  refine ⟨⟨_, ?_, c1.sub⟩, ?_, ?_, by rw [hp']; exact hs, by rw [hp']; exact hl, ?_⟩
  · rw [e]; exact ⟨k.diff, k.bij⟩
  · rw [e]; exact k.cont
  · rw [e]; rfl
  · rw [e]; intro q; rfl

variable {d : S05.D} {c : PinchDisk S05.D}

theorem Piece.conf (h : Piece d c) : MoT.Conf c.chart dWin dWin := by
  obtain ⟨U, h1, h2⟩ := h.chart; exact P104.comp_conf h1 h2

/-- The disk of the piece, scaled to length 1 and back. -/
theorem Piece.back (h : Piece d c) : S08.scaleDisk (c.perimeter ^ 2) (unit c).1 = c.disk.1 := by
  have hp : 0 < (c.perimeter ^ 2)⁻¹ := inv_pos.2 (pow_pos h.per 2)
  have := P494.scale_back hp c.disk.1
  rwa [inv_inv] at this

theorem Piece.label (h : Piece d c) (t : ℝ) :
    c.image (t * c.perimeter) = c.chart (boundaryLabel ((unit c).1.2.2 : Measure ℂ) (unit c).2 (if S48.forward c then t else -t)) := by
  have hp : 0 < (c.perimeter ^ 2)⁻¹ := inv_pos.2 (pow_pos h.per 2)
  show c.chart (c.prime _) = c.chart (boundaryLabel (S08.scaleDisk ((c.perimeter ^ 2)⁻¹) c.disk.1).2.2 c.disk.2 _)
  rw [h.prime, P494.label_scale hp]
  congr 2
  have := h.per.ne'
  split_ifs <;> field_simp

theorem Piece.unit_area (h : Piece d c) : ((unit c).1.2.1 : Measure ℂ) = ENNReal.ofReal ((c.perimeter ^ 2)⁻¹) • (c.disk.1.2.1 : Measure ℂ) := by
  have hp : 0 < (c.perimeter ^ 2)⁻¹ := inv_pos.2 (pow_pos h.per 2)
  show ((S08.scaleDisk ((c.perimeter ^ 2)⁻¹) c.disk.1).2.1 : Measure ℂ) = _
  rw [P494.scaleDisk_eq hp]
  exact FiniteMeasure.toMeasure_smul _ _

/-- The chart is measurable for the area of the scaled disk. -/
theorem Piece.aem (h : Piece d c) (hd : P158.Fine d.1) : AEMeasurable c.chart ((unit c).1.2.1 : Measure ℂ) := by
  obtain ⟨U, h1, h2⟩ := h.chart
  have e := (P158.fine_pulled hd h1 h2).1
  rw [← h.disk] at e
  have hm : AEMeasurable c.chart (c.disk.1.2.1 : Measure ℂ) := P158.fine_aem e h1.1.continuousOn
  rw [h.unit_area]
  exact hm.smul_measure _

/-- The area of the piece. -/
theorem Piece.area (h : Piece d c) (hd : P158.Fine d.1) : (d.1.2.1 : Measure ℂ).restrict (c.chart '' Metric.ball 0 1) =
    ENNReal.ofReal (c.perimeter ^ 2) • ((unit c).1.2.1 : Measure ℂ).map c.chart := by
  have ha := h.aem hd
  have hu := h.unit_area
  obtain ⟨U, h1, h2⟩ := h.chart
  have e := (P158.fine_pulled hd h1 h2).2
  rw [← h.disk] at e
  have hU : c.chart '' Metric.ball 0 1 = U := h1.2.image_eq
  have hp : 0 < c.perimeter ^ 2 := pow_pos h.per 2
  have e2 : (c.disk.1.2.1 : Measure ℂ) = ENNReal.ofReal (c.perimeter ^ 2) • ((unit c).1.2.1 : Measure ℂ) := by
    rw [hu, smul_smul, ← ENNReal.ofReal_mul hp.le, mul_inv_cancel₀ hp.ne', ENNReal.ofReal_one, one_smul]
  rw [hU, ← e, e2, Measure.map_smul _ ha]

end CriticalFK.P1718
