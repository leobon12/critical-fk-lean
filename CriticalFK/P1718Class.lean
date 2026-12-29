import CriticalFK.P650Class
import CriticalFK.P601RootGeometry
import CriticalFK.P494Scale

/-! P1718: two rooted disks of the same class (`P107.root`) differ by one automorphism of the unit disk, which is `P157.mv` on the closed disk
and carries root, area and length. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1718
open S04 (DiskAut autMap boundaryLabel boundaryCircle CircleLength)
open P107 (Ok G rep root move)

/-- The automorphism behind `P157.mv (d, y)`. -/
def th (d y : S05.D) : DiskAut := P88.autM (G d) (P88.autI (G y))

theorem mv_th (d y : S05.D) {z : ℂ} (hz : ‖z‖ ≤ 1) : P157.mv (d, y) z = autMap (th d y) z := (P88.autM_map _ _ hz).symm

theorem moved_eq {d y : S05.D} {m m' : FiniteMeasure ℂ} (h1 : ∀ᵐ z ∂(m : Measure ℂ), ‖z‖ ≤ 1) (h2 : ∀ᵐ z ∂(m' : Measure ℂ), ‖z‖ ≤ 1)
    (e : m.map (move d) = m'.map (move y)) : (m : Measure ℂ) = (m' : Measure ℂ).map (autMap (th d y)) := by
  have e1 := congrArg (fun x : FiniteMeasure ℂ => (x : Measure ℂ).map (autMap (G d))) e
  simp only [FiniteMeasure.toMeasure_map] at e1
  rw [P107.moved_back h1, Measure.map_map (P88.measurable_autMap _) (P107.measurable_move1 y)] at e1
  rw [e1]
  exact Measure.map_congr (h2.mono fun z hz => mv_th d y hz)

theorem class_eq {d y : S05.D} (hd : Ok d) (hy : Ok y) (h : root 2 d = root 2 y) :
    autMap (th d y) y.2 = d.2 ∧ (d.1.2.1 : Measure ℂ) = (y.1.2.1 : Measure ℂ).map (autMap (th d y)) ∧
      (d.1.2.2 : Measure ℂ) = (y.1.2.2 : Measure ℂ).map (autMap (th d y)) := by
  have r1 : root 2 d = rep 2 d := ite_eq_left hd
  have r2 : root 2 y = rep 2 y := ite_eq_left hy
  have e : rep 2 d = rep 2 y := by rw [← r1, ← r2, h]
  have ea : d.1.2.1.map (move d) = y.1.2.1.map (move y) := congrArg (fun q : S05.D => q.1.2.1) e
  have el : d.1.2.2.map (move d) = y.1.2.2.map (move y) := congrArg (fun q : S05.D => q.1.2.2) e
  have c1 := P107.ok_supported hd
  have c2 := P107.ok_supported hy
  refine ⟨?_, moved_eq (P107.ae_closed c1.1) (P107.ae_closed c2.1) ea,
    moved_eq ((P107.ae_circle c1.2).mono fun z hz => hz.le) ((P107.ae_circle c2.2).mono fun z hz => hz.le) el⟩
  have g1 := (P107.G_spec d).2
  have g2 := (P107.G_spec y).2
  rw [P104.mk1_eq hd.1.1] at g1
  rw [P104.mk1_eq hy.1.1] at g2
  have hy1 : ‖y.2‖ ≤ 1 := le_of_eq hy.1.1
  rw [← mv_th d y hy1]
  show autMap (G d) (autMap (P88.autI (G y)) y.2) = d.2
  have h1 : autMap (P88.autI (G y)) y.2 = 1 := by
    have := P88.autI_autMap (G y) (z := 1) norm_one.le
    rwa [g2] at this
  rw [h1, g1]

/-- Labels, for all real parameters. -/
theorem label_eq {d y : S05.D} (hd : Ok d) (hy : Ok y) (h : root 2 d = root 2 y) {l : ℝ} (hl : 0 < l)
    (H : CircleLength (y.1.2.2 : Measure ℂ) l) (t : ℝ) :
    P157.mv (d, y) (boundaryLabel (y.1.2.2 : Measure ℂ) y.2 t) = boundaryLabel (d.1.2.2 : Measure ℂ) d.2 t := by
  obtain ⟨h1, -, h3⟩ := class_eq hd hy h
  have hy1 : ‖y.2‖ = 1 := hy.1.1
  have hb : ‖boundaryLabel (y.1.2.2 : Measure ℂ) y.2 t‖ = 1 := P91.label_mem _ hy1 _
  rw [mv_th d y hb.le, P601.label_covariance hl H (P475.CircleLength.map H (th d y)) (th d y) rfl hy1 t, h1, ← h3]

/-- The disk which is scaled by `p ^ 2`, from its field. -/
theorem scale_form {p : ℝ} (hp : 0 < p) {d : S04.DiskState} (h : d = S04.diskState 2 d.1) :
    S08.scaleDisk (p ^ 2) d = S04.diskState 2 (S08.scaleDisk (p ^ 2) d).1 := by
  have hb : 0 < S04.boundaryScale 2 := (P129.critical_facts P158.l44).1
  have h2 : 0 < p ^ 2 := by positivity
  have e2 : Real.log (p ^ 2) / 2 = Real.log p := by rw [Real.log_pow]; push_cast; ring
  have e3 : Real.exp (2 * Real.log p) = p ^ 2 := by rw [mul_comm, Real.exp_mul, Real.exp_log hp]; norm_num
  have e4 : Real.exp (2 / 2 * Real.log p) = p := by rw [div_self two_ne_zero, one_mul, Real.exp_log hp]
  have e5 : S08.scaleDisk (p ^ 2) d = (shift d.1 (Real.log p), (p ^ 2).toNNReal • d.2.1, p.toNNReal • d.2.2) := by
    rw [P494.scaleDisk_eq h2, e2, Real.sqrt_sq hp.le]
  rw [e5]
  show _ = S04.diskState 2 (shift d.1 (Real.log p))
  have e6 : d.2 = (P99.areaOf 2 d.1, (S04.boundaryScale 2).toNNReal • P99.lenOf 2 d.1) := by
    have := congrArg Prod.snd h
    rwa [P99.diskState_eq hb] at this
  rw [P99.diskState_eq hb, P99.areaOf_shift, P99.lenOf_shift_two, e3, e4, e6, smul_comm]

end CriticalFK.P1718
