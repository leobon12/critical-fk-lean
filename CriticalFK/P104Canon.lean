import CriticalFK.P104Cen
import CriticalFK.P88Fields
import MoT.S26TR4A

/-! P104: the canonical chart of a disk with one boundary mark `y` and an area measure `m`: the mark goes to `∞`,
and the two real parameters which are left (scale and translation) are fixed by two centres of `m`.
An automorphism of the disk does not change the field in this chart. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ComplexConjugate
namespace CriticalFK.P104
open S04
open MoT.Sk26 (rootAt)
open MoT.S26TR4 (measurable_rootAt rootAt_im norm_lt_of_rootAt rootAt_mob)

/-- The scale. -/
def gs (m : Measure ℂ) (y : ℂ) : ℝ := cen m fun z => Real.log (rootAt y z).im
/-- The translation. -/
def gb (m : Measure ℂ) (y : ℂ) : ℝ := cen m fun z => Real.exp (gs m y) * (rootAt y z).re
/-- The map of the half-plane onto the disk which takes `∞` to `y`. -/
def back (s b : ℝ) (y w : ℂ) : ℂ := y * S04.cayley (((Real.exp (-s) : ℝ) : ℂ) * (w - b))
/-- The field in the canonical chart. -/
def canon (γ : ℝ) (u : S04.DiskField) (m : Measure ℂ) (y : ℂ) : HField := chg γ hWin (back (gs m y) (gb m y) y) u

theorem mem_H {w : ℂ} : w ∈ points hWin ↔ 0 < w.im := Iff.rfl

theorem ne_zero_of {y : ℂ} (hy : ‖y‖ = 1) : y ≠ 0 := norm_pos_iff.1 (hy ▸ one_pos)

theorem rootAt_mul {y : ℂ} (hy : ‖y‖ = 1) (c : ℂ) : rootAt y (y * c) = uncayley c := by
  have h := ne_zero_of hy
  unfold rootAt uncayley
  rw [show y + y * c = y * (1 + c) by ring, show y - y * c = y * (1 - c) by ring, mul_left_comm, mul_div_mul_left _ _ h]

theorem inner_mem {s b : ℝ} {w : ℂ} (hw : 0 < w.im) : 0 < (((Real.exp (-s) : ℝ) : ℂ) * (w - b)).im := by
  rw [Complex.im_ofReal_mul, Complex.sub_im, Complex.ofReal_im, sub_zero]; exact mul_pos (Real.exp_pos _) hw

theorem rootAt_back {y : ℂ} (hy : ‖y‖ = 1) (s b : ℝ) {w : ℂ} (hw : 0 < w.im) :
    rootAt y (back s b y w) = ((Real.exp (-s) : ℝ) : ℂ) * (w - b) := by
  unfold back; rw [rootAt_mul hy, P88.uncayley_cayley (inner_mem hw).le]

theorem back_lt {y : ℂ} (hy : ‖y‖ = 1) (s b : ℝ) {w : ℂ} (hw : 0 < w.im) : ‖back s b y w‖ < 1 := by
  unfold back; rw [norm_mul, hy, one_mul]
  exact P88.mem_disk.1 (P88.conf_cayley.maps (inner_mem hw))

theorem exp_cancel (s : ℝ) : ((Real.exp (-s) : ℝ) : ℂ) * ((Real.exp s : ℝ) : ℂ) = 1 := by
  rw [← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, Complex.ofReal_one]

theorem back_rootAt {y z : ℂ} (hy : ‖y‖ = 1) (hz : ‖z‖ < 1) (s b : ℝ) :
    back s b y (((Real.exp s : ℝ) : ℂ) * rootAt y z + b) = z := by
  have h := ne_zero_of hy
  unfold back
  rw [add_sub_cancel_right, ← mul_assoc, exp_cancel, one_mul]
  have e : rootAt y z = uncayley (z / y) := by rw [← rootAt_mul hy, mul_div_cancel₀ _ h]
  rw [e, P88.cayley_uncayley, mul_div_cancel₀ _ h]
  intro h1
  have h2 : ‖z / y‖ = 1 := by rw [h1, norm_one]
  rw [norm_div, hy, div_one] at h2; exact hz.ne h2

theorem conf_back {y : ℂ} (hy : ‖y‖ = 1) (s b : ℝ) : Conf (back s b y) hWin dWin where
  diff := by
    have h1 : DifferentiableOn ℂ (fun w : ℂ => ((Real.exp (-s) : ℝ) : ℂ) * (w - b)) (points hWin) := by fun_prop
    exact (P88.conf_cayley.diff.comp h1 fun w hw => inner_mem hw).const_mul y
  inj := fun w hw w' hw' h => by
    have h1 := congrArg (rootAt y) h
    rw [rootAt_back hy s b hw, rootAt_back hy s b hw'] at h1
    have h2 : ((Real.exp (-s) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
    simpa using mul_left_cancel₀ h2 h1
  maps := fun _ hw => P88.mem_disk.2 (back_lt hy s b hw)

theorem rootAt_pos {y z : ℂ} (hy : ‖y‖ = 1) (hz : ‖z‖ < 1) : 0 < (rootAt y z).im := by
  rw [rootAt_im hy]
  have h1 : y - z ≠ 0 := sub_ne_zero.2 fun h => by rw [← h, hy] at hz; exact lt_irrefl _ hz
  exact div_pos (by nlinarith [norm_nonneg z]) (Complex.normSq_pos.2 h1)

theorem aut_eq_mob (g : DiskAut) (z : ℂ) : autMap g z = MoT.Pf.S24_L3.mob g.1.1 g.1.2 z := by
  unfold MoT.Pf.S24_L3.mob; rw [P88.autMap_def, mul_div_assoc]

/-- An automorphism in the charts with the marks at `∞`. -/
theorem rootAt_aut (g : DiskAut) {y : ℂ} (hy : ‖y‖ = 1) :
    ∃ A T : ℝ, 0 < A ∧ ∀ z : ℂ, ‖z‖ < 1 → rootAt (autMap g y) (autMap g z) = (A : ℂ) * rootAt y z + T := by
  refine ⟨Complex.normSq (y - g.1.1) / (1 - Complex.normSq g.1.1), -2 * (conj g.1.1 * y).im / (1 - Complex.normSq g.1.1), ?_, fun z hz => ?_⟩
  · refine div_pos (Complex.normSq_pos.2 (sub_ne_zero.2 fun h => ?_)) (sub_pos.2 (P88.normSq_lt.2 g.2.1))
    have := g.2.1; rw [← h, hy] at this; exact lt_irrefl _ this
  · rw [aut_eq_mob, aut_eq_mob, rootAt_mob hy g.2.1 g.2.2 hz]; rfl

theorem mlog (y : ℂ) : Measurable fun z => Real.log (rootAt y z).im :=
  (Complex.measurable_im.comp (measurable_rootAt y)).log
theorem mre (y : ℂ) (c : ℝ) : Measurable fun z => c * (rootAt y z).re :=
  (Complex.measurable_re.comp (measurable_rootAt y)).const_mul c

/-- **The canonical field does not depend on the embedding.** -/
theorem canon_aut (γ : ℝ) (g : DiskAut) {y : ℂ} (hy : ‖y‖ = 1) (u : S04.DiskField) {m : Measure ℂ} [IsFiniteMeasure m]
    (h0 : m ≠ 0) (hb : ∀ᵐ z ∂m, ‖z‖ < 1) :
    canon γ (autField γ g u) m y = canon γ u (m.map (autMap g)) (autMap g y) := by
  obtain ⟨A, T, hA, hAT⟩ := rootAt_aut g hy
  have hgy : ‖autMap g y‖ = 1 := P88.autMap_circle g hy
  have hgm := (P88.measurable_autMap g).aemeasurable (μ := m)
  have hA' : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hA.ne'
  have e1 : gs (m.map (autMap g)) (autMap g y) = gs m y - Real.log A := by
    unfold gs
    rw [cen_map hgm (mlog _).aestronglyMeasurable, ← cen_add h0 (mlog y).aestronglyMeasurable]
    refine cen_congr (hb.mono fun z hz => ?_)
    have hp := rootAt_pos hy hz
    simp only
    rw [hAT z hz, Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, add_zero, Real.log_mul hA.ne' hp.ne', add_comm]
  have e2 : Real.exp (gs m y - Real.log A) = Real.exp (gs m y) / A := by rw [Real.exp_sub, Real.exp_log hA]
  have e3 : gb (m.map (autMap g)) (autMap g y) = gb m y - Real.exp (gs m y) * T / A := by
    unfold gb
    rw [e1, cen_map hgm (mre _ _).aestronglyMeasurable, ← cen_add h0 (mre y _).aestronglyMeasurable]
    refine cen_congr (hb.mono fun z hz => ?_)
    simp only
    rw [hAT z hz, Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re, e2]
    field_simp
  unfold canon autField
  rw [chg_comp γ (P88.conf_aut g) (conf_back hy _ _)]
  refine MoT.S03S2.chg_congr' γ (fun w hw => ?_) u
  have hw' : 0 < w.im := hw
  set z := back (gs m y) (gb m y) y w with hz
  have hz1 : ‖z‖ < 1 := back_lt hy _ _ hw'
  have h1 : rootAt y z = ((Real.exp (-gs m y) : ℝ) : ℂ) * (w - gb m y) := rootAt_back hy _ _ hw'
  have h2 := back_rootAt hgy (P88.autMap_lt g hz1) (gs (m.map (autMap g)) (autMap g y)) (gb (m.map (autMap g)) (autMap g y))
  show autMap g z = _
  rw [← h2]
  congr 1
  rw [hAT z hz1, h1, e1, e3, e2]
  have h3 := exp_cancel (gs m y)
  push_cast at h3 ⊢
  field_simp
  linear_combination (A : ℂ) * (w - gb m y) * h3

end CriticalFK.P104
