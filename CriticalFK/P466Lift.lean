import CriticalFK.P466Ae
import CriticalFK.P466Tip
import CriticalFK.P466Coord
import CriticalFK.P114Restart
import CriticalFK.P100Child
import IGBlueprint.Lib.N4_6FieldCompose

/-!
# The remaining domain in the half-plane

`rmap x y g s`: the chart `restChart` between half-planes, `0` ↦ tip, `∞` ↦ target. `rmap_lift`: the rest of the path in this chart.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
namespace CriticalFK.P466
open IGBlueprint IGBlueprint.Lib
open S05 S07 S44
open P110 (Mo Mi)
open P106 (Gen drv dom)
open P114 (Ma Aff tch tgt pp cv)

local notation "QH" => QuantumZipper.H

/-- The affine coordinate of a circle chart is a dilation of the standard one. -/
theorem scale_mo {q : ℂ} (hq : ‖q‖ = 1) {a b : ℝ} (ha : 0 < a) (hg : GoodMarks (pp q b) q) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ z : ℂ, 0 ≤ z.im → q * S04.cayley (a * z + b) = Mo (pp q b) (P101.mid (pp q b) q) (ρ * z) := by
  set p := pp q b with hp
  set m := P101.mid p q with hm
  have m1 : ‖m‖ = 1 := P101.mid_norm p q
  have m2 : 0 < m.im := P101.mid_im hg.1 hg.2.1 hg.2.2
  have m3 : p * m ^ 2 = q := P101.mid_sq hg.1 hg.2.1
  have hq0 : q ≠ 0 := by rintro rfl; simp at hq
  have hbp : (b : ℂ) + Complex.I ≠ 0 := P91.den_ne b
  have hbm : (b : ℂ) - Complex.I ≠ 0 := fun h => by
    have := congrArg Complex.im h; simp at this
  set r : ℝ := Real.sqrt (b ^ 2 + 1) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hr2 : (r : ℂ) ^ 2 = b ^ 2 + 1 := by
    have : r ^ 2 = b ^ 2 + 1 := Real.sq_sqrt (by positivity)
    exact_mod_cast this
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr0.ne'
  have hpv : p = q * ((b - Complex.I) / (b + Complex.I)) := rfl
  have hI := Complex.I_sq
  have k1 : m ^ 2 = ((b + Complex.I) / r) ^ 2 := by
    have h1 : q * ((b - Complex.I) / (b + Complex.I) * m ^ 2) = q * 1 := by rw [← mul_assoc, ← hpv, m3, mul_one]
    have h2 := mul_left_cancel₀ hq0 h1
    rw [div_mul_eq_mul_div, div_eq_iff hbp, one_mul] at h2
    rw [div_pow, eq_div_iff (pow_ne_zero 2 hrc), hr2]
    refine mul_left_cancel₀ hbm ?_
    linear_combination (b ^ 2 + 1 : ℂ) * h2 + (b + Complex.I) * hI
  have k2 : m = (b + Complex.I) / r := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 k1 with h | h
    · exact h
    · exfalso
      have e : -((b + Complex.I) / r) = ((-(1 / r) : ℝ) : ℂ) * (b + Complex.I) := by push_cast; ring
      rw [h, e, Complex.im_ofReal_mul] at m2
      simp only [Complex.add_im, Complex.ofReal_im, Complex.I_im, zero_add, mul_one] at m2
      have : 0 < 1 / r := by positivity
      linarith
  refine ⟨a / r, div_pos ha hr0, fun z hz => ?_⟩
  have hw : 0 ≤ ((a : ℂ) * z + b).im := by
    rw [Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, add_zero]; exact mul_nonneg ha.le hz
  have h1 : (a : ℂ) * z + b + Complex.I ≠ 0 := QuantumZipper.CA.add_I_ne_zero_of_im_nonneg hw
  have h2 : ((a / r : ℝ) : ℂ) * z + m = (a * z + b + Complex.I) / r := by rw [k2]; push_cast; ring
  have m0 : m ≠ 0 := fun h => by rw [h] at m1; simp at m1
  have h3 : m * (m * (((a / r : ℝ) : ℂ) * z) + 1) = m ^ 2 * ((a * z + b - Complex.I) / r) := by
    have : (1 : ℂ) = m * ((b - Complex.I) / r) := by
      rw [k2]; field_simp; rw [hr2]; linear_combination hI
    rw [this]; push_cast; ring
  unfold Mo S04.cayley
  rw [h2, mul_assoc p, h3, ← mul_assoc, m3]
  field_simp

section
variable {x y : ℂ} {g : Geometry} {s : ℝ≥0}

/-- The marks of the rest. -/
theorem rest_marks (hd : GoodMarks x y) (hg : Gen g) (s : ℝ≥0) : GoodMarks (restTip x y g s) (restEnd x y g s) ∧
    restChart x y g s (restEnd x y g s) = y ∧ restChart x y g s (restTip x y g s) = parentTrace (geometricMarks x y) g s := by
  have hm : P112.Marks (geometricMarks x y) := hd
  obtain ⟨h1, h2⟩ := P114.tgt_spec hm hg.tame hg.full0 s
  obtain ⟨h3, h4⟩ := tip_spec hm hg s
  refine ⟨⟨h3, h1, fun e => ?_⟩, h2, h4⟩
  refine P112.trace_ne hm hg.tame s ?_
  rw [← h4]
  show restChart x y g s (restTip x y g s) = y
  rw [e]; exact h2

/-- The chart of the remaining domain, from the half-plane to the half-plane. -/
def rmap (x y : ℂ) (g : Geometry) (s : ℝ≥0) (z : ℂ) : ℂ :=
  Mi x (P101.mid x y) (restChart x y g s (Mo (restTip x y g s) (P101.mid (restTip x y g s) (restEnd x y g s)) z))

theorem mo_ball {p q : ℂ} (h : GoodMarks p q) {z : ℂ} (hz : 0 < z.im) : Mo p (P101.mid p q) z ∈ Metric.ball (0 : ℂ) 1 :=
  mem_ball_zero_iff.2 (P110.mo_lt h.1 (P101.mid_norm _ _) (P101.mid_im h.1 h.2.1 h.2.2) hz)

theorem mo_circle {p q : ℂ} (h : GoodMarks p q) (u : ℝ) : ‖Mo p (P101.mid p q) u‖ = 1 :=
  P110.mo_real h.1 (P101.mid_norm _ _) (P101.mid_im h.1 h.2.1 h.2.2) (Complex.ofReal_im u)

theorem mo_closed {p q : ℂ} (h : GoodMarks p q) {z : ℂ} (hz : 0 ≤ z.im) : ‖Mo p (P101.mid p q) z‖ ≤ 1 := by
  rcases hz.eq_or_lt with k | k
  · exact (P110.mo_real h.1 (P101.mid_norm _ _) (P101.mid_im h.1 h.2.1 h.2.2) k.symm).le
  · exact (mem_ball_zero_iff.1 (mo_ball h k)).le

theorem mo_not {p q : ℂ} (h : GoodMarks p q) {z : ℂ} (hz : 0 ≤ z.im) : Mo p (P101.mid p q) z ≠ q := by
  have := P110.mo_ne h.1 (P101.mid_norm p q) (P101.mid_im h.1 h.2.1 h.2.2) hz
  rwa [P101.mid_sq h.1 h.2.1] at this

theorem mi_nonneg {p q : ℂ} (h : GoodMarks p q) {v : ℂ} (hv : ‖v‖ ≤ 1) (hne : v ≠ q) : 0 ≤ (Mi p (P101.mid p q) v).im := by
  rcases hv.eq_or_lt with k | k
  · exact (mi_self h.1 (P101.mid_norm _ _) k (by rwa [P101.mid_sq h.1 h.2.1])).ge
  · exact (P110.mi_im h.1 (P101.mid_norm _ _) (P101.mid_im h.1 h.2.1 h.2.2) k).le

theorem mi_back {p q : ℂ} (h : GoodMarks p q) {v : ℂ} (hne : v ≠ q) : Mo p (P101.mid p q) (Mi p (P101.mid p q) v) = v :=
  P110.mo_mi h.1 (P101.mid_norm _ _) (P101.mid_im h.1 h.2.1 h.2.2) (by rwa [P101.mid_sq h.1 h.2.1])

variable (hd : GoodMarks x y) (hg : Gen g)
include hd hg

theorem rest_cht (s : ℝ≥0) : P112.Cht (targetComponent (geometricMarks x y) g s) (restChart x y g s) :=
  P114.tch_cht (d := geometricMarks x y) hd hg.tame hg.full0 s

theorem rest_sub (s : ℝ≥0) : targetComponent (geometricMarks x y) g s ⊆ IGBlueprint.D :=
  P114.comp_sub_ball (d := geometricMarks x y) hd hg.tame s

/-- The two spellings of the chart. -/
theorem rmap_spec (s : ℝ≥0) {z : ℂ} (hz : 0 ≤ z.im) : 0 ≤ (rmap x y g s z).im ∧ Mo x (P101.mid x y) (rmap x y g s z) =
    restChart x y g s (Mo (restTip x y g s) (P101.mid (restTip x y g s) (restEnd x y g s)) z) := by
  have hr := (rest_marks hd hg s).1
  have h1 := P100.Cht.closed (rest_cht hd hg s) (rest_sub hd hg s) (mo_closed hr hz)
  have h2 : restChart x y g s (Mo (restTip x y g s) (P101.mid (restTip x y g s) (restEnd x y g s)) z) ≠ y := fun e =>
    mo_not hr hz (P114.tgt_one (d := geometricMarks x y) hd hg.tame hg.full0 s (mo_closed hr hz) e)
  exact ⟨mi_nonneg hd h1 h2, mi_back hd h2⟩

omit hg in
theorem mo_inj_iff {z w : ℂ} (hz : 0 ≤ z.im) (hw : 0 ≤ w.im) (e : Mo x (P101.mid x y) z = Mo x (P101.mid x y) w) : z = w :=
  P110.mo_inj hd.1 (P101.mid_norm _ _) (P101.mid_im hd.1 hd.2.1 hd.2.2) hz hw e

/-- **The rest of the path in the chart**, and the chart as an inverse Loewner map up to a dilation. -/
theorem rmap_lift (s : ℝ≥0) : ∃ (g₁ : Geometry) (ρ : ℝ), Gen g₁ ∧ 0 < ρ ∧
    (∀ t, g₁.driver t = g.driver (s + t) - g.driver s) ∧
    (∀ t, rmap x y g s (ρ * g₁.full t) = g.full (s + t)) ∧
    (∀ z ∈ QH, rmap x y g s (ρ * z) = QuantumZipper.fwdMapInv (drv g) s z) ∧
    ∀ t, restChart x y g s (Mo (restTip x y g s) (P101.mid (restTip x y g s) (restEnd x y g s)) (ρ * g₁.full t)) =
      parentTrace (geometricMarks x y) g (s + t) := by
  have hm : P112.Marks (geometricMarks x y) := hd
  obtain ⟨g₁, h1, h2, h3⟩ := P114.restart hg s
  obtain ⟨a, b, hA⟩ := P114.exists_aff hm hg s
  have htip : restTip x y g s = pp (restEnd x y g s) b := P114.tip_eq (γ := 2) hm hg hA
  have hr := (rest_marks hd hg s).1
  obtain ⟨ρ, hρ, hs⟩ := scale_mo (q := restEnd x y g s) hr.2.1 hA.pos (by rw [← htip]; exact hr)
  rw [← htip] at hs
  have im1 : ∀ {z : ℂ}, 0 ≤ z.im → 0 ≤ ((ρ : ℂ) * z).im := fun hz => by
    rw [Complex.im_ofReal_mul]; exact mul_nonneg hρ.le hz
  have e1 : ∀ t, restChart x y g s (Mo (restTip x y g s) (P101.mid (restTip x y g s) (restEnd x y g s)) (ρ * g₁.full t)) =
      parentTrace (geometricMarks x y) g (s + t) := fun t => by
    rw [← hs _ (h1.tame.2 t)]
    exact P114.cv_trace hm hg hA h1 h3 t
  refine ⟨g₁, ρ, h1, hρ, fun t => ?_, fun t => ?_, fun z hz => ?_, e1⟩
  · have := h2 t t.coe_nonneg
    simp only [QuantumZipper.RS.shiftDrive, drv, Real.toNNReal_coe] at this
    rw [← this, ← NNReal.coe_add, Real.toNNReal_coe]
  · obtain ⟨k1, k2⟩ := rmap_spec hd hg s (im1 (h1.tame.2 t))
    refine mo_inj_iff hd k1 (hg.tame.2 _) ?_
    rw [k2, e1 t]
    exact P114.ma_trace hm hg.tame _
  · have hz' : 0 < z.im := hz
    obtain ⟨k1, k2⟩ := rmap_spec hd hg s (im1 hz'.le)
    refine mo_inj_iff hd k1 (le_of_lt (P106.inv_mem hg s hz).1) ?_
    rw [k2, ← hs _ hz'.le]
    exact hA.map z hz

end
end CriticalFK.P466
