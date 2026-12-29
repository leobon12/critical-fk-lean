import CriticalFK.P110Mob
import CriticalFK.P91Circle
import CriticalFK.S05DefsAuxiliary
import MoT.S03J2C
import MoT.S06P9A
import MoT.SrfGroup

/-! P101: the auxiliary parent chart of a pair of different boundary points, read on the strip and on the circle, is
an explicit Moebius map (P110), hence depends measurably on the two points. -/

noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped Classical

namespace CriticalFK.P101
open CriticalFK.S04

/-! ## Cayley transform -/

theorem cayley_ne_one (z : ℂ) : S04.cayley z ≠ 1 := by
  unfold S04.cayley
  by_cases h : z + Complex.I = 0
  · rw [h, div_zero]; exact zero_ne_one
  · rw [Ne, div_eq_one_iff_eq h]
    intro h1
    have h2 : (2 * Complex.I : ℂ) = 0 := by linear_combination -h1
    simp at h2

theorem uncayley_cayley {z : ℂ} (hz : 0 ≤ z.im) : S04.uncayley (S04.cayley z) = z :=
  QuantumZipper.CA.cayleyInv_cayley (QuantumZipper.CA.add_I_ne_zero_of_im_nonneg hz)

theorem conf_uncayley : Conf S04.uncayley dWin hWin := MoT.S03J2.disk_cay.conf

/-- The strip coordinate of the unit disk. -/
theorem conf_strip : Conf (fun z => Complex.log (S04.uncayley z)) dWin quantumStrip :=
  S06P9.conf_log.comp conf_uncayley

theorem uncayley_im {z : ℂ} (hz : z ∈ boundaryCircle) : (S04.uncayley z).im = 0 := by
  have hn : z.re * z.re + z.im * z.im = 1 := by
    have h : ‖z‖ = 1 := hz
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, h, one_pow]
  unfold S04.uncayley
  rw [Complex.div_im, ← sub_div]
  refine div_eq_zero_iff.2 (Or.inl ?_)
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im, Complex.I_re, Complex.I_im]
  linear_combination -hn

theorem uncayley_ne {z : ℂ} (h1 : z ≠ 1) (h2 : z ≠ -1) : S04.uncayley z ≠ 0 := by
  unfold S04.uncayley
  refine div_ne_zero (mul_ne_zero Complex.I_ne_zero fun h => h2 ?_) (sub_ne_zero.2 h1.symm)
  linear_combination h

/-! ## The chart -/

/-- The square root of `y / x` in the upper half-plane. -/
def mid (x y : ℂ) : ℂ := circleFrom 1 (turn x y / 2)

theorem measurable_mid : Measurable fun q : ℂ × ℂ => mid q.1 q.2 := by
  unfold mid circleFrom
  have h := P91.measurable_turn
  fun_prop

theorem circleFrom_mid (x y : ℂ) : circleFrom x (turn x y / 2) = x * mid x y := by
  simp [mid, circleFrom]

theorem mid_norm (x y : ℂ) : ‖mid x y‖ = 1 := P91.circleFrom_mem (x := 1) (by simp [boundaryCircle]) _

theorem mid_sq {x y : ℂ} (hx : x ∈ boundaryCircle) (hy : y ∈ boundaryCircle) : x * mid x y ^ 2 = y := by
  have e : x * mid x y ^ 2 = circleFrom x (turn x y) := by
    unfold mid circleFrom
    rw [one_mul, ← Complex.exp_nat_mul]
    congr 2
    push_cast
    ring
  rw [e, P91.circleFrom_turn hx hy]

theorem mid_im {x y : ℂ} (hx : x ∈ boundaryCircle) (hy : y ∈ boundaryCircle) (h : x ≠ y) : 0 < (mid x y).im := by
  have h1 := P91.turn_mem x y
  have h0 : turn x y ≠ 0 := fun h0 => h (by
    have := P91.circleFrom_turn hx hy
    rwa [h0, P91.circleFrom_zero] at this)
  have h2 : 0 < turn x y := lt_of_le_of_ne h1.1 h0.symm
  unfold mid circleFrom
  rw [one_mul, Complex.exp_ofReal_mul_I_im]
  refine Real.sin_pos_of_pos_of_lt_pi ?_ ?_
  · have := Real.pi_pos; positivity
  · have := Real.pi_pos
    have h3 := h1.2
    nlinarith

/-- **The unit parent chart on the closed half-plane is an explicit Moebius map.** -/
theorem unitChart_eq {d : S05.MarkedD} (hx : d.1.2 ∈ boundaryCircle) (hy : d.2 ∈ boundaryCircle) (h : d.1.2 ≠ d.2) {w : ℂ}
    (hw : 0 ≤ w.im) : S05.unitParentChart d (S04.cayley w) = P110.Mo d.1.2 (mid d.1.2 d.2) w := by
  have hm := mid_im hx hy h
  have hm1 := mid_norm d.1.2 d.2
  have hs := mid_sq hx hy
  have hg := P110.moS_chart (x := d.1.2) hx hm1 hm
  rw [hs] at hg
  have h1 : P110.MoS d.1.2 (mid d.1.2 d.2) (realPt 1) = pt (d.1.2 * mid d.1.2 d.2) := by
    rw [realPt, P110.moS_pt]
    congr 1
    have : (1 : ℂ) + mid d.1.2 d.2 ≠ 0 := P110.mo_den hm (by simp)
    rw [P110.Mo, Complex.ofReal_one]
    field_simp
    ring
  have H : ∃ f : SphereMap, ChordChart f disc (pt d.1.2) (pt d.2) ∧
      f (realPt 1) = pt (circleFrom d.1.2 (turn d.1.2 d.2 / 2)) := ⟨_, hg, by rw [h1, circleFrom_mid]⟩
  have hp : S05.parentChart d = H.choose := dite_eq_left H
  have hc := H.choose_spec
  have hc1 : ChordChart H.choose disc (pt d.1.2) (pt (d.1.2 * mid d.1.2 d.2 ^ 2)) := hs.symm ▸ hc.1
  have hc2 : H.choose (realPt 1) = pt (d.1.2 * mid d.1.2 d.2) := hc.2.trans (congrArg pt (circleFrom_mid _ _))
  have he := P110.chart_eq hx hm1 hm hc1 hc2 (IGBlueprint.Lib.N11_4Tfc.pt_cl.2 hw : pt w ∈ closure half)
  unfold S05.unitParentChart
  rw [ite_eq_right (cayley_ne_one w), uncayley_cayley hw, hp, he]
  rfl

/-! ## The chart on the strip -/

theorem measurable_mo : Measurable fun q : (ℂ × ℂ) × ℂ => P110.Mo q.1.1 q.1.2 q.2 := by
  unfold P110.Mo; fun_prop

theorem conf_mo {x m : ℂ} (hx : ‖x‖ = 1) (hm1 : ‖m‖ = 1) (hm : 0 < m.im) : Conf (P110.Mo x m) hWin dWin := by
  have hb := P110.mo_bij hx hm1 hm
  refine ⟨fun z hz => ?_, fun z hz w hw h => ?_, fun z hz => ?_⟩
  · have hz' : 0 < z.im := hz
    exact (P110.mo_cont hm hz'.le).differentiableWithinAt
  · exact hb.injOn hz hw h
  · rw [IGBlueprint.Lib.N21_1Pair.points_diskWin]; exact hb.mapsTo hz

theorem conf_moStrip {x m : ℂ} (hx : ‖x‖ = 1) (hm1 : ‖m‖ = 1) (hm : 0 < m.im) :
    Conf (fun z => P110.Mo x m (Complex.exp z)) quantumStrip dWin := (conf_mo hx hm1 hm).comp S06P9.conf_exp

theorem strip_eq {d : S05.MarkedD} (hx : d.1.2 ∈ boundaryCircle) (hy : d.2 ∈ boundaryCircle) (h : d.1.2 ≠ d.2) :
    EqOn (S05.unitParentChart d ∘ S04.compactify) (fun z => P110.Mo d.1.2 (mid d.1.2 d.2) (Complex.exp z))
      (points quantumStrip) := fun z hz => by
  have h1 : 0 < (Complex.exp z).im := S06P9.conf_exp.maps hz
  exact unitChart_eq hx hy h h1.le

/-! ## The closed auxiliary map on the circle -/

/-- The value of the closed auxiliary map, explicitly. -/
def circleValue (x y : ℂ) (g : ℝ) (z : ℂ) : ℂ :=
  if z = -1 then x else if z = 1 then y else P110.Mo x (mid x y) (S04.uncayley z * (Real.exp g : ℂ))

theorem measurable_scaled : Measurable fun q : ((ℂ × ℂ) × ℝ) × ℂ => S04.uncayley q.2 * (Real.exp q.1.2 : ℂ) := by
  have h1 : Measurable S04.uncayley := by
    unfold S04.uncayley
    exact ((measurable_id.const_add 1).const_mul _).div (measurable_id.const_sub 1)
  exact (h1.comp measurable_snd).mul (Complex.measurable_ofReal.comp (Real.measurable_exp.comp measurable_fst.snd))

theorem measurable_moValue : Measurable fun q : ((ℂ × ℂ) × ℝ) × ℂ =>
    P110.Mo q.1.1.1 (mid q.1.1.1 q.1.1.2) (S04.uncayley q.2 * (Real.exp q.1.2 : ℂ)) := by
  have h2 : Measurable fun q : ((ℂ × ℂ) × ℝ) × ℂ => mid q.1.1.1 q.1.1.2 := measurable_mid.comp measurable_fst.fst
  have h1 : Measurable fun q : ((ℂ × ℂ) × ℝ) × ℂ => q.1.1.1 := measurable_fst.fst.fst
  have h3 := measurable_scaled
  exact ((h1.mul h2).mul ((h2.mul h3).add_const 1)).div (h3.add h2)

theorem measurable_circleValue : Measurable fun q : ((ℂ × ℂ) × ℝ) × ℂ => circleValue q.1.1.1 q.1.1.2 q.1.2 q.2 := by
  have m1 : MeasurableSet {q : ((ℂ × ℂ) × ℝ) × ℂ | q.2 = -1} := measurable_snd (measurableSet_singleton _)
  have m2 : MeasurableSet {q : ((ℂ × ℂ) × ℝ) × ℂ | q.2 = 1} := measurable_snd (measurableSet_singleton _)
  exact Measurable.ite m1 measurable_fst.fst.fst (Measurable.ite m2 measurable_fst.fst.snd measurable_moValue)

theorem closedMap_eq (γ : ℝ) {p : S05.AuxiliaryD} (hx : p.1.1.2 ∈ boundaryCircle) (hy : p.2 ∈ boundaryCircle)
    (h : p.1.1.2 ≠ p.2) {z : ℂ} (hz : z ∈ boundaryCircle) :
    S05.auxiliaryClosedMap γ p z = circleValue p.1.1.2 p.2 (S05.fieldGauge (S05.auxiliaryRawField γ p)) z := by
  unfold S05.auxiliaryClosedMap circleValue
  by_cases h1 : z = -1
  · rw [ite_eq_left h1, ite_eq_left h1]
  rw [ite_eq_right h1, ite_eq_right h1]
  unfold S05.auxiliaryMap
  by_cases h2 : z = 1
  · rw [ite_eq_left h2, ite_eq_left h2]
  rw [ite_eq_right h2, ite_eq_right h2]
  set g := S05.fieldGauge (S05.auxiliaryRawField γ p)
  have e : Complex.exp (Complex.log (S04.uncayley z) + g) = S04.uncayley z * (Real.exp g : ℂ) := by
    rw [Complex.exp_add, Complex.exp_log (uncayley_ne h2 h1), Complex.ofReal_exp]
  show S05.unitParentChart (p.1.1, p.2) (S04.cayley (Complex.exp (Complex.log (S04.uncayley z) + g))) = _
  rw [e]
  refine unitChart_eq (d := (p.1.1, p.2)) hx hy h ?_
  rw [Complex.mul_im, Complex.ofReal_im, uncayley_im hz]
  simp

end CriticalFK.P101
