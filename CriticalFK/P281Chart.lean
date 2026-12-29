import CriticalFK.S41DefsLaws
import CriticalFK.P110Raw
import MoT.S13KG

/-! P281, part F: the chart `markMap` of S41 is the chart `markChart` of the marking identity after an explicit dilation. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.Anc6
open scoped ENNReal NNReal

namespace CriticalFK.P281
open S41 S04 P110 MoT.S33P1

/-- The factor of the dilation. -/
def lam (a c : ℝ) : ℝ := (a ^ 2 + 1) / (2 * (c - a) ^ 2)

theorem lam_pos {a c : ℝ} (h : a ≠ c) : 0 < lam a c := by
  have : c - a ≠ 0 := sub_ne_zero.2 h.symm
  unfold lam; positivity

theorem sub_I_ne (a : ℝ) : (a : ℂ) - Complex.I ≠ 0 := fun h => by
  have := congrArg Complex.im h
  simp at this

theorem k_eq {a c : ℝ} (h : a ≠ c) : Complex.I / (star (S04.cayley a) * S04.cayley c - 1) =
    ((a : ℂ) - Complex.I) * (c + Complex.I) / (2 * (c - a)) := by
  have h1 : star (S04.cayley (a : ℂ)) = ((a : ℂ) + Complex.I) / (a - Complex.I) := by
    unfold S04.cayley; simp [sub_eq_add_neg]
  have h2 := sub_I_ne a
  have h3 := P91.den_ne c
  have h4 : (c : ℂ) - a ≠ 0 := sub_ne_zero.2 fun e => h (Complex.ofReal_injective e).symm
  have h5 : ((a : ℂ) + Complex.I) / (a - Complex.I) * S04.cayley c - 1 = 2 * Complex.I * (c - a) / ((a - Complex.I) * (c + Complex.I)) := by
    unfold S04.cayley
    field_simp
    ring_nf
  have hI := Complex.I_ne_zero
  rw [h1, h5]
  field_simp

theorem mark_eq {a c : ℝ} (h : a ≠ c) {z : ℂ} (hz : 0 < z.im) :
    uncayley (markMap (S04.cayley a) (S04.cayley c) z) = markChart a c (((lam a c : ℝ) : ℂ) * z) := by
  have h2 := sub_I_ne a
  have h3 := P91.den_ne c
  have h3' := P91.den_ne a
  have h4 : (c : ℂ) - a ≠ 0 := sub_ne_zero.2 fun e => h (Complex.ofReal_injective e).symm
  have h4r : c - a ≠ 0 := sub_ne_zero.2 h.symm
  have hI := Complex.I_ne_zero
  have hI2 := Complex.I_sq
  set k : ℂ := ((a : ℂ) - Complex.I) * (c + Complex.I) / (2 * (c - a)) with hk
  set K : ℝ := (a ^ 2 + 1) / (2 * (c - a)) with hK
  have hK0 : K ≠ 0 := div_ne_zero (by positivity) (mul_ne_zero two_ne_zero h4r)
  have hKz : 1 + (K : ℂ) * z ≠ 0 := fun e => by
    have := congrArg Complex.im e
    simp only [Complex.add_im, Complex.one_im, Complex.im_ofReal_mul, Complex.zero_im, zero_add] at this
    exact (mul_ne_zero hK0 hz.ne') this
  have hD : 1 + k * z ≠ 0 := fun e => by
    have e1 : (((a ^ 2 + 1) * (c ^ 2 + 1) : ℝ) : ℂ) * z = ((-(2 * (c - a) * (a * c + 1)) : ℝ) : ℂ) + ((-(2 * (c - a) ^ 2) : ℝ) : ℂ) * Complex.I := by
      have e2 : ((a : ℂ) - Complex.I) * (c + Complex.I) * z = -(2 * (c - a)) := by
        have : k * z = -1 := by linear_combination e
        rw [hk, div_mul_eq_mul_div, div_eq_iff (mul_ne_zero two_ne_zero h4)] at this
        linear_combination this
      push_cast
      linear_combination ((a : ℂ) + Complex.I) * (c - Complex.I) * e2 +
        (((a:ℂ) ^ 2 + c ^ 2 + 1 - Complex.I ^ 2) * z) * hI2 + (2 * ((c:ℂ) - a)) * hI2
    have := congrArg Complex.im e1
    simp only [Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, Complex.I_im, zero_add, mul_one] at this
    have h5 : 0 < (a ^ 2 + 1) * (c ^ 2 + 1) * z.im := by positivity
    have h6 : 0 < (c - a) ^ 2 := by positivity
    linarith
  have e1 : 1 - S04.cayley a = 2 * Complex.I / (a + Complex.I) := by unfold S04.cayley; field_simp; ring
  have e2 : 1 + S04.cayley a = 2 * a / (a + Complex.I) := by unfold S04.cayley; field_simp; ring
  have e3 : 1 - S04.cayley c = 2 * Complex.I / (c + Complex.I) := by unfold S04.cayley; field_simp; ring
  have e4 : 1 + S04.cayley c = 2 * c / (c + Complex.I) := by unfold S04.cayley; field_simp; ring
  have kK : k * (a + Complex.I) = K * (c + Complex.I) := by
    rw [hk, hK]; push_cast; field_simp; linear_combination (-(1:ℂ)) * hI2
  have hm : markMap (S04.cayley a) (S04.cayley c) z = (S04.cayley a + k * S04.cayley c * z) / (1 + k * z) := by
    unfold markMap; simp only [k_eq h]; rfl
  have e5 : 1 + markMap (S04.cayley a) (S04.cayley c) z = 2 * (a + K * c * z) / ((a + Complex.I) * (1 + k * z)) := by
    rw [hm, eq_div_iff (mul_ne_zero h3' hD)]
    have : (1 + (S04.cayley a + k * S04.cayley c * z) / (1 + k * z)) * ((a + Complex.I) * (1 + k * z)) =
        (a + Complex.I) * ((1 + S04.cayley a) + k * z * (1 + S04.cayley c)) := by field_simp; ring
    rw [this, e2, e4]
    have q : (a + Complex.I) * (2 * a / (a + Complex.I) + k * z * (2 * c / (c + Complex.I))) =
        2 * a + (k * (a + Complex.I)) * z * (2 * c) / (c + Complex.I) := by field_simp
    rw [q, kK]; field_simp
  have e6 : 1 - markMap (S04.cayley a) (S04.cayley c) z = 2 * Complex.I * (1 + K * z) / ((a + Complex.I) * (1 + k * z)) := by
    rw [hm, eq_div_iff (mul_ne_zero h3' hD)]
    have : (1 - (S04.cayley a + k * S04.cayley c * z) / (1 + k * z)) * ((a + Complex.I) * (1 + k * z)) =
        (a + Complex.I) * ((1 - S04.cayley a) + k * z * (1 - S04.cayley c)) := by field_simp; ring
    rw [this, e1, e3]
    have q : (a + Complex.I) * (2 * Complex.I / (a + Complex.I) + k * z * (2 * Complex.I / (c + Complex.I))) =
        2 * Complex.I + (k * (a + Complex.I)) * z * (2 * Complex.I) / (c + Complex.I) := by field_simp
    rw [q, kK]; field_simp
  have e7 : uncayley (markMap (S04.cayley a) (S04.cayley c) z) = (a + K * c * z) / (1 + K * z) := by
    have hD' : 1 + z * k ≠ 0 := by rwa [mul_comm z k]
    have hK' : 1 + z * (K : ℂ) ≠ 0 := by rwa [mul_comm z _]
    unfold uncayley
    rw [e5, e6, mul_div_assoc', div_div_div_cancel_right₀ (mul_ne_zero h3' hD), div_eq_div_iff (by
      refine mul_ne_zero (mul_ne_zero two_ne_zero hI) hKz) hKz]
    ring
  have e8 : ((lam a c : ℝ) : ℂ) * z + (((c - a)⁻¹ : ℝ) : ℂ) = (1 + K * z) / (c - a) := by
    unfold lam; rw [hK]; push_cast; field_simp; ring
  rw [e7]
  unfold markChart
  rw [e8, inv_div]
  field_simp
  ring

variable {γ : ℝ}

/-- The dilation of a disk with two marks. -/
def lamD (d : RootedState × ℂ) : ℝ := lam (cinv d.1.2) (cinv d.2)

/-- The disk in the chart of the marking identity. -/
def mvD (γ : ℝ) (d : RootedState × ℂ) : HField := mv γ (ofStrip γ d.1.1.1) (cinv d.1.2) (cinv d.2)

theorem measurable_mvD (γ : ℝ) : Measurable (mvD γ) :=
  (measurable_mv γ).comp (((P91.measurable_ofStrip γ).comp measurable_fst.fst.fst).prodMk
    ((measurable_cinv.comp measurable_fst.snd).prodMk (measurable_cinv.comp measurable_snd)))

theorem marked_eq {d : RootedState × ℂ} (h : Marks d.1.2 d.2) :
    0 < lamD d ∧ markedField γ d = chg γ hWin (mulChart ((lamD d : ℝ) : ℂ)) (mvD γ d) := by
  obtain ⟨a, ha, ha'⟩ := cayley_cinv_ne h.hx1 h.hx
  obtain ⟨c, hc, hc'⟩ := cayley_cinv_ne h.hb1 h.hb
  have hac : a ≠ c := fun e => h.ne (by rw [ha, hc, e])
  have e1 : cinv d.1.2 = a := by unfold cinv; rw [ha']; simp
  have e2 : cinv d.2 = c := by unfold cinv; rw [hc']; simp
  have hl : lamD d = lam a c := by unfold lamD; rw [e1, e2]
  have hp := lam_pos hac
  refine ⟨hl ▸ hp, ?_⟩
  have hM := conf_mark a c
  have hD := conf_mul_half hp
  unfold markedField mvD mv ofStrip
  rw [hl, e1, e2, chg_comp γ hM hD, chg_comp γ S06P9.conf_log (hM.comp hD)]
  refine SRO5.chg_congr γ _ fun z hz => ?_
  have hz' : 0 < z.im := S03F1.mem_half.1 hz
  show Complex.log (uncayley (markMap d.1.2 d.2 z)) = Complex.log (markChart a c (((lam a c : ℝ) : ℂ) * z))
  rw [ha, hc, mark_eq hac hz']

theorem marked_bead {d : RootedState × ℂ} (h : Marks d.1.2 d.2) : Bead.of γ (markedField γ d) = Bead.of γ (mvD γ d) := by
  obtain ⟨h1, h2⟩ := marked_eq (γ := γ) h
  rw [h2]; exact S15A4.bead_dil h1 _

/-- A measurable version of `markedField`. -/
def markedVer (γ : ℝ) (d : RootedState × ℂ) : HField := chg γ hWin (mulChart ((Real.exp (Real.log (lamD d)) : ℝ) : ℂ)) (mvD γ d)

theorem measurable_lamD : Measurable lamD := by
  have m1 : Measurable fun d : RootedState × ℂ => cinv d.1.2 := measurable_cinv.comp measurable_fst.snd
  have m2 : Measurable fun d : RootedState × ℂ => cinv d.2 := measurable_cinv.comp measurable_snd
  exact ((m1.pow_const 2).add_const 1).div (((m2.sub m1).pow_const 2).const_mul 2)

theorem measurable_markedVer (γ : ℝ) : Measurable (markedVer γ) := by
  have h2 : Measurable fun d : RootedState × ℂ => (mvD γ d, Real.log (lamD d)) :=
    (measurable_mvD γ).prodMk (Real.measurable_log.comp measurable_lamD)
  have e : markedVer γ = (fun q : HField × ℝ => chg γ hWin (mulChart ((Real.exp q.2 : ℝ) : ℂ)) q.1) ∘
      fun d : RootedState × ℂ => (mvD γ d, Real.log (lamD d)) := by
    funext d; simp only [markedVer, Function.comp]
  rw [e]
  exact (S13K.measurable_dil γ).comp h2

theorem marked_ver {d : RootedState × ℂ} (h : Marks d.1.2 d.2) : markedField γ d = markedVer γ d := by
  obtain ⟨h1, h2⟩ := marked_eq (γ := γ) h
  rw [h2]; unfold markedVer; rw [Real.exp_log h1]

end CriticalFK.P281
