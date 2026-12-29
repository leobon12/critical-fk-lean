import CriticalFK.S05DefsStrip
import CriticalFK.P91Boundary
import CriticalFK.P90Units

/-! P105: the split of a strip field at the two ends is, up to the boundary unit, the pair
(length of the positive ray, length of the negative ray) of its half-plane field. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.Anc6
open scoped NNReal ENNReal Real

namespace CriticalFK.P105
open CriticalFK.S05

/-- The factor between the lengths of MoT and those of Section 4. -/
def lenUnit (γ : ℝ) : ℝ := S04.boundaryScale γ / S04.gap γ

theorem lenUnit_pos {γ : ℝ} (h : S04.Subcritical γ) : 0 < lenUnit γ := by
  refine div_pos ?_ (P90.gap_pos (P90.sub_mem h))
  unfold S04.boundaryScale
  rw [ite_eq_right h.2.ne]
  exact (P90.scale_spec h).1

theorem halfLength_unit {γ : ℝ} (h : S04.Subcritical γ) (g : HField) :
    S04.halfLength γ g = ENNReal.ofReal (lenUnit γ) • qLen γ g := by
  rw [P91.halfLength_eq h.2.ne, lenUnit, ENNReal.ofReal_div_of_pos (P90.gap_pos (P90.sub_mem h)), div_eq_mul_inv]

theorem neg_cayley_im (x : ℝ) : (S04.cayley x / (-1)).im = 2 * x / (x ^ 2 + 1) := by
  have h0 : x * x + 1 ≠ 0 := by nlinarith [mul_self_nonneg x]
  rw [div_neg, div_one, P91.cayley_eq, neg_sub, Complex.sub_im, Complex.div_im]
  simp [Complex.normSq_apply, pow_two]

/-- The point `-1` sees `z` within the first half turn exactly when `z` is on the lower side. -/
theorem turn_lt {z : ℂ} (h : (z / (-1)).im ≠ 0) : S04.turn (-1) z < 1 / 2 ↔ 0 < (z / (-1)).im := by
  have hp : 0 < 2 * π := by positivity
  unfold S04.turn
  rcases lt_or_gt_of_ne h with h1 | h1
  · have h2 : (z / (-1)).arg < 0 := Complex.arg_neg_iff.2 h1
    have h3 := Complex.neg_pi_lt_arg (z / (-1))
    rw [ite_eq_right (not_le.2 h2)]
    refine ⟨fun h4 => ?_, fun h4 => absurd h4 (not_lt.2 h1.le)⟩
    have h5 : -(1 / 2) < (z / (-1)).arg / (2 * π) := by
      rw [lt_div_iff₀ hp]; linarith
    linarith
  · have h2 : 0 ≤ (z / (-1)).arg := Complex.arg_nonneg_iff.2 h1.le
    have h3 : (z / (-1)).arg < π := Complex.arg_lt_pi_iff.2 (Or.inr h)
    rw [ite_eq_left h2, div_lt_iff₀ hp]
    exact ⟨fun _ => h1, fun _ => by linarith⟩

theorem turn_one : S04.turn (-1) 1 = 1 / 2 := by
  have : (1 : ℂ) / (-1) = -1 := by norm_num
  unfold S04.turn
  rw [this, Complex.arg_neg_one, ite_eq_left Real.pi_pos.le]
  field_simp

/-- The first arc is the positive ray. -/
theorem bd_arc {x : ℝ} (hx : x ≠ 0) : P91.bd x ∈ S04.initialArc (-1) (S04.turn (-1) 1) ↔ 0 < x := by
  have h1 : 0 < x ^ 2 + 1 := by positivity
  have h2 : (P91.bd x / (-1)).im = 2 * x / (x ^ 2 + 1) := by rw [P91.bd_ne hx, neg_cayley_im]
  have h3 : (P91.bd x / (-1)).im ≠ 0 := by
    rw [h2]; exact div_ne_zero (mul_ne_zero two_ne_zero hx) h1.ne'
  rw [turn_one]
  show (P91.bd x ∈ S04.boundaryCircle ∧ S04.turn (-1) (P91.bd x) < 1 / 2) ↔ 0 < x
  rw [turn_lt h3, h2, and_iff_right (P91.bd_mem x)]
  constructor
  · intro h
    have := (div_pos_iff_of_pos_right h1).1 h
    linarith
  · intro h; positivity

theorem measurable_arcSet : MeasurableSet (S04.initialArc (-1) (S04.turn (-1) 1)) := by
  have h : Measurable (S04.turn (-1)) := by
    unfold S04.turn
    have h1 : Measurable fun z : ℂ => (z / (-1)).arg := Complex.measurable_arg.comp (measurable_id.div_const _)
    exact Measurable.ite (measurableSet_le measurable_const h1) (h1.div_const _) ((h1.div_const _).add_const _)
  exact (isClosed_eq continuous_norm continuous_const).measurableSet.inter (measurableSet_lt h measurable_const)

theorem ray_right : Side.right.ray = Ioi (0 : ℝ) := by
  ext x; simp [Side.ray, Side.sign]

/-- The split of a half-plane field with finite banks. -/
theorem split_banks {γ : ℝ} (h : S04.Subcritical γ) {f : S04.StripField}
    (h1 : bankTotal γ (chg γ hWin Complex.log f) .left ≠ ⊤) (h2 : bankTotal γ (chg γ hWin Complex.log f) .right ≠ ⊤) :
    let ν := (S04.diskState γ f).2.2
    ((S04.arcMeasure ν (-1) 1 univ).toReal, (((ν : Measure ℂ) univ).toReal - (S04.arcMeasure ν (-1) 1 univ).toReal)) =
      (lenUnit γ * (bankTotal γ (chg γ hWin Complex.log f) .right).toReal,
        lenUnit γ * (bankTotal γ (chg γ hWin Complex.log f) .left).toReal) := by
  set g := chg γ hWin Complex.log f with hg
  have hc := (lenUnit_pos h).le
  have mb := P91.measurable_bd
  have hm : S04.halfLength γ g = ENNReal.ofReal (lenUnit γ) • qLen γ g := halfLength_unit h g
  have hU : (S04.halfLength γ g).map P91.bd univ = ENNReal.ofReal (lenUnit γ) * (bankTotal γ g .left + bankTotal γ g .right) := by
    rw [Measure.map_apply mb MeasurableSet.univ, preimage_univ, hm, Measure.smul_apply, smul_eq_mul, P90.qLen_univ]
  have hfin : IsFiniteMeasure ((S04.halfLength γ g).map P91.bd) :=
    ⟨by rw [hU]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.2 ⟨h1.lt_top, h2.lt_top⟩)⟩
  have hν : ((S04.diskState γ f).2.2 : Measure ℂ) = (S04.halfLength γ g).map P91.bd := by
    rw [P91.lengthState_eq, P91.finiteVersion_coe]
  have hA : (S04.halfLength γ g).map P91.bd (S04.initialArc (-1) (S04.turn (-1) 1)) = ENNReal.ofReal (lenUnit γ) * bankTotal γ g .right := by
    rw [Measure.map_apply mb measurable_arcSet, hm, Measure.smul_apply, smul_eq_mul, bankTotal_eq, ray_right, S13R1.qLen_diff,
      S13R1.qLen_diff γ g (Ioi 0)]
    congr 2
    ext x
    constructor
    · rintro ⟨hx, hx0⟩; exact ⟨(bd_arc hx0).1 hx, hx0⟩
    · rintro ⟨hx, hx0⟩; exact ⟨(bd_arc hx0).2 hx, hx0⟩
  intro ν
  have e1 : (S04.arcMeasure ν (-1) 1 univ).toReal = lenUnit γ * (bankTotal γ g .right).toReal := by
    unfold S04.arcMeasure
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, hν, hA, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc]
  refine Prod.ext e1 ?_
  show ((ν : Measure ℂ) univ).toReal - (S04.arcMeasure ν (-1) 1 univ).toReal = _
  rw [e1, hν, hU, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc, ENNReal.toReal_add h1 h2]
  ring

end CriticalFK.P105
