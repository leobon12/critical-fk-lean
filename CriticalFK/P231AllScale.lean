import CriticalFK.P231Regap
import CriticalFK.P231Dil

/-! P231: a half-plane field is good if its exploration `S44.crit` scales correctly for ALMOST ALL factors. If two fields which
differ by one factor are both good, then their explorations are similar with exactly this factor (averaging over the factor). -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P231
open S05

/-- The time factor of the dilation by `e^v`. -/
def sq (v : ℝ) : ℝ≥0 := (Real.exp v ^ 2).toNNReal

theorem sq_coe (v : ℝ) : ((sq v : ℝ≥0) : ℝ) = Real.exp v ^ 2 := Real.coe_toNNReal _ (sq_nonneg _)
theorem sq_pos (v : ℝ) : 0 < sq v := Real.toNNReal_pos.2 (pow_pos (Real.exp_pos v) 2)
theorem sq_add (v w : ℝ) : sq (v + w) = sq v * sq w := by
  apply NNReal.coe_injective
  rw [NNReal.coe_mul, sq_coe, sq_coe, sq_coe, Real.exp_add]; ring

/-- Two geometries similar to a third one are similar. -/
theorem Similar.cancel {a b : ℝ≥0} {g g' k : Geometry} (h : Similar a g k) (h' : Similar b g' k) {c : ℝ≥0} (e : a = c * b) :
    Similar c g g' := by
  have hb := h'.pos
  have hc : 0 < c := by
    rcases eq_or_ne c 0 with h0 | h0
    · rw [h0, zero_mul] at e; exact absurd e h.pos.ne'
    · exact pos_iff_ne_zero.2 h0
  have rb : Real.sqrt b ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hb)).ne'
  have rc : Real.sqrt c ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hc)).ne'
  have ra : Real.sqrt a = Real.sqrt c * Real.sqrt b := by rw [e, NNReal.coe_mul, Real.sqrt_mul c.coe_nonneg]
  have back : ∀ s : ℝ≥0, b * (b⁻¹ * s) = s := fun s => mul_inv_cancel_left₀ hb.ne' s
  have fwd : ∀ s : ℝ≥0, a * (b⁻¹ * s) = c * s := fun s => by rw [e, mul_assoc, back]
  refine ⟨hc, fun s => ?_, fun s => ?_, fun s => ?_, fun s t => ?_⟩
  · have h1 := h.full (b⁻¹ * s)
    have h2 := h'.full (b⁻¹ * s)
    rw [back] at h2; rw [fwd, h2] at h1
    have rb' : (Real.sqrt b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 rb
    have rc' : (Real.sqrt c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 rc
    rw [ra, Complex.ofReal_mul, div_eq_div_iff rb' (mul_ne_zero rc' rb')] at h1
    rw [eq_div_iff rc']
    exact mul_right_cancel₀ rb' (by rw [mul_assoc]; exact h1)
  · have h1 := h.driver (b⁻¹ * s)
    have h2 := h'.driver (b⁻¹ * s)
    rw [back] at h2; rw [fwd, h2] at h1
    rw [ra, div_eq_div_iff rb (mul_ne_zero rc rb)] at h1
    rw [eq_div_iff rc]
    exact mul_right_cancel₀ rb (by rw [mul_assoc]; exact h1)
  · have h1 := h.sign (b⁻¹ * s)
    have h2 := h'.sign (b⁻¹ * s)
    rw [back] at h2; rw [fwd] at h1
    exact h2.symm.trans h1
  · have h1 := h.exc (b⁻¹ * s) (b⁻¹ * t)
    have h2 := h'.exc (b⁻¹ * s) (b⁻¹ * t)
    rw [back, back] at h2; rw [fwd, fwd] at h1
    exact h2.symm.trans h1

theorem dil_dil {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : HField) : dil b (dil a h) = dil (a * b) h := by
  have c1 := dil_conf ha
  have c2 := dil_conf hb
  unfold dil
  rw [IGBlueprint.Lib.N4_6FieldCompose.pullAdd_comp c1.diff c1.inj c1.maps continuousOn_const c2.diff c2.inj c2.maps continuousOn_const]
  simp only [add_zero]
  refine IGBlueprint.Lib.PullAddCongr.pullAdd_congr (V := hWin) (fun z _ => ?_) _ _
  show (a : ℂ) * ((b : ℂ) * z) = ((a * b : ℝ) : ℂ) * z
  push_cast; ring

/-- The exploration of `h` scales correctly for almost all factors. -/
def AllScale (h : HField) : Prop :=
  ∀ᵐ v : ℝ, Similar (sq v) (S44.crit h) (S44.crit (dil (Real.exp v) h))

/-- **Two good fields which differ by a dilation have similar explorations.** -/
theorem similar_of_scale {h : HField} {ρ : ℝ} (hρ : 0 < ρ) (h1 : AllScale h) (h2 : AllScale (dil ρ h)) :
    Similar (ρ ^ 2).toNNReal (S44.crit h) (S44.crit (dil ρ h)) := by
  obtain ⟨w, rfl⟩ : ∃ w, Real.exp w = ρ := ⟨Real.log ρ, Real.exp_log hρ⟩
  have h3 : ∀ᵐ v : ℝ, Similar (sq (w + v)) (S44.crit h) (S44.crit (dil (Real.exp (w + v)) h)) :=
    (measurePreserving_add_left volume w).quasiMeasurePreserving.ae h1
  obtain ⟨v, h4, h5⟩ := (h3.and h2).exists
  rw [Real.exp_add, ← dil_dil (Real.exp_pos _) (Real.exp_pos _)] at h4
  exact h4.cancel h5 (sq_add w v)

end CriticalFK.P231
