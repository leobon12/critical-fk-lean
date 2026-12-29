import CriticalFK.P156RawScale
import CriticalFK.P229Laws
import CriticalFK.P149CornerUniqueness

/-! P470: scaling of the law of the lengths. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P470
open F04 S07 P156

variable {l : ℝ≥0}

/-- The path `t ↦ l v(t/l)` with the lifetime `l ζ`. -/
def scP (hl : 0 < l) (v : CornerPath) : CornerPath := ((l : ℝ≥0∞) * v.1, dl hl v.2)

theorem measurable_scP (hl : 0 < l) : Measurable (scP hl) :=
  (measurable_fst.const_mul _).prodMk ((measurable_dl hl).comp measurable_snd)

theorem scP_val (hl : 0 < l) (v : CornerPath) (t : ℝ≥0) : (scP hl v).2.val (l * t) = dz l (v.2.val t) := by
  show dz l (v.2.val (l * t / l)) = _
  rw [mul_div_cancel_left₀ _ hl.ne']

theorem scP_lt (hl : 0 < l) (v : CornerPath) (t : ℝ≥0) : ((l * t : ℝ≥0) : ℝ≥0∞) < (scP hl v).1 ↔ (t : ℝ≥0∞) < v.1 := by
  show ((l * t : ℝ≥0) : ℝ≥0∞) < l * v.1 ↔ _
  rw [ENNReal.coe_mul]
  exact ENNReal.mul_lt_mul_iff_right (by simpa using hl.ne') ENNReal.coe_ne_top

/-- Scaling of a whole path. -/
def scF (l : ℝ≥0) (x : CoordinatePath) : CoordinatePath := fun s => dz l (x (s / l))

theorem measurable_scF : Measurable (scF l) :=
  Measurable.of_eval fun s => (by unfold dz; fun_prop : Measurable (dz l)).comp (measurable_pi_apply _)

theorem prefix_scale (hl : 0 < l) (x : CoordinatePath) (t : ℝ≥0) :
    stoppedPrefix (l * t) (scF l x) = scF l (stoppedPrefix t x) := by
  funext s
  show dz l (x (min s (l * t) / l)) = dz l (x (min (s / l) t))
  congr 2
  rcases le_total s (l * t) with h | h
  · rw [min_eq_left h, min_eq_left ((div_le_iff₀' hl).2 h)]
  · rw [min_eq_right h, min_eq_right ((le_div_iff₀' hl).2 h), mul_div_cancel_left₀ _ hl.ne']

theorem dz_inv (hl : 0 < l) (x : ℝ × ℝ) : dz l⁻¹ (dz l x) = x := by
  have hl' : (l : ℝ) ≠ 0 := by exact_mod_cast hl.ne'
  unfold dz; ext; simp [hl']; simp [hl']

theorem scP_inv (hl : 0 < l) (v : CornerPath) : scP (inv_pos.2 hl) (scP hl v) = v := by
  refine Prod.ext ?_ (Subtype.ext (funext fun t => ?_))
  · show ((l⁻¹ : ℝ≥0) : ℝ≥0∞) * ((l : ℝ≥0∞) * v.1) = v.1
    rw [← mul_assoc, ← ENNReal.coe_mul, inv_mul_cancel₀ hl.ne', ENNReal.coe_one, one_mul]
  · show dz l⁻¹ (dz l (v.2.val (t / l⁻¹ / l))) = _
    rw [dz_inv hl, div_inv_eq_mul, mul_div_cancel_right₀ _ hl.ne']

/-- The scaling as an equivalence. -/
def scE (hl : 0 < l) : CornerPath ≃ᵐ CornerPath where
  toFun := scP hl
  invFun := scP (inv_pos.2 hl)
  left_inv := scP_inv hl
  right_inv v := by
    have h := scP_inv (inv_pos.2 hl) v
    convert h using 3 <;> simp
  measurable_toFun := measurable_scP hl
  measurable_invFun := measurable_scP _

/-- **Scaling of the law of the lengths.** -/
theorem corner_scale (hl : 0 < l) {z : ℝ × ℝ} (hz : z ∈ positiveQuadrant) :
    cornerLaw (dz l z) = (cornerLaw z).map (scP hl) := by
  have hl' : (0 : ℝ) < l := hl
  have hz' := (dz_quad hl z).2 hz
  have h1 := P229.cornerLaw_spec hz
  have h2 := P229.cornerLaw_spec hz'
  have hP := P164.rawCauchyLaw_spec
  have hS := measurable_scP hl
  have := h1.1; have := h2.1; have := hP.1
  refine P149.cornerTransform_unique h2 ⟨(Measure.isProbabilityMeasure_map_iff hS.aemeasurable).2 h1.1, h2.2.1, ?_, fun t => ?_⟩
  · refine ((scE hl).measurableEmbedding.ae_map_iff).2 ?_
    filter_upwards [h1.2.2.1] with v ⟨a, b, c, d, e⟩
    have hs : ∀ t : ℝ≥0, t = l * (t / l) := fun t => (mul_div_cancel₀ t hl.ne').symm
    show (scP hl v).2.val 0 = _ ∧ 0 < (scP hl v).1 ∧ (scP hl v).1 < ⊤ ∧ _ ∧ _
    refine ⟨?_, ENNReal.mul_pos (by simpa using hl.ne') b.ne', ENNReal.mul_lt_top ENNReal.coe_lt_top c, fun t ht => ?_, fun t ht => ?_⟩
    · have := scP_val hl v 0
      rwa [mul_zero, a] at this
    · change ((t : ℝ≥0) : ℝ≥0∞) < (scP hl v).1 at ht
      show (scP hl v).2.val t ∈ _
      rw [hs t] at ht ⊢
      rw [scP_val]
      exact (dz_quad hl _).2 (d _ ((scP_lt hl v _).1 ht))
    · change (scP hl v).1 ≤ ((t : ℝ≥0) : ℝ≥0∞) at ht
      show (scP hl v).2.val t = _
      rw [hs t] at ht ⊢
      rw [scP_val, e _ (not_lt.1 fun h => absurd ((scP_lt hl v _).2 h) (not_lt.2 ht))]
      simp [dz]
  · rw [← h2.2.2.2 t]
    have m1 : Measurable fun v : CornerPath => stoppedPrefix t v.2.val :=
      (measurable_stoppedPrefix t).comp (measurable_subtype_coe.comp measurable_snd)
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    rw [lintegral_map hf m1, lintegral_map hf m1, corner_prefix hP hz' h2 t hf]
    have hs : MeasurableSet {v : CornerPath | (t : ℝ≥0∞) < v.1} := measurableSet_lt measurable_const measurable_fst
    rw [← lintegral_indicator hs, lintegral_map (f := {v : CornerPath | (t : ℝ≥0∞) < v.1}.indicator fun v => f (stoppedPrefix t v.2.val)) ((hf.comp m1).indicator hs) hS]
    have hs' : MeasurableSet {v : CornerPath | ((t / l : ℝ≥0) : ℝ≥0∞) < v.1} := measurableSet_lt measurable_const measurable_fst
    have ht : t = l * (t / l) := (mul_div_cancel₀ t hl.ne').symm
    have e1 : ∀ v : CornerPath, {v : CornerPath | (t : ℝ≥0∞) < v.1}.indicator (fun v => f (stoppedPrefix t v.2.val)) (scP hl v) =
        {v : CornerPath | ((t / l : ℝ≥0) : ℝ≥0∞) < v.1}.indicator (fun v => (f ∘ scF l) (stoppedPrefix (t / l) v.2.val)) v := by
      intro v
      have h3 : (t : ℝ≥0∞) < (scP hl v).1 ↔ ((t / l : ℝ≥0) : ℝ≥0∞) < v.1 := by
        conv_lhs => rw [ht]
        exact scP_lt hl v _
      have h4 : stoppedPrefix t (scP hl v).2.val = scF l (stoppedPrefix (t / l) v.2.val) := by
        rw [← prefix_scale hl, ← ht]; rfl
      simp only [indicator, mem_ofPred_eq, h3, h4, Function.comp_apply]
    simp only [e1]
    rw [lintegral_indicator hs', corner_prefix hP hz h1 (t / l) (hf.comp measurable_scF)]
    conv_rhs => rw [← raw_scale hP hl]
    have m2 : Measurable fun w : CadlagPath => (if (w, t) ∈ Al (dz l z) then
        ENNReal.ofReal (1 / ((dz l z + w.val t).1 + (dz l z + w.val t).2) ^ 2) else 0) * f (stoppedPrefix t (translatedPath (dz l z) w)) := by
      refine Measurable.mul (Measurable.ite ((measurable_prodMk_right (y := t)) (measurableSet_Al _)) ?_ measurable_const)
        (hf.comp ((measurable_stoppedPrefix t).comp (measurable_translatedPath _)))
      exact measurable_rate.comp (measurable_const.add (measurable_val t))
    rw [lintegral_map m2 (measurable_dl hl), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun w => ?_
    have h5 : stoppedPrefix t (translatedPath (dz l z) (dl hl w)) = scF l (stoppedPrefix (t / l) (translatedPath z w)) := by
      rw [← prefix_scale hl, ← ht]
      congr 1
      funext s
      show dz l z + dz l (w.val (s / l)) = dz l (z + w.val (s / l))
      ext <;> simp [dz, mul_add]
    have h6 : (dl hl w, t) ∈ Al (dz l z) ↔ (w, t / l) ∈ Al z := by
      conv_lhs => rw [ht]
      exact Al_scale hl z w _
    have h7 : dz l z + (dl hl w).val t = dz l (z + w.val (t / l)) := by
      conv_lhs => rw [ht]
      exact dl_val hl z w _
    rw [h5, h7, Function.comp_apply]
    simp only [h6]
    split_ifs with h
    · rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _)]
      congr 2
      simp only [dz]
      have := Al_quad h
      have h8 : (0 : ℝ) < (z + w.val (t / l)).1 + (z + w.val (t / l)).2 := add_pos this.1 this.2
      field_simp
    · simp

end CriticalFK.P470
