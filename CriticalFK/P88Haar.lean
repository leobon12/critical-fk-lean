import CriticalFK.P88Aut

/-! P88, part B: `automorphismLaw` is a probability in the Haar class. Right
translation is a skew product of a conformal map of the parameter disk and rotations;
inversion likewise; left translation is conjugate to right translation by inversion. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal Classical ComplexConjugate

namespace CriticalFK.P88
open S04

def lamB : Measure ℂ := volume.restrict (Metric.ball (0:ℂ) 1)
def lamT : Measure ℝ := volume.restrict (Ioo (0:ℝ) (2*Real.pi))
instance : SFinite lamB := by unfold lamB; infer_instance
instance : SFinite lamT := by unfold lamT; infer_instance

def cis' (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I)

theorem cis'_norm (t : ℝ) : ‖cis' t‖ = 1 := Complex.norm_exp_ofReal_mul_I t
theorem cis'_add (s t : ℝ) : cis' (s + t) = cis' s * cis' t := by
  unfold cis'; rw [← Complex.exp_add]; congr 1; push_cast; ring
theorem cis'_neg (t : ℝ) : cis' (-t) = conj (cis' t) := by
  unfold cis'; rw [← Complex.exp_conj]; congr 1; simp
theorem cis'_period (n : ℤ) (t : ℝ) : cis' (t + n * (2 * Real.pi)) = cis' t := by
  rw [cis'_add]
  have : cis' (n * (2 * Real.pi)) = 1 := by
    unfold cis'
    rw [Complex.exp_eq_one_iff]
    exact ⟨n, by push_cast; ring⟩
  rw [this, mul_one]
theorem measurable_cis' : Measurable cis' := by unfold cis'; fun_prop

theorem autParameter_eq {a : ℂ} (ha : ‖a‖ < 1) (t : ℝ) : autParameter (a, t) = ⟨(a, cis' t), ha, cis'_norm t⟩ := by
  have H : ∃ g : DiskAut, g.1 = (a, Complex.exp ((t : ℂ) * Complex.I)) := ⟨⟨(a, cis' t), ha, cis'_norm t⟩, rfl⟩
  unfold autParameter
  rw [dite_eq_left H]
  exact Subtype.ext H.choose_spec

theorem autParameter_off {a : ℂ} (ha : ¬‖a‖ < 1) (t : ℝ) : autParameter (a, t) = autIdentity := by
  unfold autParameter
  exact dite_eq_right fun ⟨g, hg⟩ => ha (by have := g.2.1; rw [hg] at this; exact this)

theorem measurable_autParameter : Measurable autParameter := by
  have e : (fun p : ℂ × ℝ => (autParameter p).1) = fun p => if ‖p.1‖ < 1 then (p.1, cis' p.2) else (0, 1) := by
    funext ⟨a, t⟩
    by_cases h : ‖a‖ < 1
    · rw [autParameter_eq h]; simp [h]
    · rw [autParameter_off h]; simp only [h, ↓reduceIte]; rfl
  have h : Measurable (fun p : ℂ × ℝ => (autParameter p).1) := by
    rw [e]
    exact Measurable.ite (measurableSet_lt measurable_fst.norm measurable_const)
      (measurable_fst.prodMk (measurable_cis'.comp measurable_snd)) measurable_const
  exact h.subtype_mk (h := fun p => (autParameter p).2)

instance prob_aut : IsProbabilityMeasure automorphismLaw := by
  have h1 : IsProbabilityMeasure ((ENNReal.ofReal Real.pi)⁻¹ • volume.restrict (Metric.ball (0:ℂ) 1)) := ⟨by
    rw [Measure.smul_apply, Measure.restrict_apply_univ, Complex.volume_ball, smul_eq_mul]
    have e : (NNReal.pi : ℝ≥0∞) = ENNReal.ofReal Real.pi := by
      rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
    simp only [ENNReal.ofReal_one, one_pow, one_mul, e]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 Real.pi_pos).ne' ENNReal.ofReal_ne_top⟩
  have h2 : IsProbabilityMeasure ((ENNReal.ofReal (2*Real.pi))⁻¹ • volume.restrict (Ioo (0:ℝ) (2*Real.pi))) := ⟨by
    rw [Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 Real.two_pi_pos).ne' ENNReal.ofReal_ne_top⟩
  unfold automorphismLaw
  infer_instance

/-- Almost every automorphism, read in the parameters. -/
theorem ae_aut_iff {S : Set DiskAut} (hS : MeasurableSet S) :
    (∀ᵐ g ∂automorphismLaw, g ∈ S) ↔ ∀ᵐ a ∂lamB, ∀ᵐ t ∂lamT, autParameter (a, t) ∈ S := by
  have hm := measurable_autParameter hS
  have e : (((ENNReal.ofReal Real.pi)⁻¹ • volume.restrict (Metric.ball (0:ℂ) 1)).prod
    ((ENNReal.ofReal (2*Real.pi))⁻¹ • volume.restrict (Ioo (0:ℝ) (2*Real.pi)))) =
      ((ENNReal.ofReal Real.pi)⁻¹ * (ENNReal.ofReal (2*Real.pi))⁻¹) • lamB.prod lamT := by
    rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]; rfl
  unfold automorphismLaw
  rw [e]
  refine (ae_map_iff (p := fun g => g ∈ S) measurable_autParameter.aemeasurable hS).trans ?_
  rw [Measure.ae_ennreal_smul_measure_iff]
  · exact Measure.ae_prod_iff_ae_ae hm
  · exact mul_ne_zero (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top) (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top)

/-! ### Rotations and conformal maps keep null sets -/

theorem ae_line {p : ℂ → Prop} (h : ∀ᵐ t ∂lamT, p (cis' t)) : ∀ᵐ t : ℝ, p (cis' t) := by
  unfold lamT at h
  rw [ae_restrict_iff' measurableSet_Ioo] at h
  have h1 : ∀ᵐ t : ℝ, ∀ n : ℤ, (t + n * (2 * Real.pi) ∈ Ioo (0:ℝ) (2*Real.pi) → p (cis' (t + n * (2 * Real.pi)))) :=
    ae_all_iff.2 fun n => (measurePreserving_add_right volume ((n:ℝ) * (2 * Real.pi))).quasiMeasurePreserving.ae h
  have h2 : ∀ᵐ t : ℝ, t ∉ range fun n : ℤ => (n:ℝ) * (2 * Real.pi) :=
    measure_eq_zero_iff_ae_notMem.1 ((countable_range _).measure_zero volume)
  filter_upwards [h1, h2] with t h3 h4
  have hp := Real.two_pi_pos
  have h5 := h3 (-⌊t / (2 * Real.pi)⌋)
  rw [cis'_period] at h5
  refine h5 ?_
  have h6 := Int.floor_le (t / (2 * Real.pi))
  have h7 := Int.lt_floor_add_one (t / (2 * Real.pi))
  rw [le_div_iff₀ hp] at h6
  rw [div_lt_iff₀ hp] at h7
  push_cast
  refine ⟨lt_of_le_of_ne (by linarith) fun h => h4 ⟨⌊t / (2 * Real.pi)⌋, ?_⟩, by linarith⟩
  simp only; linarith

theorem ae_rot {p : ℂ → Prop} (h : ∀ᵐ t ∂lamT, p (cis' t)) {r : ℂ} (hr : ‖r‖ = 1) : ∀ᵐ t ∂lamT, p (cis' t * r) := by
  have h1 := (measurePreserving_add_right (volume : Measure ℝ) r.arg).quasiMeasurePreserving.ae (ae_line h)
  have e : cis' r.arg = r := by
    have := Complex.norm_mul_exp_arg_mul_I r
    rwa [hr, Complex.ofReal_one, one_mul] at this
  refine (ae_restrict_of_ae h1 : ∀ᵐ t ∂lamT, _).mono fun t ht => ?_
  rwa [cis'_add, e] at ht

theorem ae_conj {p : ℂ → Prop} (h : ∀ᵐ t ∂lamT, p (cis' t)) : ∀ᵐ t ∂lamT, p (conj (cis' t)) := by
  have h1 := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae (ae_line h)
  refine (ae_restrict_of_ae h1 : ∀ᵐ t ∂lamT, _).mono fun t ht => ?_
  rwa [cis'_neg] at ht

/-- A map of the disk into itself with a differentiable left inverse. -/
theorem ae_ball {p : ℂ → Prop} (h : ∀ᵐ a ∂lamB, p a) {φ ψ : ℂ → ℂ}
    (hφ : ∀ a, ‖a‖ < 1 → ‖φ a‖ < 1) (hψ : DifferentiableOn ℂ ψ (Metric.ball 0 1)) (hi : ∀ a, ‖a‖ < 1 → ψ (φ a) = a) :
    ∀ᵐ a ∂lamB, p (φ a) := by
  unfold lamB at h ⊢
  rw [ae_restrict_iff' Metric.isOpen_ball.measurableSet] at h ⊢
  have h0 : volume ({a : ℂ | ¬(a ∈ Metric.ball (0:ℂ) 1 → p a)}) = 0 := h
  have hsub : {a : ℂ | ¬(a ∈ Metric.ball (0:ℂ) 1 → p a)} ⊆ Metric.ball (0:ℂ) 1 := fun a ha => by
    simp only [mem_ofPred_eq, Classical.not_imp] at ha; exact ha.1
  have h1 := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    ((hψ.mono hsub).restrictScalars ℝ) h0
  refine measure_mono_null (fun a ha => ?_) h1
  simp only [mem_compl_iff, mem_ofPred_eq, Classical.not_imp] at ha
  have ha' : ‖a‖ < 1 := by simpa using ha.1
  exact ⟨φ a, by simp only [mem_ofPred_eq, Classical.not_imp]; exact ⟨by simpa using hφ a ha', ha.2⟩, hi a ha'⟩

theorem autMap_diff (g : DiskAut) : DifferentiableOn ℂ (autMap g) (Metric.ball 0 1) := by
  intro z hz
  have hz' : ‖z‖ ≤ 1 := by simpa using (Metric.ball_subset_closedBall hz)
  have : autMap g = fun z => g.1.2 * (z - g.1.1) / (1 - conj g.1.1 * z) := rfl
  rw [this]
  have h1 : DifferentiableAt ℂ (fun z : ℂ => g.1.2 * (z - g.1.1)) z := by fun_prop
  have h2 : DifferentiableAt ℂ (fun z : ℂ => 1 - conj g.1.1 * z) z :=
    (differentiableAt_const _).sub (differentiableAt_id.const_mul _)
  exact (h1.div h2 (one_sub_ne g.2.1 hz')).differentiableWithinAt

end CriticalFK.P88
