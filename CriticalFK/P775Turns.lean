import CriticalFK.P619Joint
import CriticalFK.P612InnerRotation
import CriticalFK.P625
import CriticalFK.P601

/-! P775: the inside of a cut of the sphere has a perimeter which does not change under rotations. Own copy of the
rotation lemmas of P619 (whose file `P619Core.lean` is still being changed). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P775
open S49 S08
open S04 (boundaryCircle)
open P619 (perim_le le_perim measurable_perim)

/-- The perimeter is invariant under all rotations. -/
def Turns (k : PField) : Prop := ∀ c : ℂ, ‖c‖ = 1 → perim 2 (chg 2 pWin (fun u => c * u) k) = perim 2 k

theorem turns_of_charted {k : PField} (h : Charted k) : Turns k := by
  intro c hc
  have h0 : c ≠ 0 := norm_ne_zero_iff.1 (by rw [hc]; norm_num)
  have h1 := h 0 (fun u => c * u) le_rfl one_pos (by fun_prop) (by fun_prop) (fun x _ y _ e => mul_left_cancel₀ h0 e)
    (by rintro _ ⟨u, hu, rfl⟩; simpa [ring, hc, h0] using hu)
    (by
      ext z; constructor
      · rintro ⟨u, hu, rfl⟩
        show ‖c * u‖ = 1
        rw [norm_mul, hc, one_mul]; exact hu
      · intro hz
        refine ⟨c⁻¹ * z, ?_, by field_simp⟩
        show ‖c⁻¹ * z‖ = 1
        rw [norm_mul, norm_inv, hc, inv_one, one_mul]; exact hz)
  have h2 := congrArg (fun μ : Measure ℂ => μ univ) h1
  have hm : Measurable fun u : ℂ => c * u := by fun_prop
  simp only [Measure.map_apply hm MeasurableSet.univ, preimage_univ] at h2
  exact h2

theorem perim_shift (k : PField) (s : ℝ) : perim 2 (shift k s) = ENNReal.ofReal (Real.exp s) * perim 2 k :=
  le_antisymm (perim_le (u := fun _ => s) continuousOn_const fun _ _ => le_rfl) (le_perim (u := fun _ => s) continuousOn_const fun _ _ => le_rfl)

theorem shift_shift (k : PField) (s s' : ℝ) : shift (shift k s) s' = shift k (s + s') := by
  ext φ; simp only [MoT.S03F1.shift_eval]; ring

theorem turns_shift {k : PField} {s : ℝ} (h : Turns (shift k s)) : Turns k := by
  intro c hc
  have h1 := h c hc
  have h2 : chg 2 pWin (fun u => c * u) (shift k s) = shift (chg 2 pWin (fun u => c * u) k) s :=
    S03S2.chg_add 2 (P612.rotation_conf hc) k (u := fun _ => s) continuousOn_const
  rw [h2, perim_shift, perim_shift] at h1
  have e0 : ENNReal.ofReal (Real.exp s) ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos s)).ne'
  exact (ENNReal.mul_right_inj e0 ENNReal.ofReal_ne_top).1 h1

theorem measurable_shift1 (s : ℝ) : Measurable fun h : PField => shift h s := P02.measurable_shift.comp (measurable_id.prodMk measurable_const)

/-- One Borel set of fields, null for all free disks, contains all fields whose perimeter turns. -/
theorem turns_null : ∃ N : Set PField, MeasurableSet N ∧ (∀ l : ℝ, 0 < l → discLaw 2 l N = 0) ∧ ∀ k ∉ N, Turns k := by
  have h1 : ∀ᵐ k ∂discLaw 2 1, Turns k := (P625.E1_charted_of 1 one_pos).mono fun k hk => turns_of_charted hk
  obtain ⟨N₁, hs, m1, h0⟩ := exists_measurable_superset_of_null (ae_iff.1 h1)
  have mF : Measurable fun h : PField => shift h (-Real.log (perim 2 h).toReal) :=
    P02.measurable_shift.comp (measurable_id.prodMk (Real.measurable_log.comp measurable_perim.ennreal_toReal).neg)
  refine ⟨_, mF m1, fun l hl => ?_, fun k hk => ?_⟩
  · have hsc := (P601.E1_marks_of 1 one_pos).2.2.2.2.1 l hl
    rw [mul_one] at hsc
    rw [hsc, Measure.smul_apply, Measure.map_apply (measurable_shift1 _) (mF m1), smul_eq_mul]
    refine mul_eq_zero_of_right _ (measure_mono_null_ae ?_ h0)
    filter_upwards [(P601.E1_marks_of 1 one_pos).2.1] with k hk hkN
    have h3 : perim 2 k = 1 := by
      have := hk.1.2.1
      rw [ENNReal.ofReal_one] at this; exact this
    have h4 : shift (shift k (Real.log l)) (-Real.log (perim 2 (shift k (Real.log l))).toReal) = k := by
      rw [perim_shift, h3, mul_one, Real.exp_log hl, ENNReal.toReal_ofReal hl.le, shift_shift, add_neg_cancel]
      ext φ; simp only [MoT.S03F1.shift_eval]; ring
    have h5 : shift (shift k (Real.log l)) (-Real.log (perim 2 (shift k (Real.log l))).toReal) ∈ N₁ := hkN
    rwa [h4] at h5
  · by_contra hc
    exact hk (hs fun h => hc (turns_shift h))

/-! ## Free insides -/

theorem ae_core {J : Measure (Rec deletedPlane)} (hJ : SphereCut J) (hF : InsideFree J) : ∀ᵐ r ∂J, Turns r.core.1 := by
  obtain ⟨N, mN, h0, hN⟩ := turns_null
  have mI : Measurable fun I : Core => N.indicator (fun _ => (1 : ℝ≥0∞)) I.1 := (measurable_const.indicator mN).comp measurable_fst
  have h1 := hF (fun _ => 1) _ measurable_const mI
  have h2 : ∫⁻ r, 1 * refresh (fun I : Core => N.indicator (fun _ => (1 : ℝ≥0∞)) I.1) r.core ∂J = 0 := by
    rw [← lintegral_zero (μ := J)]
    refine lintegral_congr_ae ?_
    · filter_upwards [hJ.valid] with r hr
      have hl : 0 < (perim 2 r.core.1).toReal := ENNReal.toReal_pos hr.finite.1.1.ne' hr.finite.1.2.1.ne
      have hsf := (P601.E1_marks_of _ hl).1
      have h3 : ∫⁻ I', N.indicator (fun _ => (1 : ℝ≥0∞)) I'.1 ∂coreLaw (perim 2 r.core.1).toReal = 0 := by
        rw [coreLaw, lintegral_prod _ mI.aemeasurable]
        simp only [lintegral_const, measure_univ, mul_one]
        rw [lintegral_indicator_const mN, h0 _ hl, mul_zero]
      simp only [refresh, h3, mul_zero]
  rw [h2] at h1
  simp only [one_mul] at h1
  have mc : AEMeasurable (fun r : Rec deletedPlane => N.indicator (fun _ => (1 : ℝ≥0∞)) r.core.1) J := mI.comp_aemeasurable hJ.meas.2.2.2
  filter_upwards [(lintegral_eq_zero_iff' mc).1 h1] with r hr
  refine hN _ fun hrN => ?_
  simp [indicator_of_mem hrN] at hr

end CriticalFK.P775
