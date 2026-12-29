import CriticalFK.P794Kernel

/-! P794: both sides of a loop on the sphere are refreshed; the identity on rectangles. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P794
open S49

theorem rim_meas : Measurable (Rim.core) := by
  unfold Rim.core; fun_prop

theorem A_meas : Measurable fun r : Rec deletedPlane => r.rim.core :=
  rim_meas.comp measurable_snd.snd.fst

theorem B_meas : Measurable fun r : Rec deletedPlane => r.core := measurable_snd.snd.snd

/-- What almost every cut satisfies. -/
def Good (r : Rec deletedPlane) : Prop :=
  per r.rim.core = per r.core ∧ 0 < per r.core ∧ mass 2 r.rim.core.1 < ⊤ ∧ mass 2 r.core.1 < ⊤

theorem ae_good (hA : S49.E3_area) {J : Measure (Rec deletedPlane)} (H : SphereCut J) :
    ∀ᵐ r ∂J, Good r := by
  filter_upwards [H.valid, hA J H] with r hr ha
  have h0 : ‖r.rim.1‖ ≤ radius 0 := by rw [P617.sphere_rim_zero hr, norm_zero, radius_zero]
  refine ⟨congrArg ENNReal.toReal (hr.match_len 0 h0).1,
    ENNReal.toReal_pos hr.finite.1.1.ne' hr.finite.1.2.1.ne, ?_, hr.finite.1.2.2⟩
  exact lt_of_le_of_lt (ha.1 ▸ le_self_add) ha.2

theorem cutWeight_eq (r : Rec deletedPlane) : P617.cutWeight r = q r.rim.core * q r.core := rfl

theorem cutWeight_meas : Measurable P617.cutWeight :=
  (q_meas.comp A_meas).mul (q_meas.comp B_meas)

theorem mix_integral (J : Measure (Rec deletedPlane)) {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ l, φ l ∂P617.perimeterMix J = ∫⁻ r, q r.rim.core * (q r.core * φ (per r.core)) ∂J := by
  have hB : Measurable fun r : Rec deletedPlane => per r.core := per_meas.comp B_meas
  have h := lintegral_map (μ := J.withDensity P617.cutWeight) hφ hB
  refine h.trans ?_
  have e := lintegral_withDensity_eq_lintegral_mul J cutWeight_meas (hφ.comp hB)
  refine Eq.trans e ?_
  refine lintegral_congr fun r => ?_
  simp only [Pi.mul_apply, Function.comp_apply, cutWeight_eq, mul_assoc]

/-- One refresh of the inside. -/
theorem once {J : Measure (Rec deletedPlane)} (hG : ∀ᵐ r ∂J, Good r) (hF : InsideFree J)
    {f g : Core → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ r, f r.rim.core * g r.core ∂J = ∫⁻ r, f r.rim.core * (q r.core * K g (per r.core)) ∂J := by
  refine (hF (fun O => f O.core) g (hf.comp rim_meas) hg).trans (lintegral_congr_ae ?_)
  filter_upwards [hG] with r hr
  rw [refresh_eq g hr.2.1]

/-- **Rectangles.** -/
theorem rect (hI : S49.E3_inversion) {J : Measure (Rec deletedPlane)} (H : SphereCut J)
    (hG : ∀ᵐ r ∂J, Good r) (hF : InsideFree J)
    {f g : Core → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ r, f r.rim.core * g r.core ∂J = ∫⁻ l, K g l * K f l ∂P617.perimeterMix J := by
  let F : Core → ℝ≥0∞ := fun I => K g (per I) * f I
  have hFm : Measurable F := ((K_meas hg).comp per_meas).mul hf
  calc ∫⁻ r, f r.rim.core * g r.core ∂J
      = ∫⁻ r, f r.rim.core * (q r.core * K g (per r.core)) ∂J := once hG hF hf hg
    _ = ∫⁻ r, F r.rim.core * q r.core ∂J := by
        refine lintegral_congr_ae ?_
        filter_upwards [hG] with r hr
        simp only [F, hr.1]; ring
    _ = ∫⁻ r, F r.core * q r.rim.core ∂J :=
        hI J H (fun y => F y.1 * q y.2) ((hFm.comp measurable_fst).mul (q_meas.comp measurable_snd))
    _ = ∫⁻ r, q r.rim.core * F r.core ∂J := lintegral_congr fun r => mul_comm _ _
    _ = ∫⁻ r, q r.rim.core * (q r.core * K F (per r.core)) ∂J := once hG hF q_meas hFm
    _ = ∫⁻ l, K F l ∂P617.perimeterMix J := (mix_integral J (K_meas hFm)).symm
    _ = _ := lintegral_congr fun l => K_mul (K g) hf l

theorem mix_sigmaFinite {κ : Measure ℝ} (h : P617.PositiveLocallyFinite κ) : SigmaFinite κ := by
  refine ⟨⟨⟨fun n : ℕ => Iic 0 ∪ Icc (1 / ((n : ℝ) + 1)) (n + 1), fun _ => trivial, fun n => ?_, ?_⟩⟩⟩
  · refine (measure_union_le _ _).trans_lt ?_
    rw [h.2.1, zero_add]
    exact h.2.2 _ _ (by positivity)
  · refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
    rcases le_or_gt x 0 with hx | hx
    · exact ⟨0, Or.inl hx⟩
    · obtain ⟨n, hn⟩ := exists_nat_gt (max x (1 / x))
      have h1 : x < n := (le_max_left _ _).trans_lt hn
      have h2 : 1 / x < n := (le_max_right _ _).trans_lt hn
      refine ⟨n, Or.inr ⟨?_, by linarith⟩⟩
      rw [div_le_iff₀ (by positivity)]
      rw [div_lt_iff₀ hx] at h2
      nlinarith

end CriticalFK.P794
