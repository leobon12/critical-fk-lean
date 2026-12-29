import CriticalFK.P64Turn

/-! The circle-pinned plane field, exponential tilt, and change to a smooth pin.
Adapted from `MoT.S24N9AB`, allowing locally integrable insertion means. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical
namespace CriticalFK.P64
open MoT MoT.Anc MoT.S03F1 MoT.S03A12 MoT.S03A5

abbrev kerS : ℂ → ℂ → ℝ := pinKer kerC circ

def plusS (z w : ℂ) : ℝ := Real.posLog ‖z‖ + Real.posLog ‖w‖

theorem kerS_eq (z w : ℂ) : kerS z w = kerC z w + plusS z w := circ_pin.2 z w

theorem cont_pos : Continuous fun z : ℂ => Real.posLog ‖z‖ :=
  Real.continuous_posLog.comp continuous_norm

theorem ker_kerS : Ker ⊤ fun z w => kerC z w + cutK ⊤ plusS z w :=
  ker_add (ker_kerC ⊤) (fun z _ w _ => by unfold plusS; ring)
    (by unfold Cont2 plusS; have := cont_pos; fun_prop)

theorem potS_eq {φ : Test (⊤ : Window)} (h1 : ∫ z, φ z = 1) (c : ℝ) (z : ℂ) :
    potL kerS (c • φ : Test (⊤ : Window)) z =
      c * (potL kerC φ z + Real.posLog ‖z‖) + c * (∫ w, Real.posLog ‖w‖ * φ w) := by
  have i1 := int_kerC φ z
  have i2 : Integrable fun w => Real.posLog ‖w‖ * φ w :=
    (integrable_mul_cont φ cont_pos).congr (ae_of_all _ fun w => mul_comm _ _)
  have i3 := integrable_test φ
  have e : ∀ w, kerS w z * (c • φ : Test (⊤ : Window)) w =
      c * (kerC w z * φ w + Real.posLog ‖w‖ * φ w + Real.posLog ‖z‖ * φ w) := fun w => by
    show kerS w z * (c * φ w) = _
    rw [kerS_eq]; unfold plusS; ring
  unfold potL
  simp only [e]
  rw [integral_const_mul,
    integral_add (f := fun w => kerC w z * φ w + Real.posLog ‖w‖ * φ w)
      (i1.add i2) (i3.const_mul _),
    integral_add i1 i2, integral_const_mul, h1]
  ring

instance : IsProbabilityMeasure S01.wholePlaneLaw := by
  unfold S01.wholePlaneLaw; infer_instance

theorem gauss_reference : IsGaussField ⊤ kerS S01.wholePlaneLaw :=
  isGaussField_pin .plane circ_pin.1

theorem gauss_pin {φ : Test (⊤ : Window)} (h1 : ∫ z, φ z = 1) :
    IsGauss ⊤ (pinT kerC φ) S01.wholePlaneLaw fun G => shift G (-(G φ)) :=
  free_pin_smooth .plane φ h1
    ((isGauss_id.2 gauss_reference).free (ker_kerC ⊤) (good_of_pin .plane circ_pin.1))

theorem meas_sh {S : Type} [MeasurableSpace S] {f : S → PlaneField} {t : S → ℝ} (hf : Measurable f) (ht : Measurable t) :
    Measurable fun s => shift (f s) (t s) := by
  refine Lib.N2_3R.measurable_fld_iff.2 fun φ => ?_
  simp only [shift_eval]
  exact ((measurable_eval φ).comp hf).add (ht.mul_const _)

theorem meas_add_reg {S : Type} [MeasurableSpace S] {f : S → PlaneField} (hf : Measurable f) (k : PlaneField) : Measurable fun s => f s + k := by
  refine Lib.N2_3R.measurable_fld_iff.2 fun φ => ?_
  exact ((measurable_eval φ).comp hf).add measurable_const

/-- The constant is moved to the pairing with `φ`. -/
theorem repin_left (s : ℝ) (r : PlaneField) (φ : Test (⊤ : Window)) {F : PlaneField → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ u : ℝ, ex (s * u) * ∫⁻ G, F (shift (G + r) u) ∂S01.wholePlaneLaw =
      ∫⁻ v : ℝ, ex (s * v) * ∫⁻ G, ex (G ((-s) • φ : Test (⊤ : Window))) * F (shift (shift G (-(G φ)) + r) v) ∂S01.wholePlaneLaw := by
  have hms' : Measurable fun u : ℝ => ex (s * u) := measurable_ex.comp (measurable_const_mul s)
  have hφ := measurable_eval φ
  have mA : Measurable fun q : ℝ × PlaneField => ex (s * q.1) * F (shift (q.2 + r) q.1) :=
    (hms'.comp measurable_fst).mul (hF.comp (meas_sh (meas_add_reg measurable_snd _) measurable_fst))
  have mB : Measurable fun q : PlaneField × ℝ => ex (s * q.2) * (ex (q.1 ((-s) • φ : Test (⊤ : Window))) * F (shift (shift q.1 (-(q.1 φ)) + r) q.2)) :=
    (hms'.comp measurable_snd).mul ((measurable_ex.comp ((measurable_eval _).comp measurable_fst)).mul
      (hF.comp (meas_sh (meas_add_reg (meas_sh measurable_fst (hφ.comp measurable_fst).neg) _) measurable_snd)))
  have e1 : ∀ G : PlaneField, ∫⁻ u : ℝ, ex (s * u) * F (shift (G + r) u) =
      ∫⁻ v : ℝ, ex (s * v) * (ex (G ((-s) • φ : Test (⊤ : Window))) * F (shift (shift G (-(G φ)) + r) v)) := fun G => by
    rw [← lintegral_sub_right_eq_self (fun u : ℝ => ex (s * u) * F (shift (G + r) u)) (G φ)]
    refine lintegral_congr fun v => ?_
    have a1 : ex (s * (v - G φ)) = ex (s * v) * ex (G ((-s) • φ : Test (⊤ : Window))) := by
      rw [← ex_add, map_smul, smul_eq_mul]; congr 1; ring
    have a2 : shift (G + r) (v - G φ) = shift (shift G (-(G φ)) + r) v := by
      refine S03S2.fext fun ψ => ?_
      simp only [shift_eval, S03S2.add_app]; ring
    rw [a1, a2, mul_assoc]
  have p1 : ∀ u : ℝ, ex (s * u) * ∫⁻ G, F (shift (G + r) u) ∂S01.wholePlaneLaw = ∫⁻ G, ex (s * u) * F (shift (G + r) u) ∂S01.wholePlaneLaw :=
    fun u => (lintegral_const_mul' _ _ (ex_ne_top _)).symm
  have p2 : ∀ v : ℝ, ex (s * v) * ∫⁻ G, ex (G ((-s) • φ : Test (⊤ : Window))) * F (shift (shift G (-(G φ)) + r) v) ∂S01.wholePlaneLaw =
      ∫⁻ G, ex (s * v) * (ex (G ((-s) • φ : Test (⊤ : Window))) * F (shift (shift G (-(G φ)) + r) v)) ∂S01.wholePlaneLaw :=
    fun u => (lintegral_const_mul' _ _ (ex_ne_top _)).symm
  simp only [p1, p2]
  rw [lintegral_lintegral_swap mA.aemeasurable, lintegral_congr e1]
  exact lintegral_lintegral_swap mB.aemeasurable

/-- The shift by the potential, inside the pinned field. -/
theorem repin_point {k m : ℂ → ℝ} (hk : LocallyIntegrableOn k (points (⊤ : Window))) (hm : LocallyIntegrableOn m (points (⊤ : Window))) (φ : Test (⊤ : Window)) (G : PlaneField) (v : ℝ) :
    shift (shift (G + regular (⊤ : Window) k) (-((G + regular (⊤ : Window) k) φ)) + regular (⊤ : Window) m) v =
      shift (shift G (-(G φ)) + regular (⊤ : Window) fun z => k z + m z) (v - ∫ z, k z * φ z) := by
  have lk := hk
  have lm := hm
  have lkm := hk.add hm
  refine S03S2.fext fun ψ => ?_
  have a1 : regular (⊤ : Window) (fun z => k z + m z) ψ = regular (⊤ : Window) k ψ + regular (⊤ : Window) m ψ := by
    rw [S03F4.regular_eval lk, S03F4.regular_eval lm, ← integral_add (S03F4.integrable_mul_test lk ψ) (S03F4.integrable_mul_test lm ψ)]
    refine (S03F4.regular_eval lkm ψ).trans (integral_congr_ae (ae_of_all _ fun z => ?_))
    exact add_mul _ _ _
  have a2 : regular (⊤ : Window) k φ = ∫ z, k z * φ z := S03F4.regular_eval lk φ
  simp only [shift_eval, S03S2.add_app, a1, a2]; ring

theorem cont_potS {φ : Test (⊤ : Window)} (h1 : ∫ z, φ z = 1) (c : ℝ) : ContinuousOn (potL kerS (c • φ : Test (⊤ : Window))) (points (⊤ : Window)) := by
  have e : potL kerS (c • φ : Test (⊤ : Window)) = _ := funext fun z => potS_eq h1 c z
  rw [e]
  have := continuous_potC φ
  have := cont_pos
  fun_prop

/-- **Change of the pin.** -/
theorem repin (s : ℝ) {m : ℂ → ℝ} (hm : LocallyIntegrableOn m (points (⊤ : Window))) {φ : Test (⊤ : Window)} (h1 : ∫ z, φ z = 1) :
    ∃ C : ℝ≥0∞, ∀ F : PlaneField → ℝ≥0∞, Measurable F →
      ∫⁻ u : ℝ, ex (s * u) * ∫⁻ G, F (shift (G + regular (⊤ : Window) m) u) ∂S01.wholePlaneLaw =
        C * ∫⁻ v : ℝ, ex (s * v) * ∫⁻ g, F (shift (g + regular (⊤ : Window) fun z => potL kerS ((-s) • φ : Test (⊤ : Window)) z + m z) v)
          ∂gaussField (⊤ : Window) (pinT kerC φ) := by
  have hk := cont_potS h1 (-s)
  obtain ⟨c, hc⟩ := tilt_shift ker_kerS (fun z hz w hw => by rw [kerS_eq, cutK, ite_eq_left ⟨hz, hw⟩]) gauss_reference ((-s) • φ)
    (hk.locallyIntegrableOn (⊤ : Window).isOpen.measurableSet)
  generalize potL kerS ((-s) • φ : Test (⊤ : Window)) = k at hk hc ⊢
  set κ : ℝ := ∫ z, k z * φ z with hκ
  have hφ := measurable_eval φ
  have hl := (gauss_pin h1).map_eq
  refine ⟨ex c * ex (s * κ), fun F hF => ?_⟩
  have step : ∀ v : ℝ, ∫⁻ G, ex (G ((-s) • φ : Test (⊤ : Window))) * F (shift (shift G (-(G φ)) + regular (⊤ : Window) m) v) ∂S01.wholePlaneLaw =
      ex c * ∫⁻ g, F (shift (g + regular (⊤ : Window) fun z => k z + m z) (v - κ)) ∂gaussField (⊤ : Window) (pinT kerC φ) := fun v => by
    have mH : Measurable fun G : PlaneField => F (shift (shift G (-(G φ)) + regular (⊤ : Window) m) v) :=
      hF.comp (meas_sh (meas_add_reg (meas_sh measurable_id hφ.neg) _) measurable_const)
    have mν : Measurable fun g : PlaneField => F (shift (g + regular (⊤ : Window) fun z => k z + m z) (v - κ)) :=
      hF.comp (meas_sh (meas_add_reg measurable_id _) measurable_const)
    have mT : Measurable fun G : PlaneField => shift G (-(G φ)) := meas_sh measurable_id hφ.neg
    rw [hc _ mH, ← hl, lintegral_map mν mT]
    congr 1
    exact lintegral_congr fun G => congrArg F (repin_point (hk.locallyIntegrableOn (⊤ : Window).isOpen.measurableSet) hm φ G v)
  rw [repin_left s _ φ hF, ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top (ex_ne_top _) (ex_ne_top _)), ← lintegral_add_right_eq_self _ κ]
  refine lintegral_congr fun v => ?_
  rw [step, add_sub_cancel_right, mul_add, ex_add]
  ring

end CriticalFK.P64
