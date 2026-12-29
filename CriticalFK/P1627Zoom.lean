import CriticalFK.P1627Scale
import CriticalFK.P1433Swap
import CriticalFK.P1604Window
import CriticalFK.P548Transfer
import CriticalFK.P53ConformalClass
import CriticalFK.P468NodeFields

/-! P1627: `w ↦ z + a w` keeps null sets away from `0, 1` and their preimages. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1627
open ST2 MoT

/-- The statement kept by a map `T` of fields: null sets of the field on `Ω` stay null after `T`. -/
def Keeps (Ω : Window) (T : PlaneField → PlaneField) : Prop :=
  ∀ F : Set (Fld Ω), MeasurableSet F → (∀ᵐ w ∂stateLaw, restrictField Ω (fld w) ∉ F) → ∀ᵐ w ∂stateLaw, restrictField Ω (T (fld w)) ∉ F

/-- If `S` on `Ω` is read from the field on `Ω'`, and both maps keep null sets there, so does `S ∘ T`. -/
theorem Keeps.comp {Ω Ω' : Window} {S T : PlaneField → PlaneField} (hS : Keeps Ω S) (hT : Keeps Ω' T) (R : Fld Ω' → Fld Ω)
    (hR : Measurable R) (h : ∀ k, restrictField Ω (S k) = R (restrictField Ω' k)) : Keeps Ω (S ∘ T) := by
  intro F hF h0
  have h1 := hS F hF h0
  simp only [h] at h1
  have h2 := hT (R ⁻¹' F) (hR hF) h1
  simp only [Function.comp_apply, h]
  exact h2

theorem fld_ae {p : PlaneField → Prop} (hp : MeasurableSet {k | p k}) :
    (∀ᵐ k ∂P701.freeRealLaw, p k) ↔ ∀ᵐ w ∂stateLaw, p (fld w) := by
  rw [P1604.real_eq, P1604.real]
  exact ae_map_iff P1604.measurable_realMap.aemeasurable hp

theorem keeps_shift (Ω : Window) (c : ℝ) : Keeps Ω fun k => shift k c := by
  intro F hF h
  have mR : Measurable (restrictField (U := ⊤) Ω) := Lib.N2_3R.measurable_restrictField le_top
  have mS : Measurable fun k : PlaneField => shift k c := Lib.N25_2.measurable_add_fld _
  have h1 := (fld_ae (p := fun k => restrictField Ω k ∉ F) (mR hF.compl)).2 h
  exact (fld_ae (p := fun k => restrictField Ω (shift k c) ∉ F) (mS (mR hF.compl))).1
    (ae_of_ae_map mS.aemeasurable ((P548.freeRealLaw_shift c).1.ae_le h1))

theorem keeps_swap (Ω : Window) : Keeps Ω P1433.swapField := by
  intro F hF h
  have m1 : Measurable fun s : State => resampledState s P1433.swapMarks := P46.measurable_resampledState.comp (measurable_id.prodMk measurable_const)
  have e : stateLaw.map (Prod.map (fun s : State => resampledState s P1433.swapMarks) id) = stateLaw := by
    rw [← Measure.map_prod_map _ _ m1 measurable_id, Measure.map_id, P1433.pcrit_swap]
  rw [← e] at h
  filter_upwards [ae_of_ae_map (m1.prodMap measurable_id).aemeasurable h] with w hw
  have : fld (Prod.map (fun s : State => resampledState s P1433.swapMarks) id w) = P1433.swapField (fld w) := by
    change shift (localField 2 (recoordinate 2 w.1.1 (normalizingMap P1433.swapMarks))) w.2 = P1433.swapField (shift (localField 2 w.1.1) w.2)
    rw [P1433.swap_localField, P1433.swapField, P1433.swapField, P53.comp_shift P1433.swap_conf]
  rwa [this] at hw

/-- The window of the points `z + b w`, `w ∈ Ω`. -/
def im (z b : ℂ) (Ω : Window) : Window := ⟨{v | b⁻¹ * (v - z) ∈ points Ω}, Ω.isOpen.preimage (by fun_prop)⟩

theorem im_conf (z : ℂ) {b : ℂ} (hb : b ≠ 0) (Ω : Window) : Conf (fun w => z + b * w) Ω (im z b Ω) := by
  refine ⟨by fun_prop, fun _ _ _ _ h => mul_left_cancel₀ hb (add_left_cancel h), fun w hw => ?_⟩
  change b⁻¹ * (z + b * w - z) ∈ points Ω
  rw [add_sub_cancel_left, inv_mul_cancel_left₀ hb]; exact hw

theorem rest_affine (z : ℂ) {b : ℂ} (hb : b ≠ 0) (Ω : Window) (k : PlaneField) :
    restrictField Ω (S03F1.comp ⊤ (fun w => z + b * w) k) = S03F1.comp Ω (fun w => z + b * w) (restrictField (im z b Ω) k) := by
  have h : Conf (fun w : ℂ => z + b * w) ⊤ ⊤ :=
    ⟨by fun_prop, fun _ _ _ _ h => mul_left_cancel₀ hb (add_left_cancel h), fun _ _ => trivial⟩
  rw [P53.rest_comp h le_top, S03S2.comp_rest (im_conf z hb Ω) le_top]

theorem sc_rest {b : ℂ} (hb : b ≠ 0) (Ω : Window) (k : PlaneField) :
    restrictField Ω (sc b k) = shift (S03F1.comp Ω (fun w => 0 + b * w) (restrictField (im 0 b Ω) k)) (2 * Real.log ‖b‖) := by
  rw [sc_eq hb, P02.restrictField_shift_general le_top, ← rest_affine 0 hb]
  simp only [zero_add]

/-- Marks and their preimages. -/
def pts (z a : ℂ) : Finset ℂ := {0, 1, -z / a, (1 - z) / a}

/-- **The null-set statement for the zoom.** -/
theorem keeps_zoom (z : ℂ) {a : ℂ} (ha : a ≠ 0) (c : ℝ) {ρ : ℝ} (hρ : 0 < ρ) {Ω : Window}
    (hΩ : ∀ w ∈ points Ω, ∀ s ∈ pts z a, ρ ≤ dist w s) : Keeps Ω fun k => shift (S03F1.comp ⊤ (fun w => z + a * w) k) c := by
  have mR : ∀ (b z : ℂ) (hb : b ≠ 0) (c : ℝ) (Ω : Window), Measurable fun k : Fld (im z b Ω) => shift (S03F1.comp Ω (fun w => z + b * w) k) c :=
    fun b z hb c Ω => Lib.N25_2.measurable_shiftMap.comp ((S03F1.measurable_comp (im_conf z hb Ω)).prodMk measurable_const)
  have hΩ' : ∀ w ∈ points Ω, ρ ≤ dist w 0 ∧ ρ ≤ dist w 1 := fun w hw => ⟨hΩ w hw _ (by simp [pts]), hΩ w hw _ (by simp [pts])⟩
  by_cases hz : z = 0
  · subst hz
    have h1 : Keeps Ω (sc a) := fun F hF h => scale_null ha hρ (fun w hw => ⟨(hΩ' w hw).1, (hΩ' w hw).2,
      hΩ w hw _ (by simp [pts])⟩) hF h
    have h2 := (keeps_shift Ω (c - 2 * Real.log ‖a‖)).comp h1 (fun k => shift k (c - 2 * Real.log ‖a‖))
      (Lib.N25_2.measurable_add_fld _) (fun k => P02.restrictField_shift_general le_top _ _)
    convert h2 using 1
    funext k
    change _ = shift (sc a k) _
    rw [sc_eq ha, P548.shift_shift']
    simp only [zero_add]
    congr 1; ring
  · set b : ℂ := -(a / z) with hb'
    have hb : b ≠ 0 := neg_ne_zero.2 (div_ne_zero ha hz)
    have hbn : 0 < ‖b‖ := norm_pos_iff.2 hb
    have e1 : b⁻¹ = -z / a := by rw [hb', inv_neg, inv_div, neg_div]
    have k1 : Keeps Ω (sc b) := fun F hF h => scale_null hb hρ (fun w hw => ⟨(hΩ' w hw).1, (hΩ' w hw).2, by
      rw [e1]; exact hΩ w hw _ (by simp [pts])⟩) hF h
    have hm1 : (-1 : ℂ) ≠ 0 := by norm_num
    let Ω₁ := im 0 b Ω
    let Ω₂ := im 1 (-1) Ω₁
    have k2 : Keeps Ω₁ P1433.swapField := keeps_swap Ω₁
    have k3 : Keeps Ω₂ (sc z) := by
      refine fun F hF h => scale_null hz (mul_pos hbn hρ) (fun v hv => ?_) hF h
      have hv : b⁻¹ * ((-1 : ℂ)⁻¹ * (v - 1) - 0) ∈ points Ω := hv
      have key : ∀ v₀ : ℂ, b⁻¹ * (1 - v₀) ∈ pts z a → ‖b‖ * ρ ≤ dist v v₀ := fun v₀ h₀ => by
        have h2 := hΩ _ hv _ h₀
        have e3 : b⁻¹ * ((-1 : ℂ)⁻¹ * (v - 1) - 0) - b⁻¹ * (1 - v₀) = b⁻¹ * (v₀ - v) := by
          rw [show (-1 : ℂ)⁻¹ = -1 by norm_num]; ring
        rw [dist_eq_norm, e3, norm_mul, norm_inv, inv_mul_eq_div, le_div_iff₀ hbn] at h2
        rw [dist_comm, dist_eq_norm, mul_comm]; exact h2
      refine ⟨key 0 ?_, key 1 ?_, key z⁻¹ ?_⟩
      · rw [sub_zero, mul_one, e1]; simp [pts]
      · simp [pts]
      · have : b⁻¹ * (1 - z⁻¹) = (1 - z) / a := by rw [e1]; field_simp; ring
        rw [this]; simp [pts]
    have sw : ∀ k, P1433.swapField k = S03F1.comp ⊤ (fun w => 1 + (-1) * w) k := fun k => by
      rw [P1433.swapField]; congr 1; funext w; ring
    have k4 : Keeps Ω₁ (P1433.swapField ∘ sc z) := k2.comp k3 (S03F1.comp Ω₁ fun w => 1 + (-1) * w)
      (S03F1.measurable_comp (im_conf 1 hm1 Ω₁)) (fun k => by rw [sw]; exact rest_affine 1 hm1 Ω₁ k)
    have k5 : Keeps Ω (sc b ∘ (P1433.swapField ∘ sc z)) := k1.comp k4 _ (mR b 0 hb _ Ω) (sc_rest hb Ω)
    have h2 := (keeps_shift Ω (c - 2 * Real.log ‖a‖)).comp k5 (fun k => shift k (c - 2 * Real.log ‖a‖))
      (Lib.N25_2.measurable_add_fld _) (fun k => P02.restrictField_shift_general le_top _ _)
    convert h2 using 1
    funext k
    change _ = shift (sc b (P1433.swapField (sc z k))) _
    rw [sc_eq hb, sc_eq hz, P1433.swapField, P53.comp_shift P1433.swap_conf, P53.comp_shift (conf_sc hb), P548.shift_shift', P548.shift_shift']
    have e4 : S03F1.comp ⊤ (fun w => b * w) (S03F1.comp ⊤ (fun w => 1 - w) (S03F1.comp ⊤ (fun w => z * w) k)) =
        S03F1.comp ⊤ (fun w => z + a * w) k := by
      have c1 : Conf ((fun w : ℂ => z * w) ∘ fun w => 1 - w) ⊤ ⊤ :=
        ⟨by fun_prop, ((mul_right_injective₀ hz).comp (sub_right_injective)).injOn, fun _ _ => trivial⟩
      have h1 := P468.pullAdd_comp_zero (conf_sc hz) P1433.swap_conf k
      have h2 := P468.pullAdd_comp_zero c1 (conf_sc hb) k
      unfold S03F1.comp
      rw [h1, h2]
      congr 1
      funext w
      change z * (1 - b * w) = z + a * w
      rw [hb']; field_simp; ring
    rw [e4]
    congr 1
    have : ‖a‖ = ‖z‖ * ‖b‖ := by rw [hb', norm_neg, norm_div, mul_div_cancel₀ _ (norm_ne_zero_iff.2 hz)]
    rw [this, Real.log_mul (norm_ne_zero_iff.2 hz) hbn.ne']; ring

end CriticalFK.P1627
#print axioms CriticalFK.P1627.keeps_zoom
