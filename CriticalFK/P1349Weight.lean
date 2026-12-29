import CriticalFK.P1208Mul
import CriticalFK.P206PlaneProjection
import CriticalFK.P801Stable
import IGBlueprint.Lib.N22_1FinCore

/-! P1349: weights read from the field off the closure of `D` do not see directions in `D`; the
part of a weight which is not read there still does not see them. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open IGBlueprint LQGMetric LQGMetric.MarkovZB IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin
open scoped Real ENNReal
namespace CriticalFK.P1349
open S10 P1208

/-- The window outside the closure of `D`. -/
def ext (D : Window) : Window := ⟨(closure (points D))ᶜ, isClosed_closure.isOpen_compl⟩

theorem mem_ext {D : Window} {z : ℂ} : z ∈ points (ext D) ↔ z ∉ closure (points D) := Iff.rfl

instance : IsProbabilityMeasure auxiliaryLaw := auxiliaryLaw_spec.1

/-- A direction in `D` is not seen off the closure of `D`. -/
theorem part_slide {D : Window} {θ : Dir} (hθ : tsupport θ.1 ⊆ points D) (s : ℝ)
    (J : AuxiliaryField) :
    (slide (dirFld ⊤ θ s) J : AuxiliaryField).part (ext D) = J.part (ext D) := by
  have h := P206.localField_remove_zero (ext D) J (-(dirFld ⊤ θ s)) (by
    refine N25_2Pin.fld_ext fun φ => ?_
    rw [N2_3R.restrictField_apply le_top]
    show -(dirFld ⊤ θ s (asTest ⊤ φ)) = 0
    rw [dirFld_apply, neg_eq_zero]
    refine mul_eq_zero_of_right _ (integral_eq_zero_of_ae (ae_of_all _ fun z => ?_))
    have e : asTest (⊤ : Window) φ z = φ z := by
      rw [N22_1Fin.asTest_top]
      simp [N2_3R.incl, TestFunction.monoCLM_apply]
    show asTest (⊤ : Window) φ z * θ.1 z = 0
    rw [e]
    by_cases hz : z ∈ tsupport φ
    · have h1 : z ∉ closure (points D) := φ.tsupport_subset hz
      rw [image_eq_zero_of_notMem_tsupport fun h2 => h1 (subset_closure (hθ h2)), mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport hz, zero_mul])
  rw [sub_neg_eq_add] at h
  exact h

theorem measurable_partExt (D : Window) : Measurable fun J : AuxiliaryField => J.part (ext D) :=
  measurable_part commonPeriod_pos _

theorem dirInv_part {D : Window} {θ : Dir} (hθ : tsupport θ.1 ⊆ points D)
    {β : ModField (ext D) commonPeriod → ℂ} (hβ : Measurable β) {C : ℝ} (hC : ∀ x, ‖β x‖ ≤ C) :
    DirInv (wpField commonPeriod) (fun J => β (J.part (ext D))) (U := ⊤) θ :=
  dirInv_of_shift commonPeriod_pos θ (hβ.comp (measurable_partExt D)) (fun x => hC _) fun s =>
    ae_of_all _ fun x => by rw [part_slide hθ]

theorem dirInv_sub {θ : Dir} {b c : AuxiliaryField → ℂ} (hb : Measurable b) (hc : Measurable c)
    {B C : ℝ} (hB : ∀ x, ‖b x‖ ≤ B) (hC : ∀ x, ‖c x‖ ≤ C)
    (h1 : DirInv (wpField commonPeriod) b (U := ⊤) θ)
    (h2 : DirInv (wpField commonPeriod) c (U := ⊤) θ) :
    DirInv (wpField commonPeriod) (fun x => b x - c x) (U := ⊤) θ := by
  have hp : IsProbabilityMeasure (wpField commonPeriod) := auxiliaryLaw_spec.1
  have key : ∀ φ : PlaneTest, resonant commonPeriod φ →
      ∫ x : AuxiliaryField, x.character φ * (b x - c x) ∂wpField commonPeriod =
        ∫ x : AuxiliaryField, x.character φ * b x ∂wpField commonPeriod -
          ∫ x : AuxiliaryField, x.character φ * c x ∂wpField commonPeriod := fun φ hφ => by
    have hm := N21_2Fin.measurable_character (V := ⊤) commonPeriod_pos hφ
    rw [← integral_sub]
    · exact integral_congr_ae (ae_of_all _ fun x => mul_sub _ _ _)
    · exact Integrable.of_bound (hm.mul hb).aestronglyMeasurable B (ae_of_all _ fun x => by
        rw [norm_mul, norm_character, one_mul]; exact hB x)
    · exact Integrable.of_bound (hm.mul hc).aestronglyMeasurable C (ae_of_all _ fun x => by
        rw [norm_mul, norm_character, one_mul]; exact hC x)
  intro t χ hχ
  refine (key _ (resonant_dir hχ t θ)).trans ?_
  refine (congrArg₂ (· - ·) (h1 t χ hχ) (h2 t χ hχ)).trans ?_
  show _ * _ - _ * _ = _
  rw [← mul_sub]
  exact congrArg _ (key _ hχ).symm

/-- The part of a weight which is not read off the closure of `D`. -/
theorem exists_rest {D : Window} {b : AuxiliaryField → ℂ} (hb : Measurable b)
    (hB : ∀ x, ‖b x‖ ≤ 1)
    (hdir : ∀ θ : Dir, tsupport θ.1 ⊆ points D → DirInv (wpField commonPeriod) b (U := ⊤) θ) :
    ∃ β : ModField (ext D) commonPeriod → ℂ, Measurable β ∧ (∀ x, ‖β x‖ ≤ 1) ∧
      (∀ θ : Dir, tsupport θ.1 ⊆ points D →
        DirInv (wpField commonPeriod) (fun J => b J - β (J.part (ext D))) (U := ⊤) θ) ∧
      ∀ φ : PlaneTest, resonant commonPeriod φ → tsupport φ ⊆ points (ext D) →
        ∫ J : AuxiliaryField, J.character φ * (b J - β (J.part (ext D))) ∂auxiliaryLaw = 0 := by
  obtain ⟨β, h1, h2, h3⟩ := exists_bar (M := auxiliaryLaw) (measurable_partExt D) hB
  have hbi : Integrable b auxiliaryLaw :=
    Integrable.of_bound hb.aestronglyMeasurable 1 (ae_of_all _ hB)
  have hβm : Measurable fun J : AuxiliaryField => β (J.part (ext D)) := h1.comp (measurable_partExt D)
  have hβi : Integrable (fun J : AuxiliaryField => β (J.part (ext D))) auxiliaryLaw :=
    Integrable.of_bound hβm.aestronglyMeasurable 1 (ae_of_all _ fun x => h2 _)
  refine ⟨β, h1, h2, fun θ hθ => dirInv_sub hb hβm hB (fun x => h2 _) (hdir θ hθ)
    (dirInv_part hθ h1 h2), fun φ hφ hs => ?_⟩
  obtain ⟨φ', hφ', he⟩ := character_part commonPeriod_pos hφ hs
  have hF : Measurable[MeasurableSpace.comap (fun J : AuxiliaryField => J.part (ext D)) inferInstance]
      fun J : AuxiliaryField => J.character φ := by
    rcases (points (ext D)).eq_empty_or_nonempty with h0 | hne
    · have h4 : φ = 0 := by
        ext z
        exact image_eq_zero_of_notMem_tsupport fun h => by
          have := hs h
          rw [h0] at this; exact this
      have : (fun J : AuxiliaryField => J.character φ) = fun _ => 1 := by
        funext J
        rw [h4]
        unfold ModField.character cis
        rw [map_zero]; simp
      rw [this]
      exact measurable_const
    · have : Fact (points (ext D)).Nonempty := ⟨hne⟩
      have h5 : (fun J : AuxiliaryField => J.character φ) =
          (fun y : ModField (ext D) commonPeriod => y.character φ') ∘
            fun J : AuxiliaryField => J.part (ext D) := funext he
      rw [h5]
      exact (N21_2Fin.measurable_character commonPeriod_pos hφ').comp (comap_measurable _)
  have h6 := int_condExp (measurable_partExt D).comap_le hbi hF.stronglyMeasurable
    fun x => (norm_character _ _).le
  have hm := N21_2Fin.measurable_character (V := ⊤) commonPeriod_pos hφ
  have i1 : Integrable (fun J : AuxiliaryField => J.character φ * b J) auxiliaryLaw :=
    Integrable.of_bound (hm.mul hb).aestronglyMeasurable 1 (ae_of_all _ fun x => by
      rw [norm_mul, norm_character, one_mul]; exact hB x)
  have i2 : Integrable (fun J : AuxiliaryField => J.character φ * β (J.part (ext D))) auxiliaryLaw :=
    Integrable.of_bound (hm.mul hβm).aestronglyMeasurable 1 (ae_of_all _ fun x => by
      rw [norm_mul, norm_character, one_mul]; exact h2 _)
  simp only [mul_sub]
  rw [integral_sub i1 i2, h6, sub_eq_zero]
  refine integral_congr_ae ?_
  filter_upwards [h3] with J hJ
  rw [hJ]

end CriticalFK.P1349
