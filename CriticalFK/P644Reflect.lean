import CriticalFK.P212Reflect
import CriticalFK.P201Core

/-! P644: reflection of two-valued sets with unequal offsets, `h ↦ 2c - h`: the offsets are exchanged. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint LQGMetric
open scoped ENNReal
namespace CriticalFK.P644
open S10 P212

variable {W : Window}

theorem lawC_flip' {m a b : ℝ} {A : Layer} (hv : ValidLayer W A) (h0 : volume (A.trace ∩ points W) = 0)
    (hl : ∀ n, CellIndex W A n → A.label n = m - a ∨ A.label n = m + b) (φ : Test W) :
    lawC W φ (flipL m A) = cis (2 * m * mass φ) * lawC W (-φ) A := by
  have hg : greenCov (points W \ A.trace) (-φ : Test W) (-φ : Test W) =
      greenCov (points W \ A.trace) φ φ := P201.gv_neg _ φ
  have hi : Integrable fun z => layerMean W A z * φ z := by
    refine (P201.mul_int (m := layerMean W A) (B := |m| + |a| + |b|) (P202.measurable_layerMean_z W A)
      (P202.abs_layerMean_le hl) φ)
  have hz : ∀ z ∉ points W, φ z = 0 := fun z hz => by
    by_contra h
    exact hz (φ.tsupport_subset (subset_tsupport _ h))
  have hm : ∫ z, layerMean W (flipL m A) z * φ z =
      2 * m * mass φ + ∫ z, layerMean W A z * (-φ : Test W) z := by
    have e1 : ∫ z, layerMean W A z * (-φ : Test W) z = -∫ z, layerMean W A z * φ z := by
      rw [← integral_neg]
      exact integral_congr_ae (ae_of_all _ fun z => mul_neg _ _)
    have e2 : 2 * m * mass φ = ∫ z, 2 * m * φ z := (integral_const_mul _ _).symm
    rw [e1, e2, ← sub_eq_add_neg, ← integral_sub ((P201.test_int φ).const_mul _) hi]
    have hn : ∀ᵐ z ∂volume, z ∉ A.trace ∩ points W := measure_eq_zero_iff_ae_notMem.1 h0
    refine integral_congr_ae ?_
    filter_upwards [hn] with z hz1
    by_cases hw : z ∈ points W
    · rw [flipL_mean (hv.2.2.2.1 z ⟨hw, fun h => hz1 ⟨h, hw⟩⟩)]; ring
    · rw [hz z hw]; ring
  unfold lawC
  rw [hm, cis_mul_charG, hg]
  rfl

/-- The reflected map is a two-valued map, with the offsets exchanged. -/
theorem flip_map' (hW : ZBAdmissible W) {m a b : ℝ} {F : Fld W → Layer}
    (hF : TwoValuedMap W m a b F) :
    TwoValuedMap W m b a fun T => flipL m (F (flipF m T)) := by
  obtain ⟨ha, hc⟩ := map_spec hF
  have hG : Measurable fun T : Fld W => flipL m (F (flipF m T)) :=
    (measurable_flipL m).comp (hF.1.comp (measurable_flipF m))
  refine map_of hW hG ?_ fun B hB φ => ?_
  · filter_upwards [ae_flip hW ha] with T hT
    refine ⟨hT.1, hT.2.1, hT.2.2.1, fun n hn => ?_⟩
    show 2 * m - (F (flipF m T)).label n = _ ∨ 2 * m - (F (flipF m T)).label n = _
    rcases hT.2.2.2 n hn with h | h <;> rw [h]
    · right; ring
    · left; ring
  · have h := hc _ (measurable_flipL m hB) (-φ)
    have hflip : ∀ (f : Fld W → ℂ) (E : Set (Fld W)), MeasurableSet E →
        AEStronglyMeasurable f (gffLaw W fun _ => m) →
        ∫ T in E, f T ∂gffLaw W (fun _ => m) =
          ∫ T in flipF m ⁻¹' E, f (flipF m T) ∂gffLaw W (fun _ => m) := fun f E hE hf => by
      conv_lhs => rw [← gffLaw_flip hW m]
      exact setIntegral_map hE (by rwa [gffLaw_flip hW m]) (measurable_flipF m).aemeasurable
    have hpre : flipF m ⁻¹' ((fun T : Fld W => flipL m (F (flipF m T))) ⁻¹' B) =
        F ⁻¹' (flipL m ⁻¹' B) := by
      ext T
      show flipL m (F (flipF m (flipF m T))) ∈ B ↔ _
      rw [flipF_flipF]; rfl
    rw [hflip _ _ (hG hB) (meas_char φ).aestronglyMeasurable,
      hflip (fun T => lawC W φ (flipL m (F (flipF m T)))) _
      (hG hB) ((aesm_lawC _ φ).comp_measurable hG), hpre]
    have e1 : ∀ T : Fld W, cis (flipF m T φ) = cis (2 * m * mass φ) * cis (T (-φ)) := fun T => by
      rw [← P201.cis_add, flipF_apply, map_neg]; congr 1
    simp_rw [e1, flipF_flipF]
    rw [integral_const_mul]
    have e2 : ∫ T in F ⁻¹' (flipL m ⁻¹' B), lawC W φ (flipL m (F T)) ∂gffLaw W (fun _ => m) =
        ∫ T in F ⁻¹' (flipL m ⁻¹' B), cis (2 * m * mass φ) * lawC W (-φ) (F T)
          ∂gffLaw W (fun _ => m) := by
      refine integral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [ha] with T hT using lawC_flip' hT.1 hT.2.1 hT.2.2.2 φ
    rw [e2, integral_const_mul]
    exact congrArg _ h

/-- **The reflection**: the trace is kept, the labels are exchanged. -/
theorem twoValued_flip (h1 : P201.TV) (hW : IsDirichletDomain W) (m : ℝ) {a b : ℝ} (h0 : 0 < a)
    (h2 : 0 < b) (h3 : 2 * heightGap ≤ a + b) :
    ∀ᵐ T ∂gffLaw W (fun _ => m),
      (twoValued W m a b (flipF m T)).trace = (twoValued W m b a T).trace ∧
      ∀ n, CellIndex W (twoValued W m b a T) n → (twoValued W m a b (flipF m T)).label n =
        2 * m - (twoValued W m b a T).label n := by
  obtain ⟨hF, -⟩ := h1.2 W hW m a b h0 h2 h3
  obtain ⟨-, hu⟩ := h1.2 W hW m b a h2 h0 (by linarith)
  have hG : Measurable fun T : Fld W => flipL m (twoValued W m a b (flipF m T)) :=
    (measurable_flipL _).comp (hF.1.comp (measurable_flipF _))
  have h := ae_of_ae_map (measurable_id.prodMk hG).aemeasurable
    (hu _ (flip_map' (P202.admissible_of_dirichlet hW) hF).2)
  filter_upwards [h] with T hT
  have ht : (twoValued W m a b (flipF m T)).trace = (twoValued W m b a T).trace := hT.1
  refine ⟨ht, fun n hn => ?_⟩
  have hc : CellIndex W (twoValued W m a b (flipF m T)) n := by
    unfold CellIndex rawCell at hn ⊢
    rwa [ht]
  have := hT.2 n hc
  have e : 2 * m - (twoValued W m a b (flipF m T)).label n = (twoValued W m b a T).label n := this
  linarith

end CriticalFK.P644
