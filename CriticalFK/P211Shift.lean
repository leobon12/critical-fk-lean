import CriticalFK.P212Reflect
import IGBlueprint.Lib.N21_2AnchorRestrict

/-! P211: the two-valued sets do not see a shift of the field together with its mean. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint LQGMetric
open scoped ENNReal
namespace CriticalFK.P211
open S10 P212

variable {W : Window}

/-- The shifted labels. -/
def upL (s : ℝ) (A : Layer) : Layer := ⟨A.closed, fun n => A.label n + s⟩

theorem meas_shift (s : ℝ) : Measurable fun T : Fld W => shift T s :=
  measurable_distOn_iff.2 fun φ => by
    simp only [Lib.N25_2Pin.shift_apply]
    exact (measurable_distOn_apply φ).add measurable_const

theorem shift_back (s : ℝ) (T : Fld W) : shift (shift T s) (-s) = T := by
  ext φ
  rw [Lib.N25_2Pin.shift_apply, Lib.N25_2Pin.shift_apply]; ring

theorem measurable_upL (s : ℝ) : Measurable (upL s) :=
  measurable_layer_of (fun _ hO => P202.measurable_layer_hit hO)
    fun n => (P202.measurable_label_apply n).add measurable_const

theorem gff_up (hW : ZBAdmissible W) (m s : ℝ) :
    (gffLaw W fun _ => m).map (fun T => shift T s) = gffLaw W fun _ => m + s := by
  have := P202.isProbability_gff hW m
  refine Lib.N27_1Fin.map_eq_gff hW (P202.locInt_const _ _)
    (Lib.N26_1Fin.gff_of_char hW (P202.locInt_const _ _) (meas_shift s) fun φ => ?_)
  have h := P202.gff_char_const hW m φ
  have e : ∀ T : Fld W, cis (shift T s φ) = cis (s * mass φ) * cis (T φ) := fun T => by
    rw [← P201.cis_add, Lib.N25_2Pin.shift_apply, add_comm]
  simp_rw [e]
  rw [integral_const_mul, h, cis_mul_charG, integral_const_mul]
  congr 1
  show s * mass φ + m * mass φ = (m + s) * mass φ
  ring

theorem lawC_up {m a : ℝ} (s : ℝ) {A : Layer} (hv : ValidLayer W A) (h0 : volume (A.trace ∩ points W) = 0)
    (hl : ∀ n, CellIndex W A n → A.label n = m - a ∨ A.label n = m + a) (φ : Test W) :
    lawC W φ (upL s A) = cis (s * mass φ) * lawC W φ A := by
  have hi : Integrable fun z => layerMean W A z * φ z := by
    refine (P201.mul_int (m := layerMean W A) (B := |m| + |a| + |a|) (P202.measurable_layerMean_z W A)
      (P202.abs_layerMean_le hl) φ)
  have hz : ∀ z ∉ points W, φ z = 0 := fun z hz => by
    by_contra h
    exact hz (φ.tsupport_subset (subset_tsupport _ h))
  have hm : ∫ z, layerMean W (upL s A) z * φ z = s * mass φ + ∫ z, layerMean W A z * φ z := by
    have e2 : s * mass φ = ∫ z, s * φ z := (integral_const_mul _ _).symm
    rw [e2, ← integral_add ((P201.test_int φ).const_mul _) hi]
    have hn : ∀ᵐ z ∂volume, z ∉ A.trace ∩ points W := measure_eq_zero_iff_ae_notMem.1 h0
    refine integral_congr_ae ?_
    filter_upwards [hn] with z hz1
    by_cases hw : z ∈ points W
    · obtain ⟨n, hn⟩ := hv.2.2.2.1 z ⟨hw, fun h => hz1 ⟨h, hw⟩⟩
      rw [P202.layerMean_of_mem (A := A) hn, P202.layerMean_of_mem (A := upL s A) (n := n) hn]
      show (A.label n + s) * φ z = _
      ring
    · rw [hz z hw]; ring
  unfold lawC
  rw [hm, cis_mul_charG]
  rfl

theorem up_map (hW : ZBAdmissible W) {m a : ℝ} (s : ℝ) {F : Fld W → Layer}
    (hF : TwoValuedMap W m a a F) :
    TwoValuedMap W (m + s) a a fun T => upL s (F (shift T (-s))) := by
  obtain ⟨ha, hc⟩ := map_spec hF
  have hG : Measurable fun T : Fld W => upL s (F (shift T (-s))) :=
    (measurable_upL s).comp (hF.1.comp (meas_shift (-s)))
  have hG2 : Measurable fun T : Fld W => upL s (F T) := (measurable_upL s).comp hF.1
  refine map_of hW hG ?_ fun B hB φ => ?_
  · have h2 : ∀ᵐ T ∂(gffLaw W fun _ => m + s).map (fun T => shift T (-s)), GoodL W m a a (F T) := by
      rw [gff_up hW (m + s) (-s), add_neg_cancel_right]; exact ha
    filter_upwards [ae_of_ae_map (meas_shift (-s)).aemeasurable h2] with T hT
    refine ⟨hT.1, hT.2.1, hT.2.2.1, fun n hn => ?_⟩
    show (F (shift T (-s))).label n + s = _ ∨ (F (shift T (-s))).label n + s = _
    rcases hT.2.2.2 n hn with h | h <;> rw [h]
    · left; ring
    · right; ring
  · have h := hc _ (measurable_upL s hB) φ
    have hmv : ∀ (f : Fld W → ℂ) (E : Set (Fld W)), MeasurableSet E →
        AEStronglyMeasurable f (gffLaw W fun _ => m + s) →
        ∫ T in E, f T ∂gffLaw W (fun _ => m + s) =
          ∫ T in (fun T => shift T s) ⁻¹' E, f (shift T s) ∂gffLaw W (fun _ => m) := fun f E hE hf => by
      conv_lhs => rw [← gff_up hW m s]
      exact setIntegral_map hE (by rwa [gff_up hW m s]) (meas_shift s).aemeasurable
    have hpre : (fun T : Fld W => shift T s) ⁻¹' ((fun T : Fld W => upL s (F (shift T (-s)))) ⁻¹' B) =
        F ⁻¹' (upL s ⁻¹' B) := by
      ext T
      show upL s (F (shift (shift T s) (-s))) ∈ B ↔ _
      rw [shift_back]; rfl
    rw [hmv _ _ (hG hB) (meas_char φ).aestronglyMeasurable,
      hmv (fun T => lawC W φ (upL s (F (shift T (-s))))) _
      (hG hB) ((aesm_lawC _ φ).comp_measurable hG), hpre]
    have e1 : ∀ T : Fld W, cis (shift T s φ) = cis (s * mass φ) * cis (T φ) := fun T => by
      rw [← P201.cis_add, Lib.N25_2Pin.shift_apply, add_comm]
    simp_rw [e1, shift_back]
    rw [integral_const_mul]
    have e2 : ∫ T in F ⁻¹' (upL s ⁻¹' B), lawC W φ (upL s (F T)) ∂gffLaw W (fun _ => m) =
        ∫ T in F ⁻¹' (upL s ⁻¹' B), cis (s * mass φ) * lawC W φ (F T) ∂gffLaw W (fun _ => m) := by
      refine integral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [ha] with T hT using lawC_up s hT.1 hT.2.1 hT.2.2.2 φ
    rw [e2, integral_const_mul]
    exact congrArg _ h

/-- **The full layer of the shifted field at the shifted mean is the same set.** -/
theorem fullLayer_shift (h1 : U6_1a) (hW : IsDirichletDomain W) (d s : ℝ) :
    ∀ᵐ T ∂gffLaw W (fun _ => d * heightGap),
      (fullLayer W (d + s) (shift T (s * heightGap))).trace = (fullLayer W d T).trace := by
  have h0 := P202.heightGap_pos'
  have ha := P202.admissible_of_dirichlet hW
  have hF := (h1.2.1 W hW (d * heightGap) (2 * heightGap) (2 * heightGap) (by linarith) (by linarith)
    (by linarith)).1
  have hu := (h1.2.1 W hW (d * heightGap + s * heightGap) (2 * heightGap) (2 * heightGap) (by linarith)
    (by linarith) (by linarith)).2 _ (up_map ha (s * heightGap) hF).2
  have hG : Measurable fun T : Fld W => upL (s * heightGap)
      (twoValued W (d * heightGap) (2 * heightGap) (2 * heightGap) (shift T (-(s * heightGap)))) :=
    (measurable_upL _).comp (hF.1.comp (meas_shift _))
  have h := ae_of_ae_map (measurable_id.prodMk hG).aemeasurable hu
  rw [← gff_up ha] at h
  filter_upwards [ae_of_ae_map (meas_shift _).aemeasurable h] with T hT
  have h3 := hT.1
  simp only [id, shift_back] at h3
  have e : d * heightGap + s * heightGap = (d + s) * heightGap := by ring
  rw [e] at h3
  exact h3.symm

end CriticalFK.P211
