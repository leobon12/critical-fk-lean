import CriticalFK.P202Layers
import CriticalFK.P201Moment
import CriticalFK.P201Limit
import CriticalFK.P211Fresh
import CriticalFK.P212Layer

/-! P212: the reflection of a free field at its constant mean. The two-valued set with symmetric
offsets keeps its trace and exchanges its two labels. Only uniqueness is used. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint LQGMetric
open scoped ENNReal
namespace CriticalFK.P212
open S10

variable {W : Window}

/-- The reflected field `2 m - T`. -/
def flipF (m : ℝ) (T : Fld W) : Fld W := shift (-T) (2 * m)

/-- The reflected labels. -/
def flipL (m : ℝ) (A : Layer) : Layer := ⟨A.closed, fun n => 2 * m - A.label n⟩

theorem flipF_apply (m : ℝ) (T : Fld W) (φ : Test W) : flipF m T φ = 2 * m * mass φ - T φ := by
  rw [flipF, Lib.N25_2Pin.shift_apply]
  show -(T φ) + _ = _
  ring

theorem flipF_flipF (m : ℝ) (T : Fld W) : flipF m (flipF m T) = T := by
  ext φ
  rw [flipF_apply, flipF_apply]; ring

theorem measurable_flipF (m : ℝ) : Measurable (flipF m : Fld W → Fld W) :=
  measurable_distOn_iff.2 fun φ => by
    simp only [flipF_apply]
    exact measurable_const.sub (measurable_distOn_apply φ)

theorem measurable_flipL (m : ℝ) : Measurable (flipL m) :=
  measurable_layer_of (fun _ hO => P202.measurable_layer_hit hO)
    fun n => measurable_const.sub (P202.measurable_label_apply n)

theorem flipL_mean {m : ℝ} {A : Layer} {z : ℂ} (h : ∃ n, z ∈ points (cell W A n)) :
    layerMean W (flipL m A) z = 2 * m - layerMean W A z := by
  obtain ⟨n, hn⟩ := h
  rw [P202.layerMean_of_mem (A := A) hn, P202.layerMean_of_mem (A := flipL m A) (n := n) hn]
  rfl

theorem cis_mul_charG (a b v : ℝ) : cis a * charGaussian b v = charGaussian (a + b) v := by
  unfold cis charGaussian
  rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem gffLaw_flip (hW : ZBAdmissible W) (m : ℝ) :
    (gffLaw W fun _ => m).map (flipF m) = gffLaw W fun _ => m := by
  have := P202.isProbability_gff hW m
  refine Lib.N27_1Fin.map_eq_gff hW (P202.locInt_const _ _)
    (Lib.N26_1Fin.gff_of_char hW (P202.locInt_const _ _) (measurable_flipF m) fun φ => ?_)
  have h := P202.gff_char_const hW m (-φ)
  have e : ∀ T : Fld W, cis (flipF m T φ) = cis (2 * m * mass φ) * cis (T (-φ)) := fun T => by
    rw [← P201.cis_add, flipF_apply, map_neg]; congr 1
  have hn : ∫ z, (-φ : Test W) z = -mass φ := integral_neg _
  simp_rw [e]
  rw [integral_const_mul, h, cis_mul_charG, hn, integral_const_mul]
  have hg : greenCov (points W) (-φ : Test W) (-φ : Test W) = greenCov (points W) φ φ :=
    P201.gv_neg _ φ
  rw [hg]
  congr 1
  show 2 * m * mass φ + _ = m * mass φ
  ring

/-- Almost every sample of the reflected field is an almost arbitrary sample. -/
theorem ae_flip (hW : ZBAdmissible W) {m : ℝ} {p : Fld W → Prop}
    (h : ∀ᵐ T ∂gffLaw W (fun _ => m), p T) : ∀ᵐ T ∂gffLaw W (fun _ => m), p (flipF m T) := by
  rw [← gffLaw_flip hW m] at h
  exact ae_of_ae_map (measurable_flipF m).aemeasurable h

/-- The conditional character of the field given the layer. -/
def lawC (W : Window) (φ : Test W) (A : Layer) : ℂ :=
  charGaussian (∫ z, layerMean W A z * φ z) (greenCov (points W \ A.trace) φ φ)

theorem aesm_lawC (ν : Measure Layer) (φ : Test W) : AEStronglyMeasurable (lawC W φ) ν := by
  have h1 := (P202.measurable_mean (U := W) φ).aemeasurable (μ := ν)
  have h2 := P202.aemeasurable_off (U := W) ν φ
  exact (P201.charG_cont.measurable.comp_aemeasurable (h1.prodMk h2)).aestronglyMeasurable

/-- The reflected layer has the reflected conditional character. -/
theorem lawC_flip {m a : ℝ} {A : Layer} (hv : ValidLayer W A) (h0 : volume (A.trace ∩ points W) = 0)
    (hl : ∀ n, CellIndex W A n → A.label n = m - a ∨ A.label n = m + a) (φ : Test W) :
    lawC W φ (flipL m A) = cis (2 * m * mass φ) * lawC W (-φ) A := by
  have hg : greenCov (points W \ A.trace) (-φ : Test W) (-φ : Test W) =
      greenCov (points W \ A.trace) φ φ := P201.gv_neg _ φ
  have hi : Integrable fun z => layerMean W A z * φ z := by
    refine (P201.mul_int (m := layerMean W A) (B := |m| + |a| + |a|) (P202.measurable_layerMean_z W A)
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

/-- The facts about almost every layer of a two-valued set. -/
def GoodL (W : Window) (m a b : ℝ) (A : Layer) : Prop :=
  ValidLayer W A ∧ volume (A.trace ∩ points W) = 0 ∧ IsConnected (A.trace ∪ (points W)ᶜ) ∧
    ∀ n, CellIndex W A n → A.label n = m - a ∨ A.label n = m + b

theorem meas_char (φ : Test W) : Measurable fun T : Fld W => cis (T φ) :=
  P211.meas_cis.comp (measurable_distOn_apply φ)

theorem read_field {μ : Measure (Fld W)} {G : Fld W → Layer} (hG : Measurable G) {B : Set Layer}
    (hB : MeasurableSet B) (φ : Test W) :
    ∫ x in Prod.snd ⁻¹' B, cis (x.1 φ) ∂μ.map (fun T => (T, G T)) = ∫ T in G ⁻¹' B, cis (T φ) ∂μ :=
  setIntegral_map (f := fun x : Fld W × Layer => cis (x.1 φ)) (measurable_snd hB)
    ((meas_char φ).comp measurable_fst).aestronglyMeasurable (measurable_id.prodMk hG).aemeasurable

theorem read_layer {μ : Measure (Fld W)} {G : Fld W → Layer} (hG : Measurable G) {B : Set Layer}
    (hB : MeasurableSet B) (φ : Test W) :
    ∫ x in Prod.snd ⁻¹' B, lawC W φ x.2 ∂μ.map (fun T => (T, G T)) =
      ∫ T in G ⁻¹' B, lawC W φ (G T) ∂μ :=
  setIntegral_map (f := fun x : Fld W × Layer => lawC W φ x.2) (measurable_snd hB)
    ((aesm_lawC _ φ).comp_measurable measurable_snd) (measurable_id.prodMk hG).aemeasurable

/-- The two clauses of a two-valued map, read on the field. -/
theorem map_spec {m a b : ℝ} {F : Fld W → Layer} (hF : TwoValuedMap W m a b F) :
    (∀ᵐ T ∂gffLaw W (fun _ => m), GoodL W m a b (F T)) ∧
    ∀ B, MeasurableSet B → ∀ φ : Test W, ∫ T in F ⁻¹' B, cis (T φ) ∂gffLaw W (fun _ => m) =
      ∫ T in F ⁻¹' B, lawC W φ (F T) ∂gffLaw W (fun _ => m) :=
  ⟨ae_of_ae_map (measurable_id.prodMk hF.1).aemeasurable hF.2.2.2.1, fun B hB φ =>
    (read_field hF.1 hB φ).symm.trans ((hF.2.2.2.2 B hB φ).trans (read_layer hF.1 hB φ))⟩

theorem map_of (hW : ZBAdmissible W) {m a b : ℝ} {G : Fld W → Layer} (hG : Measurable G)
    (h1 : ∀ᵐ T ∂gffLaw W (fun _ => m), GoodL W m a b (G T))
    (h2 : ∀ B, MeasurableSet B → ∀ φ : Test W, ∫ T in G ⁻¹' B, cis (T φ) ∂gffLaw W (fun _ => m) =
      ∫ T in G ⁻¹' B, lawC W φ (G T) ∂gffLaw W (fun _ => m)) : TwoValuedMap W m a b G := by
  have hp := P202.isProbability_gff hW m
  have hr : Measurable fun T : Fld W => (T, G T) := measurable_id.prodMk hG
  refine ⟨hG, (Measure.isProbabilityMeasure_map_iff hr.aemeasurable).2 inferInstance, ?_,
    ae_graph_of hG (p := fun _ A => GoodL W m a b A) h1, fun B hB φ =>
    (read_field hG hB φ).trans ((h2 B hB φ).trans (read_layer hG hB φ).symm)⟩
  rw [Measure.map_map measurable_fst hr]; exact Measure.map_id

/-- The reflected map is a two-valued map. -/
theorem flip_map (hW : ZBAdmissible W) {m a : ℝ} {F : Fld W → Layer}
    (hF : TwoValuedMap W m a a F) :
    TwoValuedMap W m a a fun T => flipL m (F (flipF m T)) := by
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
      filter_upwards [ha] with T hT using lawC_flip hT.1 hT.2.1 hT.2.2.2 φ
    rw [e2, integral_const_mul]
    exact congrArg _ h

/-- **The reflection**: the trace is kept, the labels are exchanged. -/
theorem halfLayer_flip (h1 : U6_1a) (hW : IsDirichletDomain W) (d : ℝ) :
    ∀ᵐ T ∂gffLaw W (fun _ => d * heightGap),
      (halfLayer W d (flipF (d * heightGap) T)).trace = (halfLayer W d T).trace ∧
      ∀ n, CellIndex W (halfLayer W d T) n → (halfLayer W d (flipF (d * heightGap) T)).label n =
        2 * (d * heightGap) - (halfLayer W d T).label n := by
  have h0 := P202.heightGap_pos'
  obtain ⟨hF, hu⟩ := h1.2.1 W hW (d * heightGap) heightGap heightGap h0 h0 (by linarith)
  have hG : Measurable fun T : Fld W => flipL (d * heightGap)
      (halfLayer W d (flipF (d * heightGap) T)) :=
    (measurable_flipL _).comp (hF.1.comp (measurable_flipF _))
  have h := ae_of_ae_map (measurable_id.prodMk hG).aemeasurable
    (hu _ (flip_map (P202.admissible_of_dirichlet hW) hF).2)
  filter_upwards [h] with T hT
  have ht : (halfLayer W d (flipF (d * heightGap) T)).trace = (halfLayer W d T).trace := hT.1
  refine ⟨ht, fun n hn => ?_⟩
  have hc : CellIndex W (halfLayer W d (flipF (d * heightGap) T)) n := by
    unfold CellIndex rawCell at hn ⊢
    rwa [ht]
  have := hT.2 n hc
  have e : 2 * (d * heightGap) - (halfLayer W d (flipF (d * heightGap) T)).label n =
      (halfLayer W d T).label n := this
  linarith

end CriticalFK.P212
