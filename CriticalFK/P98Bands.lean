import CriticalFK.S01DefsLocal
import CriticalFK.P98Lateral
import CriticalFK.P98Compare
import MoT.S04C3D
import MoT.S13R1A

/-! P98: every band of the lateral field against one band of the free field (moments of the normalized masses). -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.Sk03
open scoped ENNReal NNReal
set_option autoImplicit false
namespace CriticalFK.P98

theorem lat_good {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) {Y : HField} (H : AreaGood γ Y) : AreaGood γ (latField γ Y) := by
  have hG := (S03A2M.area_add hγ H (S03A6B.lg_cont (γ := γ) S03A6B.half_ne0')).1
  rwa [← S03A6B.latField_eq] at hG

theorem lat_edge_good {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) {Y : HField} (H : EdgeGood γ {0}ᶜ Y) :
    EdgeGood γ {0}ᶜ (latField γ Y) := by
  have hG := (A2d_of hγ S03A6B.flat0 H (S03A6B.lg_cont (γ := γ) S03A6B.half_ne0)).1
  rwa [← S03A6B.latField_eq] at hG

theorem area_points {U : Window} (γ : ℝ) (h : Fld U) (B : Set ℂ) : qArea γ h B = qArea γ h (B ∩ points U) := by
  refine le_antisymm ?_ (measure_mono inter_subset_left)
  calc qArea γ h B ≤ qArea γ h ((B ∩ points U) ∪ (points U)ᶜ) :=
        measure_mono fun z hz => (em (z ∈ points U)).elim (fun h => Or.inl ⟨hz, h⟩) Or.inr
    _ ≤ _ := (measure_union_le _ _).trans (by rw [S13R1.qArea_compl, add_zero])

theorem lat_area_le {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) {a : ℝ} (ha : 0 < a) {Y : HField} (H : AreaGood γ Y)
    {A B : Set ℂ} (hB : MeasurableSet B) (h : ∀ z ∈ B, S03A6B.dil a z ∈ A) :
    qArea γ (latField γ (S03F1.comp hWin (S03A6B.dil a) Y)) B ≤ qArea γ (latField γ Y) A := by
  rw [S03A6B.lat_comp S03A6B.half_ne0' ha (S03A6B.conf_half ha), area_points,
    (S03A4.area_chart hγ (lat_good hγ H) (S03A6B.conf_half ha)).2 _ inter_subset_right
      (hB.inter hWin.isOpen.measurableSet)]
  apply measure_mono
  rintro _ ⟨z, hz, rfl⟩
  exact h z hz.1

theorem lat_edge_le {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) {a : ℝ} (ha : 0 < a) {Y : HField} (H : EdgeGood γ {0}ᶜ Y)
    {A B : Set ℝ} (hB : MeasurableSet B) (hB0 : B ⊆ {0}ᶜ) (h : ∀ t ∈ B, a * t ∈ A) :
    qLen γ (latField γ (S03F1.comp hWin (S03A6B.dil a) Y)) B ≤ qLen γ (latField γ Y) A := by
  rw [S04C1.qLen_eq, S04C1.qLen_eq, S03A6B.lat_comp S03A6B.half_ne0' ha (S03A6B.conf_half ha),
    (S03A4.edge_chart hγ S03A6B.flat0 (lat_edge_good hγ H) (S03A6B.chart_half ha)).2.2.2 B hB0 hB]
  apply measure_mono
  rintro _ ⟨z, hz, rfl⟩
  exact h z hz

theorem dil_band {E : Type} [Norm E] {x y : ℝ} {z w : E} (hz : z ∈ S04C1.bd E x) (h : ‖w‖ = Real.exp (y - x) * ‖z‖) :
    w ∈ S04C1.bd E y := by
  have he1 : Real.exp y = Real.exp (y - x) * Real.exp x := by rw [← Real.exp_add]; congr 1; ring
  have he2 : Real.exp (y + 1) = Real.exp (y - x) * Real.exp (x + 1) := by rw [← Real.exp_add]; congr 1; ring
  show ‖w‖ ∈ Icc (Real.exp y) (Real.exp (y + 1))
  rw [he1, he2, h]
  exact ⟨mul_le_mul_of_nonneg_left hz.1 (Real.exp_pos _).le, mul_le_mul_of_nonneg_left hz.2 (Real.exp_pos _).le⟩

theorem meas_bd (E : Type) [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] (x : ℝ) :
    MeasurableSet (S04C1.bd E x) := (isClosed_Icc.preimage continuous_norm).measurableSet

theorem bd_ne (x : ℝ) : S04C1.bd ℝ x ⊆ {0}ᶜ := by
  rintro t ht rfl
  have := ht.1
  rw [norm_zero] at this
  exact absurd this (not_le.2 (Real.exp_pos _))

theorem lat_area_good {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) : ∀ᵐ Y ∂latLaw, AreaGood γ Y :=
  (A2a_of hγ S03S2.loc_latH).mono fun _ h => h.1

theorem lat_edge_good_ae {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) : ∀ᵐ Y ∂latLaw, EdgeGood γ {0}ᶜ Y :=
  A2b_of hγ S03A6B.flat0 S03S2.edge_latH

theorem measurable_lat_area (γ : ℝ) {A : Set ℂ} (hA : MeasurableSet A) :
    Measurable fun Y : HField => S01.normalizedChaos γ (latField γ Y) A :=
  ((Measure.measurable_coe hA).comp ((S03A2M.area_borel γ hWin).1.comp (S04C3.lat_meas γ hWin))).const_mul _

theorem measurable_lat_edge (γ : ℝ) {A : Set ℝ} (hA : MeasurableSet A) :
    Measurable fun Y : HField => (ENNReal.ofReal (2 - γ))⁻¹ * qLen γ (latField γ Y) A :=
  ((Measure.measurable_coe hA).comp ((S04C3.meas_qLen γ).comp (S04C3.lat_meas γ hWin))).const_mul _

theorem lat_area_free {γ q : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) (hq : 0 < q) (M : ℕ) (x θ : ℝ) :
    S03F3.radLaw 2 (tame M) * ∫⁻ Y, S01.normalizedChaos γ (latField γ Y) (S04C1.bd ℂ x ∩ flat θ) ^ q ∂latLaw ≤
      ENNReal.ofReal (Real.exp (16 + 2 * M)) ^ q *
        ∫⁻ h, S01.normalizedChaos γ h (S04C1.bd ℂ (-4) ∩ flat θ) ^ q ∂freeLaw := by
  have hS : ∀ y, MeasurableSet (S04C1.bd ℂ y ∩ flat θ) := fun y => (meas_bd ℂ y).inter (measurableSet_flat θ)
  have h1 : ∫⁻ Y, S01.normalizedChaos γ (latField γ Y) (S04C1.bd ℂ x ∩ flat θ) ^ q ∂latLaw ≤
      ∫⁻ Y, S01.normalizedChaos γ (latField γ Y) (S04C1.bd ℂ (-4) ∩ flat θ) ^ q ∂latLaw := by
    refine (S03A6B.inv_le (S03F3.symm_half.1 _ (Real.exp_pos (-4 - x))) _).trans (lintegral_mono_ae ?_)
    filter_upwards [lat_area_good hγ] with Y hY
    refine ENNReal.rpow_le_rpow (mul_le_mul_right (lat_area_le hγ (Real.exp_pos _) hY (hS x) fun z hz => ?_) _) hq.le
    exact ⟨dil_band hz.1 (S03A6B.norm_dil (Real.exp_pos _) z), dil_flat (Real.exp_pos _) hz.2⟩
  refine (mul_le_mul_right h1 _).trans ((free_dom ((measurable_lat_area γ (hS (-4))).pow_const q) M (lat_area_good hγ)
    (F := fun h => (ENNReal.ofReal (Real.exp (16 + 2 * M)) * S01.normalizedChaos γ h (S04C1.bd ℂ (-4) ∩ flat θ)) ^ q)
    fun X hX Y hY => ENNReal.rpow_le_rpow ?_ hq.le).trans (le_of_eq ?_))
  · refine (mul_le_mul_right (area_cmp hγ hX hY (hS (-4)) inter_subset_left) _).trans (le_of_eq ?_)
    exact mul_left_comm _ _ _
  · simp only [ENNReal.mul_rpow_of_nonneg _ _ hq.le]
    exact lintegral_const_mul' _ _ (ENNReal.rpow_lt_top_of_nonneg hq.le ENNReal.ofReal_ne_top).ne

theorem lat_edge_free {γ q : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) (hq : 0 < q) (M : ℕ) (x : ℝ) :
    S03F3.radLaw 2 (tame M) * ∫⁻ Y, ((ENNReal.ofReal (2 - γ))⁻¹ * qLen γ (latField γ Y) (S04C1.bd ℝ x)) ^ q ∂latLaw ≤
      ENNReal.ofReal (Real.exp (16 + 2 * M)) ^ q *
        ∫⁻ h : HField, ((ENNReal.ofReal (2 - γ))⁻¹ * qLen γ h (S04C1.bd ℝ (-4))) ^ q ∂freeLaw := by
  have h1 : ∫⁻ Y, ((ENNReal.ofReal (2 - γ))⁻¹ * qLen γ (latField γ Y) (S04C1.bd ℝ x)) ^ q ∂latLaw ≤
      ∫⁻ Y, ((ENNReal.ofReal (2 - γ))⁻¹ * qLen γ (latField γ Y) (S04C1.bd ℝ (-4))) ^ q ∂latLaw := by
    refine (S03A6B.inv_le (S03F3.symm_half.1 _ (Real.exp_pos (-4 - x))) _).trans (lintegral_mono_ae ?_)
    filter_upwards [lat_edge_good_ae hγ] with Y hY
    refine ENNReal.rpow_le_rpow (mul_le_mul_right (lat_edge_le hγ (Real.exp_pos _) hY (meas_bd ℝ x) (bd_ne x)
      fun z hz => ?_) _) hq.le
    refine dil_band hz ?_
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  refine (mul_le_mul_right h1 _).trans ((free_dom ((measurable_lat_edge γ (meas_bd ℝ (-4))).pow_const q) M
    (lat_edge_good_ae hγ) (F := fun h => (ENNReal.ofReal (Real.exp (16 + 2 * M)) *
      ((ENNReal.ofReal (2 - γ))⁻¹ * qLen γ h (S04C1.bd ℝ (-4)))) ^ q)
    fun X hX Y hY => ENNReal.rpow_le_rpow ?_ hq.le).trans (le_of_eq ?_))
  · refine (mul_le_mul_right (edge_cmp hγ hX hY) _).trans (le_of_eq ?_)
    ring
  · simp only [ENNReal.mul_rpow_of_nonneg _ _ hq.le]
    exact lintegral_const_mul' _ _ (ENNReal.rpow_lt_top_of_nonneg hq.le ENNReal.ofReal_ne_top).ne

end CriticalFK.P98
