import CriticalFK.P1206Cut
import CriticalFK.P211Kernel
import IGBlueprint.Lib.N4_1NoiseTransport
import InteractingSLE.GFF.Markov

/-! P1206, 3: windows moved by a generator, and their Green forms. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory Metric IGBlueprint
open SupercriticalConformalCovariance (IsConformalBijection confPushTest)
namespace CriticalFK.P1206
open S10 P1018 P1183 LQGMetric

/-- The moved window. The new origin belongs to it if the old point does, never
because of the pole. -/
def mvW (g : Generator) (U : Window) : Window :=
  ⟨{z | g.homeo.symm (pt z) ∈ onSphere U},
    (OnePoint.isOpenEmbedding_coe.isOpenMap _ U.isOpen).preimage
      (g.homeo.symm.continuous.comp OnePoint.continuous_coe)⟩

theorem mem_mvW {g : Generator} {U : Window} {z : ℂ} :
    z ∈ points (mvW g U) ↔ g.homeo.symm (pt z) ∈ onSphere U := Iff.rfl

theorem mem_sphere {U : Window} {z : ℂ} : pt z ∈ onSphere U ↔ z ∈ points U :=
  OnePoint.coe_injective.mem_set_image

theorem mem_mvW_ne {g : Generator} {U : Window} {z : ℂ} (hz : z ≠ 0) :
    z ∈ points (mvW g U) ↔ g.backCoord z ∈ points U := by
  rw [mem_mvW, P1198.symm_pt g hz, mem_sphere]

theorem mem_affine {a b : ℂ} {ha : a ≠ 0} {U : Window} {z : ℂ} :
    z ∈ points (mvW (.affine a b ha) U) ↔ a⁻¹ * (z - b) ∈ points U := by
  have h1 : (Generator.affine a b ha).homeo.symm (pt z) = pt (a⁻¹ * (z - b)) := by
    rw [Homeomorph.symm_apply_eq]
    exact congrArg pt (P1198.fwd_back (.affine a b ha) z).symm
  rw [mem_mvW, h1, mem_sphere]

theorem zero_inversion (U : Window) : (0 : ℂ) ∉ points (mvW .inversion U) := by
  rw [mem_mvW]
  rintro ⟨z, -, hz⟩
  have h1 : Generator.inversion.homeo.symm (pt 0) = pole :=
    Lib.SphereTopology.invert_pt_zero
  rw [h1] at hz
  exact OnePoint.coe_ne_infty z hz

theorem mvW_mono (g : Generator) {U V : Window} (h : U ≤ V) : mvW g U ≤ mvW g V :=
  fun _ hz => image_mono (f := pt) (show points U ⊆ points V from h) hz

theorem measurable_mvW (g : Generator) : Measurable (mvW g) := by
  refine MoT.S05M2.measurable_window_iff.2 fun q r _ => ?_
  set K := closedBall (MoT.S05M2.rpt q) (r : ℝ)
  have hK : IsCompact K := isCompact_closedBall _ _
  cases g with
  | affine a b ha =>
    have h := P211.meas_sub_window (hK.image
      (show Continuous fun z : ℂ => a⁻¹ * (z - b) by fun_prop))
    convert h using 1
    ext U
    show K ⊆ _ ↔ _ '' K ⊆ _
    rw [image_subset_iff]
    exact forall₂_congr fun z _ => mem_affine
  | inversion =>
    by_cases h0 : (0 : ℂ) ∈ K
    · convert MeasurableSet.empty using 1
      exact eq_empty_iff_forall_notMem.2 fun U hU => zero_inversion U (hU h0)
    · have hc : ContinuousOn (fun z : ℂ => z⁻¹) K := fun z hz =>
        (continuousAt_inv₀ fun h => h0 (h ▸ hz)).continuousWithinAt
      convert P211.meas_sub_window (hK.image_of_continuousOn hc) using 1
      ext U
      show K ⊆ _ ↔ _ '' K ⊆ _
      rw [image_subset_iff]
      exact forall₂_congr fun z hz => mem_mvW_ne (g := .inversion) fun h => h0 (h ▸ hz)

/-- The Green form of the moved window on a test away from the origin. -/
theorem green_mv (g : Generator) (O : Window) (χ : Test PP) :
    greenCov (points (mvW g O)) χ χ = greenCov (points O) (psh g χ) (psh g χ) := by
  have h0 : (0 : ℂ) ∉ tsupport χ := fun h => mem_PP.1 (χ.tsupport_subset h) rfl
  refine (Lib.N21_2.greenCov_remove_point (mvW g O).isOpen 0 χ χ h0 h0).trans (Eq.trans ?_
    (Lib.N21_2.greenCov_remove_point O.isOpen (q0 g) (psh g χ) (psh g χ)
      (fun h => psh_supp g χ h rfl) (fun h => psh_supp g χ h rfl)).symm)
  rw [psh_coe]
  refine (Lib.N4_1.greenCov_subdomain_transport (conf g) (D := points (mvW g O) \ {0})
    (E := points O \ {q0 g}) (fun z hz => mem_PP.2 hz.2)
    ((mvW g O).isOpen.sdiff isClosed_singleton) (O.isOpen.sdiff isClosed_singleton) ?_ χ χ).symm
  ext w
  constructor
  · rintro ⟨z, ⟨hz, hz0⟩, rfl⟩
    exact ⟨(mem_mvW_ne hz0).1 hz, fun h => hz0 (P1198.back_injective g h)⟩
  · rintro ⟨hw, hw0⟩
    have h1 : P1198.fwd g w ≠ 0 := fun h => hw0 (by
      show w = q0 g
      rw [q0, ← h, P1198.back_fwd])
    exact ⟨P1198.fwd g w, ⟨(mem_mvW_ne h1).2 (by rwa [P1198.back_fwd]), h1⟩, P1198.back_fwd g w⟩

/-- A test is seen in an open set by its values there. -/
theorem green_congr (O : Window) {ρ σ : PlaneTest} (h : ∀ z ∈ points O, ρ z = σ z) :
    greenCov (points O) ρ ρ = greenCov (points O) σ σ := by
  have e : (points O).indicator ρ = (points O).indicator σ := indicator_congr h
  have h1 := InteractingSLE.GFF.zeroGFFTestCov_indicator O ρ.continuous ρ.hasCompactSupport
    ρ.continuous ρ.hasCompactSupport
  have h2 := InteractingSLE.GFF.zeroGFFTestCov_indicator O σ.continuous σ.hasCompactSupport
    σ.continuous σ.hasCompactSupport
  show QuantumZipper.zeroGFFTestCov O ρ ρ = QuantumZipper.zeroGFFTestCov O σ σ
  rw [← h1, ← h2]
  exact congrArg₂ (QuantumZipper.zeroGFFTestCov (O : Set ℂ)) e e

theorem green_cut (g : Generator) {O : Window} (hO : Bornology.IsBounded (points O))
    (φ : PlaneTest) : Tendsto (fun n => greenCov (points (mvW g O)) (cut n φ) (cut n φ)) atTop
      (𝓝 (greenCov (points (mvW g O)) φ φ)) := by
  cases g with
  | affine a b ha =>
    have h1 : Bornology.IsBounded (points (mvW (.affine a b ha) O)) := by
      have h2 : IsCompact ((fun z : ℂ => a * z + b) '' closure (points O)) :=
        hO.isCompact_closure.image (by fun_prop)
      refine h2.isBounded.subset fun z hz => ⟨_, subset_closure (mem_affine.1 hz), ?_⟩
      show a * (a⁻¹ * (z - b)) + b = z
      rw [mul_inv_cancel_left₀ ha, sub_add_cancel]
    obtain ⟨R, hR⟩ := (h1.union φ.hasCompactSupport.isCompact.isBounded).subset_ball 0
    let U : Window := ⟨ball 0 R, isOpen_ball⟩
    let φ' : Test U := ⟨φ, φ.contDiff, φ.hasCompactSupport, subset_union_right.trans hR⟩
    exact cov_cut_sub (U := U) isBounded_ball
      (show mvW _ O ≤ U from subset_union_left.trans hR) φ'
  | inversion =>
    obtain ⟨R, hR⟩ := hO.subset_closedBall 0
    have hR0 : 0 < max R 1 := lt_max_of_lt_right one_pos
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).eventually (Iio_mem_nhds (inv_pos.2 hR0))] with n hn
    rw [← coe_up]
    refine green_congr _ fun z hz => ?_
    have hz0 : z ≠ 0 := fun h => zero_inversion O (h ▸ hz)
    have h1 := (mem_mvW_ne (g := .inversion) hz0).1 hz
    have h2 : ‖z⁻¹‖ ≤ max R 1 := (mem_closedBall_zero_iff.1 (hR h1)).trans (le_max_left _ _)
    rw [norm_inv] at h2
    have h3 : (max R 1)⁻¹ ≤ ‖z‖ := inv_le_of_inv_le₀ (norm_pos_iff.2 hz0) h2
    rw [up_apply, cut_apply, bmp_far n ((le_of_lt hn).trans h3), sub_zero, one_mul]

end CriticalFK.P1206
