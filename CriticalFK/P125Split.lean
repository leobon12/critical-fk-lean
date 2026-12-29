import CriticalFK.P40PlaneBridge
import MoT.S03F2E
import LQGMetric.Papers.DG.L2_2D
import LQGMetric.Papers.DFGPS.P3_10Moment
import InteractingSLE.GFF.LocalSets.BoundaryVanishing

/-! P125. The normalized plane field in a bounded open set off the unit circle: a zero boundary field
plus a harmonic function with Gaussian tails on compact sets, the latter jointly measurable. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LQGMetric IGBlueprint MoT MoT.S03F1
open InteractingSLE.GFF (IsHarmRep restrictDist)
open scoped ENNReal Classical

namespace CriticalFK.P125

abbrev wp : Measure PlaneField := S01.wholePlaneLaw

instance : IsProbabilityMeasure wp := by
  unfold wp S01.wholePlaneLaw; infer_instance

theorem wp_norm : IsNormalizedWPGFF (id : PlaneField → PlaneField) wp := P40.wholePlaneLaw_normalized

lemma restrictDist_eq (W : Window) (h : PlaneField) (φ : Test W) :
    restrictDist W h φ = restrictField W h φ := by
  rw [S03F1.restrict_eval le_top, Lib.N2_3R.asTest_eq le_top]; rfl

theorem exists_split {W : Window} (hb : Bornology.IsBounded (W : Set ℂ)) (h0 : circ (W : Set ℂ) = 0) :
    ∃ (Z : PlaneField → PlaneField) (H : PlaneField × ℂ → ℝ), Measurable Z ∧ Measurable H ∧
      IsZeroBoundaryGFF W (fun h => restrictField W (Z h)) wp ∧
      (∀ᵐ h ∂wp, ContinuousOn (fun z => H (h, z)) W ∧
        ∀ φ : Test W, restrictField W h φ = restrictField W (Z h) φ + ∫ z, H (h, z) * φ z) ∧
      ∀ K : Set ℂ, IsCompact K → K ⊆ (W : Set ℂ) → ∃ a₀ a₁ : ℝ, 0 < a₁ ∧ ∀ A : ℝ, 0 ≤ A →
        wp {h | ∃ z ∈ K, A < |H (h, z)|} ≤ ENNReal.ofReal (a₀ * Real.exp (-a₁ * A ^ 2)) := by
  have hG : IsGauss ⊤ (pinKer kerC circ) wp (id : PlaneField → PlaneField) := (gauss_circ_iff measurable_id).2 wp_norm
  obtain ⟨Zs, hZs, -, hi⟩ := S03F2.exists_parts circ_pin.1 measurable_id hG
    (V := fun _ : Unit => W) (fun _ => hb) (fun _ => h0) (fun i j hij => (hij (Subsingleton.elim _ _)).elim)
  let Z := Zs ()
  let R : PlaneField → PlaneField := fun h => h - Z h
  have hZm : Measurable Z := (hZs ()).meas
  have hRm : Measurable R := measurable_distOn_iff.2 fun φ =>
    (measurable_distOn_apply φ).sub ((measurable_distOn_apply φ).comp hZm)
  have hind : IndepFun R Z wp := by
    have h := hi.comp (measurable_pi_apply ()) measurable_id
    simpa only [Finset.univ_unique, Finset.sum_singleton, Function.comp_def, id_eq, R, Z] using h.symm
  have hzb := (hZs ()).zb
  have hharm : ∀ᵐ h ∂wp, ∃ g, IsHarmRep W (restrictDist W (R h)) g := (hZs ()).harm
  obtain ⟨S, H, hS, hS0, hHm, hSr, hH⟩ :=
    InteractingSLE.GFF.exists_measurable_harmonic_version (U := W) (D := ⊤) le_top hRm hharm
  have hSae : ∀ᵐ h ∂wp, h ∈ S := ae_iff.2 hS0
  refine ⟨Z, H, hZm, hHm, ?_, ?_, fun K hK hKW => ?_⟩
  · simpa only [funext (S03F2.restrictField_eq_restrictTo W)] using hzb
  · filter_upwards [hSae] with h hh
    obtain ⟨g, hg⟩ := hSr h hh
    refine ⟨?_, fun φ => ?_⟩
    · refine ContinuousOn.congr (f := g) (fun z hz => ?_) fun z hz => hH h hh g hg z hz
      exact (hg.1 z hz).1.continuousAt.continuousWithinAt
    · have h1 : restrictField W h φ - restrictField W (Z h) φ = ∫ z, g z * φ z := by
        rw [← hg.2 φ, restrictDist_eq, S03F1.restrict_eval le_top, S03F1.restrict_eval le_top, S03F1.restrict_eval le_top]
        rfl
      rw [← sub_eq_iff_eq_add', h1]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      by_cases hz : z ∈ (W : Set ℂ)
      · simp only [hH h hh g hg z hz]
      · have : φ z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (φ.tsupport_subset h)
        simp only [this, mul_zero]
  · obtain ⟨a₀, a₁, ha, ht⟩ := DG.L22.dg_lemma22_tail (h := id) wp_norm hRm
      (Eventually.of_forall fun h => (sub_add_cancel h (Z h)).symm) hind hzb hK hKW
    refine ⟨a₀, a₁, ha, fun A hA => le_trans ?_ (ht A hA)⟩
    refine measure_mono_ae ?_
    filter_upwards [hSae] with h hh
    rintro ⟨z, hz, hz'⟩
    obtain ⟨g, hg⟩ := hSr h hh
    exact ⟨g, hg.1, hg.2, z, hz, by rwa [← hH h hh g hg z (hKW hz)]⟩

end CriticalFK.P125
