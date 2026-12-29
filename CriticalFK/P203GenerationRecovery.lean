import CriticalFK.P203GenerationVariance
import CriticalFK.P203ResidualMoments
import IGBlueprint.Lib.N29_4QVLimit

/-! The actual disk field is a measurable function of all its revealed
finite generations. This is proved by vanishing mean-square errors. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint

namespace CriticalFK.P203
open S10 P201

def generationScalar (U : Window) (c : ℝ) (φ : Test U) (n : ℕ) (A : Layer) : ℝ :=
  ∫ z, clip (generationBound c n) (layerMean U A z) * φ z

theorem measurable_generationScalar {U : Window} (hU : Bornology.IsBounded (points U))
    (c : ℝ) (φ : Test U) (n : ℕ) : Measurable (generationScalar U c φ n) :=
  (presc_layer hU (generationBound_nonneg c n)).mm φ

theorem generation_error_square (hF : S43.U6_1a)
    {U : Window} (hU : S43.BoundedDisk U) (c : ℝ) (φ : Test U) (n : ℕ) :
    Integrable (fun h => (h φ - generationScalar U c φ n (generationLayer U c n h)) ^ 2)
        (gffLaw U (fun _ => c)) ∧
      (∫ h, (h φ - generationScalar U c φ n (generationLayer U c n h)) ^ 2
        ∂gffLaw U (fun _ => c)) =
      ∫ h, gv (points (off U (generationLayer U c n h))) φ ∂gffLaw U (fun _ => c) := by
  letI := P201.gff_prob hU.2 c
  have hr := generationLayer_reveals hF hU c n
  exact residual_square_integral hU.2 measurable_id hr.meas
    (presc_layer hU.2 (generationBound_nonneg c n))
    (hr.idt (generationBound_nonneg c n) (fun s hs => abs_le.2 hs)) φ

theorem generation_error_tendstoInMeasure (hF : S43.U6_1a)
    {U : Window} (hU : S43.BoundedDisk U) (c : ℝ) (φ : Test U) :
    TendstoInMeasure (gffLaw U (fun _ => c))
      (fun n h => h φ - generationScalar U c φ n (generationLayer U c n h)) atTop
      (fun _ => 0) := by
  apply Lib.N29_4.tendstoInMeasure_zero_of_integral_sq
  · intro n
    apply (memLp_two_iff_integrable_sq
      ((meas_ev φ).sub ((measurable_generationScalar hU.2 c φ n).comp
        (generationLayer_reveals hF hU c n).meas)).aestronglyMeasurable).2
    exact (generation_error_square hF hU c φ n).1
  · exact (generation_variance_integral_tendsto hF hU c φ).congr
      (fun n => (generation_error_square hF hU c φ n).2.symm)

def generationSequence (U : Window) (c : ℝ) (h : Fld U) : ℕ → Layer :=
  fun n => generationLayer U c n h

theorem measurable_generationSequence (hF : S43.U6_1a)
    {U : Window} (hU : S43.BoundedDisk U) (c : ℝ) :
    Measurable (generationSequence U c) :=
  Measurable.of_eval fun n => (generationLayer_reveals hF hU c n).meas

theorem scalar_from_generations (hF : S43.U6_1a)
    {U : Window} (hU : S43.BoundedDisk U) (c : ℝ) (φ : Test U) :
    ∃ R : (ℕ → Layer) → ℝ, Measurable R ∧
      ∀ᵐ h ∂gffLaw U (fun _ => c), R (generationSequence U c h) = h φ := by
  obtain ⟨ns, -, hns⟩ := (generation_error_tendstoInMeasure hF hU c φ).exists_seq_tendsto_ae
  let R : (ℕ → Layer) → ℝ := fun A =>
    limUnder atTop fun i => generationScalar U c φ (ns i) (A (ns i))
  refine ⟨R, ?_, ?_⟩
  · exact measurable_limUnder fun i =>
      (measurable_generationScalar hU.2 c φ (ns i)).comp (measurable_pi_apply (ns i))
  · filter_upwards [hns] with h hh
    have ht : Tendsto (fun i => generationScalar U c φ (ns i)
        (generationSequence U c h (ns i))) atTop (𝓝 (h φ)) := by
      have hc : Tendsto (fun _ : ℕ => h φ) atTop (𝓝 (h φ)) := tendsto_const_nhds
      simpa only [sub_sub_cancel, sub_zero, generationSequence] using hc.sub hh
    exact ht.limUnder_eq

theorem field_from_generations (hF : S43.U6_1a)
    {U : Window} (hU : S43.BoundedDisk U) (c : ℝ) :
    ∃ R : (ℕ → Layer) → Fld U, Measurable R ∧
      ∀ᵐ h ∂gffLaw U (fun _ => c), R (generationSequence U c h) = h := by
  letI : StandardBorelSpace (Fld U) := LQGMetric.standardBorelSpace_distOn U
  let E : Fld U → (ℕ × ℕ → ℝ) := fun h j => h (LQGMetric.distGen U j)
  have hm : Measurable E := Measurable.of_eval fun j => meas_ev (LQGMetric.distGen U j)
  have hi : Function.Injective E := LQGMetric.injective_distOn_pairings U
  have hE := hm.measurableEmbedding hi
  choose R hR he using fun j : ℕ × ℕ =>
    scalar_from_generations hF hU c (LQGMetric.distGen U j)
  let F : (ℕ → Layer) → (ℕ × ℕ → ℝ) := fun A j => R j A
  refine ⟨hE.invFun ∘ F, hE.measurable_invFun.comp (Measurable.of_eval hR), ?_⟩
  filter_upwards [ae_all_iff.2 he] with h hh
  have hEq : F (generationSequence U c h) = E h := funext hh
  change hE.invFun (F (generationSequence U c h)) = h
  rw [hEq]
  exact hE.leftInverse_invFun h

end CriticalFK.P203
