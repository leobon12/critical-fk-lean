import CriticalFK.P58GoodSpatial
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P58

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]

/-- A bounded joint version with a single exceptional event in the sample variable. -/
def BoundedKernel (μ : Measure Ω) (F : Ω → X → ℝ) : Prop :=
  ∃ G : Ω × X → ℝ, Measurable G ∧
    (∀ᵐ h ∂μ, ∀ x, G (h,x) = F h x) ∧ ∃ C : ℝ, ∀ p, ‖G p‖ ≤ C

lemma BoundedKernel.sub {μ : Measure Ω} {F F' : Ω → X → ℝ}
    (hF : BoundedKernel μ F) (hF' : BoundedKernel μ F') :
    BoundedKernel μ (fun h x => F h x - F' h x) := by
  obtain ⟨G, mG, eG, C, hC⟩ := hF
  obtain ⟨G', mG', eG', C', hC'⟩ := hF'
  refine ⟨G - G', mG.sub mG', ?_, C + C', fun p => (norm_sub_le _ _).trans (add_le_add (hC p) (hC' p))⟩
  filter_upwards [eG, eG'] with h hh hh'
  intro x
  simp only [Pi.sub_apply, hh, hh']

lemma BoundedKernel.const_mul {μ : Measure Ω} {F : Ω → X → ℝ}
    (hF : BoundedKernel μ F) (c : ℝ) : BoundedKernel μ (fun h x => c * F h x) := by
  obtain ⟨G, mG, eG, C, hC⟩ := hF
  refine ⟨fun p => c * G p, mG.const_mul c, ?_, ‖c‖ * C, ?_⟩
  · filter_upwards [eG] with h hh
    exact fun x => congrArg (c * ·) (hh x)
  · intro p
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC p) (norm_nonneg c)

lemma BoundedKernel.eval_memLp {μ : Measure Ω} [IsFiniteMeasure μ] {F : Ω → X → ℝ}
    (hF : BoundedKernel μ F) (x : X) (p : ℝ≥0∞) : MemLp (fun h => F h x) p μ := by
  obtain ⟨G, mG, eG, C, hC⟩ := hF
  exact MemLp.ae_eq (eG.mono fun h hh => hh x)
    (MemLp.of_bound (mG.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable C
      (ae_of_all _ (fun h => hC (h,x))))

lemma BoundedKernel.pair_integrable {μ : Measure Ω} [IsFiniteMeasure μ]
    {F F' : Ω → X → ℝ} (hF : BoundedKernel μ F) (hF' : BoundedKernel μ F') (x y : X) :
    Integrable (fun h => F h x * F' h y) μ :=
  (hF.eval_memLp x 2).integrable_mul (hF'.eval_memLp y 2)

lemma BoundedKernel.integral_memLp {μ : Measure Ω} [IsFiniteMeasure μ]
    {ν : Measure X} [IsFiniteMeasure ν] {F : Ω → X → ℝ}
    (hF : BoundedKernel μ F) (p : ℝ≥0∞) : MemLp (fun h => ∫ x, F h x ∂ν) p μ := by
  obtain ⟨G, mG, eG, C, hC⟩ := hF
  have hm : StronglyMeasurable (fun h => ∫ x, G (h,x) ∂ν) := mG.stronglyMeasurable.integral_prod_right'
  apply MemLp.ae_eq (eG.mono fun h hh => integral_congr_ae (ae_of_all _ hh))
  exact MemLp.of_bound hm.aestronglyMeasurable (C * ν.real univ)
    (ae_of_all _ fun h => norm_integral_le_of_norm_le_const (ae_of_all _ (fun x => hC (h,x))))

lemma BoundedKernel.section_integrable {μ : Measure Ω} {ν : Measure X} [IsFiniteMeasure ν]
    {F : Ω → X → ℝ} (hF : BoundedKernel μ F) : ∀ᵐ h ∂μ, Integrable (F h) ν := by
  obtain ⟨G, mG, eG, C, hC⟩ := hF
  filter_upwards [eG] with h hh
  apply (Integrable.of_bound (mG.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable C
    (ae_of_all _ (fun x => hC (h,x)))).congr
  exact ae_of_all _ hh

lemma BoundedKernel.pair_fubini {μ : Measure Ω} [IsFiniteMeasure μ]
    {ν : Measure X} [IsFiniteMeasure ν] {F F' : Ω → X → ℝ}
    (hF : BoundedKernel μ F) (hF' : BoundedKernel μ F') :
    Integrable (fun q : X × X => ∫ h, F h q.1 * F' h q.2 ∂μ) (ν.prod ν) ∧
    (∫ h, (∫ x, F h x ∂ν) * (∫ y, F' h y ∂ν) ∂μ) =
      ∫ q : X × X, (∫ h, F h q.1 * F' h q.2 ∂μ) ∂ν.prod ν := by
  obtain ⟨G, mG, eG, C, hC⟩ := hF
  obtain ⟨G', mG', eG', C', hC'⟩ := hF'
  let J : Ω × (X × X) → ℝ := fun p => G (p.1,p.2.1) * G' (p.1,p.2.2)
  have mJ : Measurable J :=
    (mG.comp (measurable_fst.prodMk measurable_snd.fst)).mul
      (mG'.comp (measurable_fst.prodMk measurable_snd.snd))
  have iJ : Integrable J (μ.prod (ν.prod ν)) := by
    apply Integrable.of_bound mJ.aestronglyMeasurable (|C| * |C'|)
    exact ae_of_all _ fun p => by
      change ‖G (p.1,p.2.1) * G' (p.1,p.2.2)‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul ((hC _).trans (le_abs_self _)) ((hC' _).trans (le_abs_self _))
        (norm_nonneg _) (abs_nonneg _)
  have eJ : ∀ q : X × X, (∫ h, J (h,q) ∂μ) = ∫ h, F h q.1 * F' h q.2 ∂μ := by
    intro q
    apply integral_congr_ae
    filter_upwards [eG, eG'] with h hh hh'
    simp only [J, hh, hh']
  refine ⟨iJ.integral_prod_right.congr (ae_of_all _ eJ), ?_⟩
  calc
    _ = ∫ h, (∫ q : X × X, J (h,q) ∂ν.prod ν) ∂μ := by
      apply integral_congr_ae
      filter_upwards [eG, eG'] with h hh hh'
      simp only [J, hh, hh']
      exact (integral_prod_mul (F h) (F' h)).symm
    _ = ∫ q : X × X, (∫ h, J (h,q) ∂μ) ∂ν.prod ν := integral_integral_swap iJ
    _ = _ := integral_congr_ae (ae_of_all _ eJ)

open S31

lemma good_weighted_version {z : ℂ} {r : ℝ} {K : Set ℂ} {a : ℝ}
    (ha : Admissible z r K a) {b n T : ℝ} (hb : 0 ≤ b) (hn : a ≤ n) (hT : n ≤ T)
    {k : Option ℝ} (hk : KindOK k) {f : C(ℂ, ℝ)} (hf : NonnegTest K f)
    {M : ℝ} (hM : 0 ≤ M) (hfM : ∀ x, |f x| ≤ M) :
    BoundedKernel (S01.diskLaw z r) (fun h x => f x * density b n k T h x) := by
  obtain ⟨N, mN, eN, bN⟩ := good_density_version ha hn hT b k
  refine ⟨fun p => f p.2 * N p, (f.continuous.measurable.comp measurable_snd).mul mN, ?_,
    M * ((4 * Real.exp (2 * b) * (1 + Real.sqrt T)) * Real.exp (2 * T - barrier T / 2)), ?_⟩
  · filter_upwards [eN] with h hh
    intro x
    by_cases hx : x ∈ K
    · rw [hh x hx]
    · simp [test_eq_zero hf hx]
  · rintro ⟨h,x⟩
    rw [norm_mul, Real.norm_eq_abs (f x), bN]
    apply mul_le_mul (hfM x) _ (norm_nonneg _) hM
    rw [Real.norm_eq_abs, abs_of_nonneg (P57.raw_nonneg
      (show 0 ≤ T by linarith [ha.2.2.2.1]) hT hk _)]
    exact P57.raw_bound hb (by linarith [ha.2.2.2.1]) hT hk _

lemma mass_restrict {U : Window} {K : Set ℂ} {f : C(ℂ, ℝ)} (hf : NonnegTest K f)
    (N : Fld U → ℂ → ℝ) (h : Fld U) :
    S31.mass f N h = ∫ x in K, f x * N h x := by
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
    simp [test_eq_zero hf hx])).symm

end CriticalFK.P58
