import CriticalFK.P56BoundaryMoments
import CriticalFK.P56Masses

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.P56.Boundary
open S32

theorem supported_mass_integrable {U : Window} {P : Measure (Fld U)} [SFinite P]
    {K : Set ℝ} (hK : IsCompact K) {f : C(ℝ, ℝ)} (hf : tsupport f ⊆ K)
    {N : Fld U → ℝ → ℝ}
    (hN : Integrable (fun p : Fld U × ℝ => N p.1 p.2) (P.prod (volume.restrict K))) :
    AEMeasurable (mass f N) P ∧
      (∀ᵐ h ∂P, Integrable (fun x => f x * N h x) volume) ∧
      Integrable (mass f N) P := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn f.continuous.continuousOn
  have hb : ∀ᵐ p ∂P.prod (volume.restrict K), ‖f p.2‖ ≤ C := by
    have hx := (Measure.quasiMeasurePreserving_snd (μ := P) (ν := volume.restrict K)).ae
      (ae_restrict_mem (μ := (volume : Measure ℝ)) hK.measurableSet)
    filter_upwards [hx] with p hp using hC p.2 hp
  have hi := hN.bdd_mul (f.continuous.measurable.comp measurable_snd).aestronglyMeasurable hb
  have hzero (h : Fld U) (x : ℝ) (hx : x ∉ K) : f x * N h x = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (fun ht => hx (hf ht)), zero_mul]
  have he : (fun h => ∫ x in K, f x * N h x) = mass f N := by
    funext h
    exact setIntegral_eq_integral_of_forall_compl_eq_zero (hzero h)
  have hmass : Integrable (mass f N) P := by
    rw [← he]
    exact hi.integral_prod_left
  refine ⟨hmass.aemeasurable, ?_, hmass⟩
  filter_upwards [hi.prod_right_ae] with h hh
  exact IntegrableOn.integrable_of_forall_notMem_eq_zero hh (hzero h)

theorem integrable_positive_weight {z : ℝ} {r : ℝ} {K : Set ℝ} {t₀ T : ℝ}
    (hA : Admissible z r K t₀) (hT : t₀ ≤ T) (γ δ b : ℝ) :
    Integrable (fun p : Fld (S01.diskWindow z r) × ℝ =>
      exponential γ T p.1 p.2 * weight δ (max 0 (deficit b p.1 p.2 T)))
      ((S01.diskLaw z r).prod (volume.restrict K)) := by
  have hm := measurable_line (U := S01.diskWindow z r) T
  have hs : MeasurableSet {p : Fld (S01.diskWindow z r) × ℝ | 0 ≤ deficit b p.1 p.2 T} :=
    measurableSet_le measurable_const (measurable_const.sub hm)
  apply ((integrable_weighted_exponential hA hT γ δ b).indicator hs).congr
  exact ae_of_all _ fun p => by
    by_cases hp : 0 ≤ deficit b p.1 p.2 T
    · simp only [Set.indicator, mem_ofPred_eq, hp, ↓reduceIte, max_eq_right hp]
    · simp only [Set.indicator, mem_ofPred_eq, hp, ↓reduceIte,
        max_eq_left (le_of_not_ge hp), weight_zero, mul_zero]

end CriticalFK.P56.Boundary

namespace CriticalFK.P56
open S32 Boundary

theorem C0_Masses_of : CriticalFK.S32.C0_Masses := by
  intro z r K t₀ hA b _
  letI := (A1_ExactCovariance_of z r _ t₀ (admissible_real_image hA)).1.isProbabilityMeasure
  refine ⟨Boundary.null_ceiling hA b, ?_⟩
  intro n hn T hT δ _
  refine ⟨fun x hx => Boundary.circle_events_point hA hn hx, ?_⟩
  intro f hf N hN
  apply Boundary.supported_mass_integrable hA.2.1 hf.1
  have htime : t₀ ≤ T := hn.trans hT
  obtain ⟨hgood, halive⟩ := Boundary.circle_events_product (b := b) (T := T) hA hn
  have hweight := Boundary.integrable_weighted_exponential hA htime (criticalExponent-δ) δ b
  have hSH := (Boundary.integrable_exponential hA htime criticalExponent).const_mul (Real.sqrt T)
  simp only [mem_insert_iff, mem_singleton_iff] at hN
  rcases hN with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hweight.indicator₀ hgood
  · exact hSH.indicator₀ hgood
  · apply (hweight.indicator₀ (halive.inter hgood.compl)).congr
    exact ae_of_all _ fun p => by
      simp only [badDensity, Kernel.badDensity, Set.indicator, mem_inter_iff, mem_compl_iff, mem_ofPred_eq]
  · apply (hSH.indicator₀ (halive.inter hgood.compl)).congr
    exact ae_of_all _ fun p => by
      simp only [badSHDensity, Kernel.badSHDensity, Set.indicator, mem_inter_iff, mem_compl_iff, mem_ofPred_eq]
  · exact hweight.indicator₀ halive
  · exact Boundary.integrable_exponential hA htime (criticalExponent-δ)
  · simpa only [exponential, Kernel.exponential, sub_eq_add_neg, neg_one_mul] using
      Boundary.integrable_affine_exp hA htime (criticalExponent*T) (-1) criticalExponent (-(criticalExponent^2*T/2))
  · exact Boundary.integrable_positive_weight hA htime (criticalExponent-δ) δ b

end CriticalFK.P56
