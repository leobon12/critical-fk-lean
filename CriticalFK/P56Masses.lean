import CriticalFK.P56Events
import CriticalFK.P56Moments

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.P56
open S31

theorem supported_mass_integrable {U : Window} {P : Measure (Fld U)} [SFinite P]
    {K : Set ℂ} (hK : IsCompact K) {f : C(ℂ, ℝ)} (hf : tsupport f ⊆ K)
    {N : Fld U → ℂ → ℝ}
    (hN : Integrable (fun p : Fld U × ℂ => N p.1 p.2) (P.prod (volume.restrict K))) :
    AEMeasurable (mass f N) P ∧
      (∀ᵐ h ∂P, Integrable (fun x => f x * N h x) volume) ∧
      Integrable (mass f N) P := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn f.continuous.continuousOn
  have hb : ∀ᵐ p ∂P.prod (volume.restrict K), ‖f p.2‖ ≤ C := by
    have hx := (Measure.quasiMeasurePreserving_snd (μ := P) (ν := volume.restrict K)).ae
      (ae_restrict_mem (μ := (volume : Measure ℂ)) hK.measurableSet)
    filter_upwards [hx] with p hp using hC p.2 hp
  have hi := hN.bdd_mul (f.continuous.measurable.comp measurable_snd).aestronglyMeasurable hb
  have hzero (h : Fld U) (x : ℂ) (hx : x ∉ K) : f x * N h x = 0 := by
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

theorem weight_zero (δ : ℝ) : S31.weight δ 0 = 0 := by
  by_cases hδ : δ = 0 <;> simp [S31.weight, hδ]

theorem integrable_positive_weight {z : ℂ} {r : ℝ} {K : Set ℂ} {t₀ T : ℝ}
    (hA : Admissible z r K t₀) (hT : t₀ ≤ T) (γ δ b : ℝ) :
    Integrable (fun p : Fld (S01.diskWindow z r) × ℂ =>
      exponential γ T p.1 p.2 * weight δ (max 0 (deficit b p.1 p.2 T)))
      ((S01.diskLaw z r).prod (volume.restrict K)) := by
  have hm : Measurable (fun p : Fld (S01.diskWindow z r) × ℂ => circle p.1 p.2 T) := by
    have hf : Measurable (fun p : Fld (S01.diskWindow z r) × ℂ => (p.1,p.2,T)) :=
      measurable_fst.prodMk (measurable_snd.prodMk measurable_const)
    simpa only [Function.comp_def] using (measurable_circle _).comp hf
  have hs : MeasurableSet {p : Fld (S01.diskWindow z r) × ℂ | 0 ≤ deficit b p.1 p.2 T} :=
    measurableSet_le measurable_const (measurable_const.sub hm)
  apply ((integrable_weighted_exponential hA hT γ δ b).indicator hs).congr
  exact ae_of_all _ fun p => by
    by_cases hp : 0 ≤ deficit b p.1 p.2 T
    · simp only [Set.indicator, mem_ofPred_eq, hp, ↓reduceIte, max_eq_right hp]
    · simp only [Set.indicator, mem_ofPred_eq, hp, ↓reduceIte,
        max_eq_left (le_of_not_ge hp), weight_zero, mul_zero]

theorem A3_Masses_of : CriticalFK.S31.A3_Masses := by
  intro z r K t₀ hA b _
  letI := (A1_ExactCovariance_of z r K t₀ hA).1.isProbabilityMeasure
  refine ⟨null_ceiling hA b, ?_⟩
  intro n hn T hT δ _
  refine ⟨fun x hx => circle_events_point hA hn hx, ?_⟩
  intro f hf N hN
  apply supported_mass_integrable hA.2.1 hf.1
  have htime : t₀ ≤ T := hn.trans hT
  obtain ⟨hgood, halive⟩ := circle_events_product (b := b) (T := T) hA hn
  have hweight := integrable_weighted_exponential hA htime (2-δ) δ b
  have hSH := (integrable_exponential hA htime 2).const_mul (Real.sqrt T)
  simp only [mem_insert_iff, mem_singleton_iff] at hN
  rcases hN with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hweight.indicator₀ hgood
  · exact hSH.indicator₀ hgood
  · apply (hweight.indicator₀ (halive.inter hgood.compl)).congr
    exact ae_of_all _ fun p => by
      simp only [badDensity, Set.indicator, mem_inter_iff, mem_compl_iff, mem_ofPred_eq]
  · apply (hSH.indicator₀ (halive.inter hgood.compl)).congr
    exact ae_of_all _ fun p => by
      simp only [badSHDensity, Set.indicator, mem_inter_iff, mem_compl_iff, mem_ofPred_eq]
  · exact hweight.indicator₀ halive
  · exact integrable_exponential hA htime (2-δ)
  · simpa only [exponential, sub_eq_add_neg, neg_one_mul] using
      integrable_affine_exp hA htime (2*T) (-1) 2 (-(2^2*T/2))
  · exact integrable_positive_weight hA htime (2-δ) δ b

end CriticalFK.P56
