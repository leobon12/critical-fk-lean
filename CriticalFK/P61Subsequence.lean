import CriticalFK.P61Basic
import CriticalFK.P62Extraction

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P61
open S01 S31 MoT.S03A2
open P62 hiding signed_near disk_family_subsequence disk_probability

lemma disk_integral_aemeasurable {z : ℂ} {r : ℝ} {f : C(ℂ, ℝ)}
    (hf : TestIn (diskWindow z r) f) :
    AEMeasurable (fun h => ∫ x, f x ∂diskChaos z r h) (diskLaw z r) := by
  have hp := (Measure.measurable_lintegral f.continuous.measurable.ennreal_ofReal).comp
    (diskChaos_measurable z r)
  have hn := (Measure.measurable_lintegral f.continuous.measurable.neg.ennreal_ofReal).comp
    (diskChaos_measurable z r)
  apply (hp.ennreal_toReal.sub hn.ennreal_toReal).aemeasurable.congr
  filter_upwards [diskChaos_local z r] with h hh
  exact (integral_eq_lintegral_pos_part_sub_lintegral_neg_part (integrable_test hh hf)).symm

lemma signed_near (hE : E4_NearCritical) {z : ℂ} {r : ℝ} (hr : 0 < r) :
    LocalWeakInProbability (diskLaw z r) (𝓝[<] (2 : ℝ)) (diskWindow z r)
      (fun γ h => normalizedChaos γ h) (diskChaos z r) := by
  intro f hf
  have hp := hE z r hr (tsupport f) hf.1 hf.2 (positive f)
    ⟨positive_tsupport f, positive_nonneg f⟩
  have hn := hE z r hr (tsupport f) hf.1 hf.2 (negative f)
    ⟨negative_tsupport f, negative_nonneg f⟩
  have he : (fun h => (∫ x, positive f x ∂diskChaos z r h) -
      ∫ x, negative f x ∂diskChaos z r h) =ᵐ[diskLaw z r]
      (fun h => ∫ x, f x ∂diskChaos z r h) := by
    filter_upwards [diskChaos_local z r] with h hh
    exact (integral_test_sub hh hf).symm
  refine ⟨fun γ => (measurable_normalized_integral γ hf).aemeasurable,
    disk_integral_aemeasurable hf, ?_⟩
  apply (inMeasure_sub hp.2 hn.2).congr' _ he
  filter_upwards [self_mem_nhdsWithin] with γ hγ
  exact ae_of_all _ fun h => by
    dsimp only
    rw [integral_normalized_of_lt hγ, integral_test_sub (qArea_local γ h) hf]
    ring

/-- A countable collection of disk fields admits one common almost-sure subsequence. -/
theorem disk_family_subsequence (hE : S31.E4_NearCritical)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {ι : Type} [Countable ι] (z : ι → ℂ) (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    (Z : ∀ i, Ω → Fld (diskWindow (z i) (r i)))
    (hZ : ∀ i, Measurable (Z i)) (hLaw : ∀ i, P.map (Z i) = diskLaw (z i) (r i))
    (a : ℕ → ℕ) (ha : StrictMono a) :
    ∃ b : ℕ → ℕ, StrictMono b ∧ ∀ᵐ ω ∂P, ∀ i,
      ChaosSequenceLimit (a ∘ b) (Z i ω) (diskChaos (z i) (r i) (Z i ω)) := by
  choose F hFc hFt hF using fun i => QLE.Xa.exists_family (diskWindow (z i) (r i)).isOpen
  letI (i : ι) : Countable (F i) := (hFc i).to_subtype
  let J := Σ i, F i
  let f : J → ℕ → Ω → ℝ := fun j n ω =>
    ∫ x, j.2.val x ∂normalizedChaos (nearParameter (a n)) (Z j.1 ω)
  let g : J → Ω → ℝ := fun j ω => ∫ x, j.2.val x ∂diskChaos (z j.1) (r j.1) (Z j.1 ω)
  have hfg : ∀ j, TendstoInMeasure P (f j) atTop (g j) := by
    intro j
    have ht := hFt j.1 j.2.val j.2.property
    have H := (signed_near hE (hr j.1) ⟨j.2.val, ht.1⟩ ⟨ht.2.1, ht.2.2⟩).2.2
    have HH := H.comp (nearParameter_tendsto.comp ha.tendsto_atTop)
    rw [← hLaw j.1] at HH
    exact inMeasure_pullback (f := fun n h => ∫ x, j.2.val x ∂normalizedChaos
      (nearParameter (a n)) h)
      (g := fun h => ∫ x, j.2.val x ∂diskChaos (z j.1) (r j.1) h)
      (hZ j.1).aemeasurable HH
  obtain ⟨b, hb, hconv⟩ := LQGMetric.DFGPS.T12.exists_subseq_ae_tendsto_all hfg
  have hloc : ∀ i, ∀ᵐ ω ∂P, LocalMeasure (diskWindow (z i) (r i))
      (diskChaos (z i) (r i) (Z i ω)) := by
    intro i
    apply ae_of_ae_map (μ := P) (p := fun h => LocalMeasure (diskWindow (z i) (r i))
      (diskChaos (z i) (r i) h)) (hZ i).aemeasurable
    rw [hLaw i]
    exact diskChaos_local (z i) (r i)
  refine ⟨b, hb, ?_⟩
  filter_upwards [hconv, ae_all_iff.2 hloc] with ω hω hl i
  apply (chaos_vg_iff _ _ _).2
  apply hF i _ _ (normalized_locFin _ _) (hl i).1
    (fun K hKU hK => (hl i).2 K hK hKU)
  intro φ hφ
  exact hω ⟨i, ⟨φ, hφ⟩⟩


end CriticalFK.P61
