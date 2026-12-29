import Mathlib.Probability.Independence.Conditional

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace CriticalFK.P04

/-- Forgetting profiles in a field-only conditional sampler retains the same kernel.
This preliminary result does not require a standard Borel source probability space. -/
lemma sampler_condDistrib_fields {Ω A B C : Type*}
    [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [StandardBorelSpace C] [Nonempty C]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Ω → A) (Z : Ω → B) (S : Ω → C)
    (hF : Measurable F) (hZ : Measurable Z) (hS : Measurable S)
    (q : Kernel A C) [IsMarkovKernel q]
    (hsampler : condDistrib S (fun ω => (F ω, Z ω)) P
      =ᵐ[P.map (fun ω => (F ω, Z ω))] q.prodMkRight B) :
    condDistrib S F P =ᵐ[P.map F] q := by
  have hjoint := (condDistrib_ae_eq_iff_measure_eq_compProd
    (hF.prodMk hZ).aemeasurable hS.aemeasurable (q.prodMkRight B)).1 hsampler
  apply condDistrib_ae_eq_of_measure_eq_compProd hF.aemeasurable hS.aemeasurable
  apply Measure.ext_prod
  intro s t hs ht
  have h := congrArg (fun M : Measure ((A × B) × C) => M ((s ×ˢ univ) ×ˢ t)) hjoint
  rw [Measure.map_apply ((hF.prodMk hZ).prodMk hS) ((hs.prod MeasurableSet.univ).prod ht),
    Measure.compProd_apply_prod (hs.prod MeasurableSet.univ) ht] at h
  simp only [Kernel.prodMkRight_apply] at h
  rw [setLIntegral_map (f := fun a : A × B => q a.1 t)
    (hs.prod MeasurableSet.univ)
    ((Kernel.measurable_coe q ht).comp measurable_fst) (hF.prodMk hZ)] at h
  rw [Measure.map_apply (hF.prodMk hS) (hs.prod ht),
    Measure.compProd_apply_prod hs ht,
    setLIntegral_map hs (Kernel.measurable_coe q ht) hF]
  simpa only [mk_preimage_prod, preimage_univ, inter_univ] using h

/-- U8.7b: conditional independence and the reverse conditional-law identity. -/
theorem sampler_conditional_independence {Ω A B C : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace A]
    [MeasurableSpace B] [StandardBorelSpace B] [Nonempty B]
    [MeasurableSpace C] [StandardBorelSpace C] [Nonempty C]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Ω → A) (Z : Ω → B) (S : Ω → C)
    (hF : Measurable F) (hZ : Measurable Z) (hS : Measurable S)
    (q : Kernel A C) [IsMarkovKernel q]
    (hsampler : condDistrib S (fun ω => (F ω, Z ω)) P
      =ᵐ[P.map (fun ω => (F ω, Z ω))] q.prodMkRight B) :
    S ⟂ᵢ[F, hF; P] Z ∧
      condDistrib Z (fun ω => (F ω, S ω)) P
        =ᵐ[P.map (fun ω => (F ω, S ω))] (condDistrib Z F P).prodMkRight C := by
  have hbase := sampler_condDistrib_fields P F Z S hF hZ hS q hsampler
  have hbase' : ∀ᵐ p ∂P.map (fun ω => (F ω, Z ω)),
      condDistrib S F P p.1 = q p.1 := by
    apply ae_of_ae_map (μ := P.map (fun ω => (F ω, Z ω)))
      (p := fun a => condDistrib S F P a = q a) measurable_fst.aemeasurable
    rw [Measure.map_map measurable_fst (hF.prodMk hZ)]
    exact hbase
  have hind : Z ⟂ᵢ[F, hF; P] S := by
    apply (condIndepFun_iff_condDistrib_prod_ae_eq_prodMkRight hS hZ hF).2
    filter_upwards [hsampler, hbase'] with p hp hb
    exact hp.trans hb.symm
  exact ⟨hind.symm,
    (condIndepFun_iff_condDistrib_prod_ae_eq_prodMkRight hZ hS hF).1 hind.symm⟩

end CriticalFK.P04

#print axioms CriticalFK.P04.sampler_condDistrib_fields
#print axioms CriticalFK.P04.sampler_conditional_independence
