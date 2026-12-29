import CriticalFK.S14StatementsUnits

/-! P322: the conversion clauses of L7.21 (p. 128): change of the parameter density,
relabeling of the units, exact reference masses. No hypotheses. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace CriticalFK.P322

/-- Relabeling both coordinates of a composition product. -/
theorem map_compProd_equiv {S V S' V' : Type} [MeasurableSpace S] [MeasurableSpace V]
    [MeasurableSpace S'] [MeasurableSpace V'] (m : Measure S) [SFinite m]
    (κ : Kernel S V) [IsSFiniteKernel κ] (e : S ≃ᵐ S') (f : V ≃ᵐ V') :
    (m ⊗ₘ κ).map (fun p => (e p.1, f p.2)) =
      (m.map e) ⊗ₘ ((κ.map f).comap e.symm e.symm.measurable) := by
  have hT : Measurable (fun p : S × V => (e p.1, f p.2)) := by fun_prop
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  have hg' (s : S') : Measurable fun b => g (s, b) := hg.comp measurable_prodMk_left
  rw [lintegral_map hg hT, Measure.lintegral_compProd (f := fun p => g (e p.1, f p.2)) (hg.comp hT),
    Measure.lintegral_compProd hg,
    lintegral_map_equiv]
  refine lintegral_congr fun a => ?_
  rw [Kernel.comap_apply, MeasurableEquiv.symm_apply_apply, Kernel.map_apply _ f.measurable,
    lintegral_map (hg' _) f.measurable]

theorem ParameterDensityConversion_of : CriticalFK.S14.ParameterDensityConversion := by
  intro S V S' V' _ _ _ _ _ _ _ _ P _ e f r hr _ h1
  have hT : Measurable (fun p : S × V => (e p.1, f p.2)) := by fun_prop
  have hP : P.map Prod.fst ⊗ₘ condDistrib Prod.snd Prod.fst P = P := by
    rw [compProd_map_condDistrib measurable_fst.aemeasurable measurable_snd.aemeasurable]
    exact Measure.map_id
  have hm : IsProbabilityMeasure ((P.map Prod.fst).withDensity r) :=
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, h1]⟩
  have hQ : (P.withDensity (fun p => r p.1)).map (fun p => (e p.1, f p.2)) =
      (((P.map Prod.fst).withDensity r).map e) ⊗ₘ
        (((condDistrib Prod.snd Prod.fst P).map f).comap e.symm e.symm.measurable) := by
    rw [← map_compProd_equiv, Measure.withDensity_compProd hr, hP]
  have hκ : IsMarkovKernel ((condDistrib Prod.snd Prod.fst P).map f) :=
    Kernel.IsMarkovKernel.map _ f.measurable
  have hme : IsProbabilityMeasure (((P.map Prod.fst).withDensity r).map e) :=
    (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).2 hm
  have hp : IsProbabilityMeasure
      ((P.withDensity (fun p => r p.1)).map (fun p => (e p.1, f p.2))) := by
    rw [hQ]; infer_instance
  refine ⟨_, hp, rfl, ?_⟩
  have hfst : ((P.withDensity (fun p => r p.1)).map (fun p => (e p.1, f p.2))).map Prod.fst =
      ((P.map Prod.fst).withDensity r).map e := by
    rw [hQ]; exact Measure.fst_compProd _ _
  have key := condDistrib_ae_eq_of_measure_eq_compProd
    (μ := (P.withDensity (fun p => r p.1)).map (fun p => (e p.1, f p.2)))
    (X := Prod.fst) (Y := Prod.snd) measurable_fst.aemeasurable measurable_snd.aemeasurable
    (κ := ((condDistrib Prod.snd Prod.fst P).map f).comap e.symm e.symm.measurable)
    (by rw [hfst, ← hQ]; exact Measure.map_id)
  filter_upwards [key] with s hs
  rw [hs, Kernel.comap_apply, Kernel.map_apply _ f.measurable]

theorem SameRawUnitConversion_of : CriticalFK.S14.SameRawUnitConversion := by
  intro R _ μ coordinates ratio costRatio hc _ _
  refine ⟨?_, fun _ => rfl⟩
  have h : Measurable (S13.convertUnits ratio costRatio) := by
    unfold S13.convertUnits; fun_prop
  exact Measure.map_map h hc

/-- The count weights are finite, and both vanish exactly at the count zero. -/
theorem positiveCountMass_ratio (s s' : ℝ) (n : ℕ) :
    S13.positiveCountMass s' n =
      S13.positiveCountMass s' n / S13.positiveCountMass s n * S13.positiveCountMass s n := by
  by_cases hn : n = 0
  · simp [S13.positiveCountMass, hn]
  · refine (ENNReal.div_mul_cancel ?_ ?_).symm
    · simp [S13.positiveCountMass, hn, Real.exp_pos]
    · simp [S13.positiveCountMass, hn]

theorem RawReferenceUnitDensity_of : CriticalFK.S14.RawReferenceUnitDensity := by
  intro D sweeps chunks p _ P P' _ _ a
  unfold S13.rawReferenceMass
  rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  congr 1 <;> refine Finset.prod_congr rfl fun i _ => ?_ <;>
    rw [← mul_assoc, ← positiveCountMass_ratio]

end CriticalFK.P322
