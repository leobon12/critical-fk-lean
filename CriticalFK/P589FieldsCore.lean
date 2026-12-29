import CriticalFK.P589Surface
import CriticalFK.I01StatementsActualFields
import CriticalFK.I01StatementsFieldKernels
import CriticalFK.P46ChartReads
import CriticalFK.P203FieldCoordinates

/-! Kernel and field-readout assembly for P589. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P589
open I01

theorem bind_pair_eq_compProd {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) [SFinite μ] (K : Kernel A B) [IsSFiniteKernel K] :
    μ.bind (fun a => (K a).map (Prod.mk a)) = μ ⊗ₘ K := by
  let κ := (Kernel.deterministic (id : A → A) measurable_id) ×ₖ K
  have he : (fun a => (K a).map (Prod.mk a)) = κ := by
    funext a
    simp only [κ, Kernel.prod_apply, Kernel.deterministic_apply, id_eq,
      Measure.dirac_prod]
  have hm : Measurable (fun a => (K a).map (Prod.mk a)) := he ▸ κ.measurable
  ext s hs
  rw [Measure.bind_apply hs hm.aemeasurable, Measure.compProd_apply hs]
  exact lintegral_congr fun a => Measure.map_apply measurable_prodMk_left hs

theorem plainSurfaceLaw_properties
    (hf : I01.FieldCompanionExtension)
    (hg : ∀ g, Measurable (gaugeTarget g))
    {Ω : Type} [MeasurableSpace Ω] (κ : SurfaceKind)
    (x : RawSurfaceData Ω) (hx : IsSurface κ x) (g : ReadChart) :
    IsProbabilityMeasure (plainSurfaceLaw g x) ∧
      (plainSurfaceLaw g x).map Prod.fst = x.primary.law := by
  have := (surface_core κ x hx).1
  have : IsMarkovKernel fieldCompanionKernel := hf.1
  have ht : Measurable (fun ω => gaugeTarget g (x.sphere ω).1) :=
    (hg g).comp (surface_core κ x hx).2.2.1.fst
  let K := fieldCompanionKernel.comap (fun ω => gaugeTarget g (x.sphere ω).1) ht
  have he : plainSurfaceLaw g x = x.primary.law ⊗ₘ K := bind_pair_eq_compProd _ K
  rw [he]
  exact ⟨inferInstance, Measure.fst_compProd _ _⟩

theorem inputFields_measurable (hg : ∀ g, Measurable (gaugeTarget g)) (g : ReadChart) :
    Measurable (inputFields g) := by
  have hs : Measurable (fun v : FieldInput => v.1.2.1.1.1) := by fun_prop
  have hh : Measurable (fun v : FieldInput => v.1.2.1.2) := by fun_prop
  have hstate : Measurable (fun v : FieldInput =>
      (gaugeTarget g v.1.2.1.1.1).1.1) :=
    continuous_fst.measurable.comp (((hg g).comp hs).fst)
  exact (Lib.N25_2.measurable_shiftMap.comp
    (((P11.measurable_localField 2).comp hstate).prodMk hh)).prodMk
    measurable_snd.fst

theorem localFields_measurable (U : Window) : Measurable (S16.localFields U) :=
  ((Lib.N25_2.measurable_restrictField le_top).comp measurable_fst).prodMk
    ((P203.measurable_localField U).comp measurable_snd)

theorem localPair_standardBorel (U : Window) : StandardBorelSpace (S15.LocalPair U) := by
  have : StandardBorelSpace (Fld U) := LQGMetric.standardBorelSpace_distOn _
  have : StandardBorelSpace (S10.LocalAuxiliaryField U) := by
    by_cases hU : (points U).Nonempty
    · exact P203.local_auxiliary_standardBorel U hU
    · have hpoints : points U = ∅ := Set.not_nonempty_iff_eq_empty.mp hU
      have : Subsingleton (Fld U) := by
        refine ⟨fun F G => ?_⟩
        ext φ
        have hφ : φ = 0 := by
          ext z
          exact image_eq_zero_of_notMem_tsupport fun hz => by
            have hzU : z ∈ points U := φ.tsupport_subset hz
            simpa [hpoints] using hzU
        simp [hφ]
      have : Subsingleton (S10.LocalAuxiliaryField U) :=
        inferInstanceAs (Subsingleton (Quot _))
      infer_instance
  infer_instance

end CriticalFK.P589
