import CriticalFK.P474NullContinuous

/-! A measurable version of a geometry includes its continuity flags. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Classical
namespace CriticalFK.P474
open S05

theorem measurable_geometry {X : Type} [MeasurableSpace X] {G : X → Geometry}
    (hf : Measurable fun x => (G x).full)
    (ht : Measurable fun x => (G x).trunk)
    (hd : Measurable fun x => (G x).driver)
    (hw : Measurable fun x => (G x).force)
    (hk : Measurable fun x => (G x).clock)
    (hc : Measurable fun x => (G x).complete)
    (he : Measurable fun x => (G x).excursion)
    (hflags : Measurable fun x =>
      (decide (Continuous (G x).full), decide (Continuous (G x).trunk),
        decide (Continuous (G x).driver), decide (Continuous (G x).force))) :
    Measurable G :=
  measurable_comap_iff.2 (hf.prodMk (ht.prodMk (hd.prodMk (hw.prodMk
    (hk.prodMk (hc.prodMk (he.prodMk hflags)))))))

theorem geometry_aemeasurable_flags {X : Type} [MeasurableSpace X]
    {G : X → Geometry} {μ : Measure X}
    (hf : Measurable fun x => (G x).full)
    (ht : Measurable fun x => (G x).trunk)
    (hd : Measurable fun x => (G x).driver)
    (hw : Measurable fun x => (G x).force)
    (hk : Measurable fun x => (G x).clock)
    (hc : Measurable fun x => (G x).complete)
    (he : Measurable fun x => (G x).excursion)
    (hflags : AEMeasurable (fun x =>
      (decide (Continuous (G x).full), decide (Continuous (G x).trunk),
        decide (Continuous (G x).driver), decide (Continuous (G x).force))) μ) :
    AEMeasurable G μ := by
  obtain ⟨A, hAae, hA, heq⟩ := hflags.ae_eq_mk.exists_measurable_mem
  let V : X → Geometry := fun x => if x ∈ A then G x else emptyGeometry
  have hV : Measurable V := by
    apply measurable_geometry
    · simpa only [V, apply_ite] using Measurable.ite (p := fun x => x ∈ A) hA hf
        (measurable_const (a := emptyGeometry.full))
    · simpa only [V, apply_ite] using Measurable.ite (p := fun x => x ∈ A) hA ht
        (measurable_const (a := emptyGeometry.trunk))
    · simpa only [V, apply_ite] using Measurable.ite (p := fun x => x ∈ A) hA hd
        (measurable_const (a := emptyGeometry.driver))
    · simpa only [V, apply_ite] using Measurable.ite (p := fun x => x ∈ A) hA hw
        (measurable_const (a := emptyGeometry.force))
    · simpa only [V, apply_ite] using Measurable.ite (p := fun x => x ∈ A) hA hk
        (measurable_const (a := emptyGeometry.clock))
    · simpa only [V, apply_ite] using Measurable.ite (p := fun x => x ∈ A) hA hc
        (measurable_const (a := emptyGeometry.complete))
    · simpa only [V, apply_ite] using Measurable.ite (p := fun x => x ∈ A) hA he
        (measurable_const (a := emptyGeometry.excursion))
    · have hm : Measurable fun x => if x ∈ A then hflags.mk _ x
          else (true, true, true, true) :=
        Measurable.ite (p := fun x => x ∈ A) hA hflags.measurable_mk measurable_const
      convert hm using 1
      funext x
      by_cases hx : x ∈ A
      · simpa only [V, hx, ↓reduceIte] using heq x hx
      · simp only [V, hx, ↓reduceIte, emptyGeometry, continuous_const, decide_true]
  refine hV.aemeasurable.congr ?_
  filter_upwards [hAae] with x hx
  exact if_pos hx

theorem geometry_aemeasurable_joint {X : Type} [MeasurableSpace X]
    {G : X → Geometry} (μ : Measure X) [SFinite μ]
    (hf : Measurable (Function.uncurry fun x => (G x).full))
    (ht : Measurable (Function.uncurry fun x => (G x).trunk))
    (hd : Measurable (Function.uncurry fun x => (G x).driver))
    (hw : Measurable (Function.uncurry fun x => (G x).force))
    (hk : Measurable fun x => (G x).clock)
    (hc : Measurable fun x => (G x).complete)
    (he : Measurable fun x => (G x).excursion) :
    AEMeasurable G μ := by
  apply geometry_aemeasurable_flags
      (measurable_pi_iff.2 fun t => hf.comp (measurable_id.prodMk measurable_const))
      (measurable_pi_iff.2 fun t => ht.comp (measurable_id.prodMk measurable_const))
      (measurable_pi_iff.2 fun t => hd.comp (measurable_id.prodMk measurable_const))
      (measurable_pi_iff.2 fun t => hw.comp (measurable_id.prodMk measurable_const)) hk hc he
  exact (continuityFlag_aemeasurable μ hf).prodMk ((continuityFlag_aemeasurable μ ht).prodMk
    ((continuityFlag_aemeasurable μ hd).prodMk (continuityFlag_aemeasurable μ hw)))

end CriticalFK.P474
