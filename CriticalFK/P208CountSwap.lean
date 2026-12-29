import CriticalFK.P208CountOrder

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter LQGMetric
open IGBlueprint hiding Wall
namespace CriticalFK.P208
open S10 P202

/-- An almost measurable source observation remains almost measurable
after an arbitrary sigma-finite count has been appended. -/
theorem aemeasurable_compProd_fst {X Y Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {μ : Measure X} [SFinite μ] (K : Kernel X Y) [IsSFiniteKernel K]
    {f : X → Z} (hf : AEMeasurable f μ) :
    AEMeasurable (fun x : X × Y => f x.1) (μ.compProd K) :=
  ⟨fun x => hf.mk f x.1, hf.measurable_mk.comp measurable_fst,
    ae_compProd_fst_of_ae K hf.ae_eq_mk⟩

/-- Factorization also descends through an almost measurable observation.
Its measurable version is chosen under the original source measure. -/
theorem aemeasurable_descend_ae_sfinite {X Y Z : Type}
    [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y]
    [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    {μ : Measure X} [SFinite μ] {r : X → Y} (hr : AEMeasurable r μ)
    {f : Y → Z} (hf : AEMeasurable (f ∘ r) μ) :
    AEMeasurable f (μ.map r) := by
  rw [Measure.map_congr hr.ae_eq_mk]
  apply aemeasurable_descend_sfinite hr.measurable_mk
  exact hf.congr (hr.ae_eq_mk.mono fun x hx => congrArg f hx)

theorem ae_map_ae_sfinite {X Y : Type}
    [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y]
    {μ : Measure X} [SFinite μ] {r : X → Y} (hr : AEMeasurable r μ)
    {P : Y → Prop} (hP : ∀ᵐ x ∂μ, P (r x)) : ∀ᵐ y ∂μ.map r, P y := by
  rw [Measure.map_congr hr.ae_eq_mk]
  apply ae_map_sfinite hr.measurable_mk
  filter_upwards [hP, hr.ae_eq_mk] with x hx he
  rwa [← he]

/-- A finite expected count allows the finite-part modification to be
removed under the original source law. -/
theorem finitePart_ae_eq {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] (K : Kernel X Y) [IsSFiniteKernel K]
    [IsFiniteMeasure (μ.compProd K)] :
    ∀ᵐ x ∂μ, finitePart K x = K x := by
  have hmass : ∀ᵐ x ∂μ, K x univ < ⊤ := by
    apply ae_lt_top (K.measurable_coe .univ)
    have he : (∫⁻ x, K x univ ∂μ) = (μ.compProd K) univ := by
      rw [Measure.compProd_apply .univ]
      rfl
    rw [he]
    exact measure_ne_top _ _
  exact hmass.mono fun x hx => finitePart_eq K hx

/-- The lifted two-count law uses the original intensities on both
coordinates whenever the two shape windows have finite expected count. -/
theorem counted_jl_eq_full (hb : S10.U6_1b) (p q : Bool)
    {E F : Set Wall} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (hfin : cam p (Prod.snd ⁻¹' E) < ⊤)
    (hfin' : cam q (Prod.snd ⁻¹' F) < ⊤) :
    (jl p E).compProd ((realLiftCount q hF).comap Prod.snd measurable_snd) =
      ((auxiliaryLaw.compProd ((loopIntensity p).restrict hE)).compProd
        (((loopIntensity q).restrict hF).comap Prod.fst measurable_fst)).map
          (fun x => ((x.1.2, liftAtWall x.1.1 x.1.2), x.2)) := by
  let : IsSFiniteKernel (loopIntensity p) := (hb p).2.2.2.1.1
  let : IsSFiniteKernel (loopIntensity q) := (hb q).2.2.2.1.1
  let := intensity_window_finite hb q hF hfin'
  rw [counted_jl_eq_map hb p q hE hF hfin]
  congr 1
  exact Measure.compProd_congr (ae_compProd_fst_of_ae _
    (finitePart_ae_eq auxiliaryLaw ((loopIntensity q).restrict hF)))

/-- Both Palm normalizations are legitimate under the same two-count
experiment. This assertion precedes every event involving penetration. -/
theorem two_count_lifts_good (hb : S10.U6_1b) (p q : Bool)
    {E F : Set Wall} (hE : MeasurableSet E) (hF : MeasurableSet F) :
    let M := (auxiliaryLaw.compProd ((loopIntensity p).restrict hE)).compProd
      (((loopIntensity q).restrict hF).comap Prod.fst measurable_fst)
    (AEMeasurable (fun x => liftAtWall x.1.1 x.1.2) M ∧
      AEMeasurable (fun x => liftAtWall x.1.1 x.2) M) ∧
    ∀ᵐ x ∂M,
      (x.1.2.Valid ∧ LiftAtWall x.1.1 x.1.2 (liftAtWall x.1.1 x.1.2)) ∧
      (x.2.Valid ∧ LiftAtWall x.1.1 x.2 (liftAtWall x.1.1 x.2)) := by
  let : IsSFiniteKernel (loopIntensity p) := (hb p).2.2.2.1.1
  let : IsSFiniteKernel (loopIntensity q) := (hb q).2.2.2.1.1
  let M := (auxiliaryLaw.compProd ((loopIntensity p).restrict hE)).compProd
    (((loopIntensity q).restrict hF).comap Prod.fst measurable_fst)
  let N := (auxiliaryLaw.compProd ((loopIntensity q).restrict hF)).compProd
    (((loopIntensity p).restrict hE).comap Prod.fst measurable_fst)
  have hp : AEMeasurable (fun x => liftAtWall x.1 x.2)
      (auxiliaryLaw.compProd ((loopIntensity p).restrict hE)) := by
    rw [compProd_restrict_right]
    exact (loop_intensity_lift_aem hb p).restrict
  have hq : AEMeasurable (fun x => liftAtWall x.1 x.2)
      (auxiliaryLaw.compProd ((loopIntensity q).restrict hF)) := by
    rw [compProd_restrict_right]
    exact (loop_intensity_lift_aem hb q).restrict
  have hpm := aemeasurable_compProd_fst
    (((loopIntensity q).restrict hF).comap Prod.fst measurable_fst) hp
  have hqm := aemeasurable_compProd_fst
    (((loopIntensity p).restrict hE).comap Prod.fst measurable_fst) hq
  have hs : M.map (fun x => ((x.1.1, x.2), x.1.2)) = N :=
    count_order_swap auxiliaryLaw ((loopIntensity p).restrict hE)
      ((loopIntensity q).restrict hF)
  dsimp only [N] at hs
  rw [← hs] at hqm
  have hq' := hqm.comp_measurable (show Measurable
    (fun x : (AuxiliaryField × Wall) × Wall => ((x.1.1, x.2), x.1.2)) by fun_prop)
  refine ⟨⟨hpm, hq'⟩, ?_⟩
  have hpv : ∀ᵐ x ∂auxiliaryLaw.compProd ((loopIntensity p).restrict hE),
      x.2.Valid ∧ LiftAtWall x.1 x.2 (liftAtWall x.1 x.2) := by
    rw [compProd_restrict_right]
    exact ae_restrict_of_ae (ae_loop_intensity_valid hb p)
  have hqv : ∀ᵐ x ∂auxiliaryLaw.compProd ((loopIntensity q).restrict hF),
      x.2.Valid ∧ LiftAtWall x.1 x.2 (liftAtWall x.1 x.2) := by
    rw [compProd_restrict_right]
    exact ae_restrict_of_ae (ae_loop_intensity_valid hb q)
  have hpn := ae_compProd_fst_of_ae
    (((loopIntensity q).restrict hF).comap Prod.fst measurable_fst) hpv
  have hqn := ae_compProd_fst_of_ae
    (((loopIntensity p).restrict hE).comap Prod.fst measurable_fst) hqv
  rw [← hs] at hqn
  exact hpn.and (ae_of_ae_map (by fun_prop) hqn)

/-- Reverse the count order and normalize at the newly distinguished
wall. The retained plane field is the actual Palm lift, not its class. -/
def reverseLift (x : (Wall × PlaneField) × Wall) : (Wall × PlaneField) × Wall :=
  ((x.2, liftAtWall (reduceField commonPeriod x.1.2) x.2), x.1.1)

theorem counted_jl_good (hb : S10.U6_1b) (p q : Bool)
    {E F : Set Wall} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (hfin : cam p (Prod.snd ⁻¹' E) < ⊤)
    (hfin' : cam q (Prod.snd ⁻¹' F) < ⊤) :
    ∀ᵐ x ∂(jl p E).compProd ((realLiftCount q hF).comap Prod.snd measurable_snd),
      x.1.1.Valid ∧ x.2.Valid ∧
      x.1.2 = liftAtWall (reduceField commonPeriod x.1.2) x.1.1 ∧
      LiftAtWall (reduceField commonPeriod x.1.2) x.1.1 x.1.2 ∧
      LiftAtWall (reduceField commonPeriod x.1.2) x.2
        (liftAtWall (reduceField commonPeriod x.1.2) x.2) := by
  let := P206.auxiliary_standardBorel
  let := P206.wall_standardBorel
  let : StandardBorelSpace PlaneField := standardBorelSpace_distOn _
  let : IsSFiniteKernel (loopIntensity p) := (hb p).2.2.2.1.1
  let : IsSFiniteKernel (loopIntensity q) := (hb q).2.2.2.1.1
  obtain ⟨hm, hv⟩ := two_count_lifts_good hb p q hE hF
  rw [counted_jl_eq_full hb p q hE hF hfin hfin']
  apply ae_map_ae_sfinite
    ((measurable_fst.snd.aemeasurable.prodMk hm.1).prodMk measurable_snd.aemeasurable)
  filter_upwards [hv] with x hx
  rw [hx.1.2.1]
  exact ⟨hx.1.1, hx.2.1, rfl, hx.1.2, hx.2.2⟩

theorem counted_jl_reverse (hb : S10.U6_1b) (p q : Bool)
    {E F : Set Wall} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (hfin : cam p (Prod.snd ⁻¹' E) < ⊤)
    (hfin' : cam q (Prod.snd ⁻¹' F) < ⊤) :
    let M := (jl p E).compProd ((realLiftCount q hF).comap Prod.snd measurable_snd)
    AEMeasurable reverseLift M ∧
    M.map reverseLift =
      (jl q F).compProd ((realLiftCount p hE).comap Prod.snd measurable_snd) := by
  let := P206.auxiliary_standardBorel
  let := P206.wall_standardBorel
  let : StandardBorelSpace PlaneField := standardBorelSpace_distOn _
  let : Nonempty PlaneField := ⟨0⟩
  let : IsSFiniteKernel (loopIntensity p) := (hb p).2.2.2.1.1
  let : IsSFiniteKernel (loopIntensity q) := (hb q).2.2.2.1.1
  let R := (auxiliaryLaw.compProd ((loopIntensity p).restrict hE)).compProd
    (((loopIntensity q).restrict hF).comap Prod.fst measurable_fst)
  let f : (AuxiliaryField × Wall) × Wall → (Wall × PlaneField) × Wall :=
    fun x => ((x.1.2, liftAtWall x.1.1 x.1.2), x.2)
  let g : (AuxiliaryField × Wall) × Wall → (Wall × PlaneField) × Wall :=
    fun x => ((x.2, liftAtWall x.1.1 x.2), x.1.2)
  obtain ⟨hm, hv⟩ := two_count_lifts_good hb p q hE hF
  have hf : AEMeasurable f R :=
    (measurable_fst.snd.aemeasurable.prodMk hm.1).prodMk measurable_snd.aemeasurable
  have hg : AEMeasurable g R :=
    (measurable_snd.aemeasurable.prodMk hm.2).prodMk measurable_fst.snd.aemeasurable
  have he : ∀ᵐ x ∂ R, g x = reverseLift (f x) := by
    filter_upwards [hv] with x hx
    dsimp only [g, f, reverseLift]
    rw [hx.1.2.1]
  have hgf : AEMeasurable (reverseLift ∘ f) R := hg.congr he
  have hr := aemeasurable_descend_ae_sfinite hf hgf
  dsimp only
  rw [counted_jl_eq_full hb p q hE hF hfin hfin']
  refine ⟨hr, ?_⟩
  rw [AEMeasurable.map_map_of_aemeasurable hr hf]
  change R.map (fun x => reverseLift (f x)) = _
  rw [← Measure.map_congr he]
  have hswap := count_order_swap auxiliaryLaw ((loopIntensity p).restrict hE)
    ((loopIntensity q).restrict hF)
  have hrev := (two_count_lifts_good hb q p hF hE).1.1
  have hmap := (measurable_fst.snd.aemeasurable.prodMk hrev).prodMk
    measurable_snd.aemeasurable
  rw [← hswap] at hmap
  rw [counted_jl_eq_full hb q p hF hE hfin' hfin, ← hswap]
  rw [AEMeasurable.map_map_of_aemeasurable hmap
    (show AEMeasurable
      (fun x : (AuxiliaryField × Wall) × Wall => ((x.1.1, x.2), x.1.2)) R from
      (by fun_prop : Measurable _).aemeasurable)]
  rfl

end CriticalFK.P208
