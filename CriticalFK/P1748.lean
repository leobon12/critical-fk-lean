import CriticalFK.P1748Prod
import CriticalFK.P546Plan

/-! P1748: `P546.Gap6`, products of bounds over finitely many disjoint trial annuli, given the two fields (pp. 127, 139-141,
151-153). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1748
open CriticalFK.S15 CriticalFK.I01 CriticalFK.P705 CriticalFK.P546

section Abstract
variable {S E Y : Type} [MeasurableSpace S] [MeasurableSpace E] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]

/-- Products of bounds, from the product rule of the conditional law. -/
theorem bound_products {P : Measure S} [IsFiniteMeasure P] {F : S → E} (hF : Measurable F) {X : S → Y} (hX : Measurable X)
    {ι : Type} (C : Finset ι) {D : ι → Set (E × Y)} (hD : ∀ c, MeasurableSet (D c))
    (hprod : ∀ᵐ e ∂P.map F, condDistrib X F P e {p | ∀ c ∈ C, (e,p) ∈ D c} =
      ∏ c ∈ C, condDistrib X F P e {p | (e,p) ∈ D c})
    {Ψ : ι → E → ℝ≥0∞} (hΨ : ∀ c ∈ C, AEMeasurable (Ψ c) (P.map F))
    (hb : ∀ c ∈ C, ∀ B, MeasurableSet B → P (F ⁻¹' B ∩ {ω | (F ω,X ω) ∈ D c}) ≤ ∫⁻ ω in F ⁻¹' B, Ψ c (F ω) ∂P)
    {B : Set E} (hB : MeasurableSet B) :
    P (F ⁻¹' B ∩ {ω | ∀ c ∈ C, (F ω,X ω) ∈ D c}) ≤ ∫⁻ ω in F ⁻¹' B, ∏ c ∈ C, Ψ c (F ω) ∂P := by
  have move : ∀ {f : E → ℝ≥0∞}, AEMeasurable f (P.map F) → ∀ {B : Set E}, MeasurableSet B →
      ∫⁻ ω in F ⁻¹' B, f (F ω) ∂P = ∫⁻ e in B, f e ∂P.map F := fun {f} hf {B} hB => by
    rw [Measure.restrict_map hF hB, lintegral_map' (by rw [← Measure.restrict_map hF hB]; exact hf.restrict) hF.aemeasurable]
  have hone : ∀ c ∈ C, ∀ᵐ e ∂P.map F, condDistrib X F P e {p | (e,p) ∈ D c} ≤ Ψ c e := fun c hc => by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite
      (P1747.section_measurable (condDistrib X F P) measurable_id (hD c)) fun s hs _ => ?_
    rw [← move (hΨ c hc) hs]
    exact (P1747.prob_section hF hX measurable_id (hD c) hs).symm.trans_le (hb c hc s hs)
  have hA : MeasurableSet {q : E × Y | ∀ c ∈ C, q ∈ D c} := by
    simp only [Set.ofPred_forall]
    exact Finset.measurableSet_biInter C fun c _ => hD c
  rw [move (Finset.aemeasurable_fun_prod C hΨ) hB]
  refine (P1747.prob_section hF hX measurable_id hA hB).trans_le (lintegral_mono_ae (ae_restrict_of_ae ?_))
  filter_upwards [hprod, (Finset.eventually_all C).2 hone] with e h1 h2
  exact h1.trans_le (Finset.prod_le_prod h2)

end Abstract

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- Null sets of the profiles of the companion surface are null for the ordinary profiles. -/
theorem profiles_ae (hK : FieldCompanionExtension) {x : OrdinaryData Ω} (hx : IsOrdinaryExtraction x) {ξ : ℝ} {i : ℤ}
    {y : RawSurfaceData Ω'} (hy : IsSurface .free y) {r : ℕ → ℕ} {w : MarkedTarget → ℝ≥0∞}
    (hl : HasSurfaceLimits y (ordinaryUnits x ξ i r)) (hid : P1747.IsCompanion x ξ i r y w) {p : PassageProfiles → Prop}
    (hp : MeasurableSet {v | p v}) (h : ∀ ω, p (surfacePassage .marks y (ordinaryUnits x ξ i r) ω)) :
    ∀ᵐ ω ∂ordinaryFieldLaw x, p (ordinaryProfiles x ξ i ω.1) := by
  have : IsMarkovKernel fieldCompanionKernel := hK.1
  have : IsProbabilityMeasure x.law := hx.2.1
  have mx := (markedTarget_measurable.comp (hx.2.2.2.1.prodMk hx.2.2.2.2.1)).prodMk (P519.OrdinaryProfilesMeasurable_of Ω x hx ξ i)
  have my := (markedTarget_measurable.comp ((P589.surface_core .free y hy).2.2.1.prodMk hy.1.2.2.1)).prodMk
    (surfacePassage_measurable hl)
  have hp' : MeasurableSet {q : MarkedTarget × PassageProfiles | p q.2} := measurable_snd hp
  have h1 : ∀ᵐ q ∂y.primary.law.map (fun ω => (markedTarget (y.sphere ω) (y.height ω),
      surfacePassage .marks y (ordinaryUnits x ξ i r) ω)), p q.2 :=
    (ae_map_iff my.aemeasurable hp').2 (.of_forall h)
  have h2 := (withDensity_absolutelyContinuous _ fun v : MarkedTarget × PassageProfiles => w v.1).ae_le h1
  rw [← show _ = _ from hid] at h2
  have h3 : ∀ᵐ ω ∂x.law, p (ordinaryProfiles x ξ i ω) := ae_of_ae_map mx.aemeasurable h2
  rw [P513.fieldLaw_eq x hx.2.2.2.1]
  exact Measure.ae_compProd_of_ae_fst _ (P519.OrdinaryProfilesMeasurable_of Ω x hx ξ i hp) h3

theorem products_of (hC : S02.CLE4SphereLaw) (hU : S10.U6_1b) (hcomp : OrdinarySurfaceCompanion) (h87 : I01.P8_7_actual)
    (hP : CompactProducts) : P546.Gap6 := by
  intro ξ _ Ω _ x A hA C _ hd Ψ hΨ hb B hB
  have hx := x.property.1
  have hK := P513.FieldCompanionExtension_of hC hU
  have : IsProbabilityMeasure x.val.law := hx.2.1
  have hfin : IsFiniteMeasure (ordinaryFieldLaw x.val) := P513.fieldLaw_finite _ hx.2.2.2.1
  obtain ⟨Ω', _, y', r, w, -, hy, hw, hid⟩ := hcomp (fun _ => Ω) (fun _ => x.val) ξ (fun _ => 0) fun _ => hx
  obtain ⟨hy1, hT, hl, -⟩ := hy 0
  obtain ⟨-, hs, hid⟩ := hid 0
  set y := y' 0
  have : IsProbabilityMeasure (surfaceLaw .marks y) := (P589.FieldInputMeasurable_of hK .free Ω' y hy1 .marks marks_ne).1
  have hF : Measurable (ordinaryFields x.val) := P519.fields_measurable x.val hx
  have hprof : Measurable fun ω : OrdinaryFieldSample Ω => ordinaryProfiles x.val ξ 0 ω.1 :=
    (P519.OrdinaryProfilesMeasurable_of Ω x.val hx ξ 0).comp measurable_fst
  have hX : Measurable fun ω : OrdinaryFieldSample Ω => readTests (cores C) (ordinaryProfiles x.val ξ 0 ω.1) :=
    (readTests_measurable _).comp hprof
  -- the events of the shells
  let D : GridCode → Set ((PlaneField × S10.AuxiliaryField) × PassageProfiles) :=
    fun c => {q | (trialPair c q.1,coreRead ξ c q.2) ∈ A}
  have hD : ∀ c, MeasurableSet (D c) := fun c =>
    (((trialPair_measurable c).comp measurable_fst).prodMk ((coreRead_measurable ξ c).comp measurable_snd)) hA
  have hread : ∀ᵐ ω ∂ordinaryFieldLaw x.val, ∀ c ∈ C, (P546.shellReading x.val ξ c ω ∈ A ↔
      (ordinaryFields x.val ω,readTests (cores C) (ordinaryProfiles x.val ξ 0 ω.1)) ∈ D c) := by
    refine (Finset.eventually_all C).2 fun c hc => ?_
    have hm : MeasurableSet {v | P1747.shellRead ξ c v = coreRead ξ c v} :=
      measurableSet_eq_fun (readMoved_measurable _ _ _ _) (coreRead_measurable ξ c)
    filter_upwards [profiles_ae hK hx hy1 hl hid hm fun ω => shellRead_core ξ c y _ ω] with ω h
    change _ ↔ (_,coreRead ξ c (readTests (cores C) _)) ∈ A
    rw [P1747.shellReading_eq, coreRead_cores ξ hc, h]
  -- the product rule passes from the surface to the ordinary maps
  obtain ⟨htm, hac⟩ := transfer_offset hK hx hy1 hl hw hid (readTests_measurable (cores C)) (cores_reads hK h87 hy1 hs hT hl C).1
  let k := readKernel y (ordinaryUnits x.val ξ 0 r) (readTests (cores C))
  have hk : IsMarkovKernel k := by change IsMarkovKernel (condDistrib _ _ _); infer_instance
  have hDa : MeasurableSet {q : (PlaneField × S10.AuxiliaryField) × PassageProfiles | ∀ c ∈ C, q ∈ D c} := by
    simp only [Set.ofPred_forall]
    exact Finset.measurableSet_biInter C fun c _ => hD c
  have hsurf : ∀ᵐ F ∂(surfaceLaw .marks y).map (surfaceFields y),
      k F {p | ∀ c ∈ C, (F,p) ∈ D c} = ∏ c ∈ C, k F {p | (F,p) ∈ D c} := by
    refine (ae_map_iff (inputFields_marks_measurable.comp_aemeasurable (fieldInput_aemeasurable hK hy1))
      (measurableSet_eq_fun (P1747.section_measurable k measurable_id hDa)
        (Finset.measurable_fun_prod _ fun c _ => P1747.section_measurable k measurable_id (hD c)))).2 ?_
    filter_upwards [surface_products hK h87 hP hy1 hs hT hl ξ hd] with s h
    exact h (fun c => {p | (trialPair c (surfaceFields y s),p) ∈ A}) fun c => measurable_prodMk_left hA
  have hprod : ∀ᵐ e ∂(ordinaryFieldLaw x.val).map (ordinaryFields x.val),
      condDistrib (fun ω : OrdinaryFieldSample Ω => readTests (cores C) (ordinaryProfiles x.val ξ 0 ω.1)) (ordinaryFields x.val)
        (ordinaryFieldLaw x.val) e {p | ∀ c ∈ C, (e,p) ∈ D c} =
      ∏ c ∈ C, condDistrib (fun ω : OrdinaryFieldSample Ω => readTests (cores C) (ordinaryProfiles x.val ξ 0 ω.1))
        (ordinaryFields x.val) (ordinaryFieldLaw x.val) e {p | (e,p) ∈ D c} := by
    filter_upwards [htm, hac.ae_le hsurf] with F h1 h2
    rw [h1]; exact h2
  refine (measure_mono_ae ?_).trans (bound_products hF hX C hD hprod hΨ (fun c hc B hB =>
    (measure_mono_ae ?_).trans (hb c hc B hB)) hB)
  · filter_upwards [hread] with ω h h1
    exact ⟨h1.1, fun c hc => (h c hc).1 (mem_iInter₂.1 h1.2 c hc)⟩
  · filter_upwards [hread] with ω h h1
    exact ⟨h1.1, (h c hc).2 h1.2⟩

/-- **`P546.Gap6`.** -/
theorem Gap6_of (hC : CriticalFK.S02.CLE4SphereLaw) (hU : CriticalFK.S10.U6_1b)
    (hcomp : CriticalFK.I01.OrdinarySurfaceCompanion) (h87 : CriticalFK.I01.P8_7_actual)
    (h1 : CriticalFK.I01.ChartsFromInput) (h2 : CriticalFK.I01.E7_2_embedded_actual)
    (h3 : CriticalFK.I01.L7_20_readout_actual) (h4 : CriticalFK.I01.SurfaceBlockExtractionExists)
    (h5 : CriticalFK.I01.FiniteChartCompilation) (h6 : CriticalFK.I01.U7_11a) : CriticalFK.P546.Gap6 :=
  products_of hC hU hcomp h87 fun _ _ _ _ _ hx hT hl _ _ hK hd _ hD =>
    P1603.compact_product h1 h2 h3 h4 (fun _ _ x hx => P865.Products.supply_free h5 h6 P553.U7_11a_first_of x hx)
      hx hT hl marks_ne hK hd hD

end CriticalFK.P1748
#print axioms CriticalFK.P1748.Gap6_of
