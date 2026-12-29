import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Probability.Kernel.Representation
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-! P465, measure theory. (1) A map which is determined pointwise, on a set of full measure, by a Borel map `Y` is
`Y`-measurable up to null sets (Lusin separation). (2) Selection: if the events of `X` are up to null sets events of `L`, there
is a Borel map `σ` with `X (σ (L ω)) = X ω`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace CriticalFK.P465

/-- A measurable part of full measure of an almost sure event. -/
theorem exists_core {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : Ω → Prop} (h : ∀ᵐ ω ∂P, p ω) :
    ∃ G, MeasurableSet G ∧ (∀ᵐ ω ∂P, ω ∈ G) ∧ ∀ ω ∈ G, p ω := by
  refine ⟨(toMeasurable P {ω | ¬ p ω})ᶜ, (measurableSet_toMeasurable _ _).compl, ?_, fun ω hω => ?_⟩
  · rw [ae_iff]
    simp only [mem_compl_iff, not_not, ofPred_mem_eq]
    rw [measure_toMeasurable]; exact h
  · by_contra hn; exact hω (subset_toMeasurable _ _ hn)

/-- **Separation.** -/
theorem determined {Ω E F : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace E]
    [StandardBorelSpace E] {P : Measure Ω} {Y : Ω → E} (hY : Measurable Y) {X : Ω → F} {p : Ω → Prop}
    (h : ∀ᵐ ω ∂P, p ω) (hd : ∀ ω ω', p ω → p ω' → Y ω = Y ω' → X ω = X ω') {B : Set F}
    (hB : MeasurableSet (X ⁻¹' B)) : ∃ C, MeasurableSet C ∧ ∀ᵐ ω ∂P, X ω ∈ B ↔ Y ω ∈ C := by
  let _ := upgradeStandardBorel E
  obtain ⟨G, hG, hGae, hGp⟩ := exists_core h
  have h1 : AnalyticSet (Y '' (G ∩ X ⁻¹' B)) := (hG.inter hB).analyticSet_image hY
  have h2 : AnalyticSet (Y '' (G ∩ (X ⁻¹' B)ᶜ)) := (hG.inter hB.compl).analyticSet_image hY
  obtain ⟨C, hC1, hC2, hC⟩ := h1.measurablySeparable h2 (by
    rw [disjoint_left]
    rintro _ ⟨ω, hω, rfl⟩ ⟨ω', hω', e⟩
    refine hω'.2 ?_
    show X ω' ∈ B
    rw [hd ω' ω (hGp _ hω'.1) (hGp _ hω.1) e]; exact hω.2)
  refine ⟨C, hC, ?_⟩
  filter_upwards [hGae] with ω hω
  constructor
  · intro hx; exact hC1 ⟨ω, ⟨hω, hx⟩, rfl⟩
  · intro hy
    by_contra hx
    exact disjoint_left.1 hC2 ⟨ω, ⟨hω, hx⟩, rfl⟩ hy

/-- **Selection.** `X` has values in a standard Borel space, its events are events of `L` up to null sets, and `R` is determined by `X`
on a set of full measure. -/
theorem selection {Ω E F S : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] [MeasurableSpace E]
    [StandardBorelSpace E] [MeasurableSpace S] {P : Measure Ω} [IsProbabilityMeasure P] {L : Ω → S}
    (hL : Measurable L) {X : Ω → E} (hX : Measurable X)
    (hXL : ∀ B : Set E, MeasurableSet B → ∃ C : Set S, MeasurableSet C ∧ ∀ᵐ ω ∂P, X ω ∈ B ↔ L ω ∈ C)
    {R : Ω → F} {p : Ω → Prop} (h : ∀ᵐ ω ∂P, p ω) (hd : ∀ ω ω', p ω → p ω' → X ω = X ω' → R ω = R ω') :
    ∃ σ : S → Ω, Measurable σ ∧ ∀ᵐ ω ∂P, R ω = R (σ (L ω)) := by
  obtain ⟨G, hG, hGae, hGp⟩ := exists_core h
  obtain ⟨e, he⟩ := exists_measurableEmbedding_real E
  set κ := condDistrib (id : Ω → Ω) L P with hκ
  obtain ⟨f, hf, hfκ⟩ : ∃ f : S × unitInterval → Ω, Measurable f ∧ ∀ a, volume.map (fun u => f (a, u)) = κ a := by
    obtain ⟨g, h1, h2⟩ := Kernel.exists_measurable_map_eq_unitInterval κ
    exact ⟨Function.uncurry g, h1, h2⟩
  -- the joint law of `(L, new point)` is the one of `(L, id)`
  have hj : P.map (fun ω => (L ω, ω)) = (P.map L) ⊗ₘ κ :=
    (compProd_map_condDistrib (X := L) (Y := (id : Ω → Ω)) hL.aemeasurable aemeasurable_id).symm
  have hPL : IsProbabilityMeasure (P.map L) := (Measure.isProbabilityMeasure_map_iff hL.aemeasurable).2 inferInstance
  have key : ∀ T : Set (S × Ω), MeasurableSet T → (∀ᵐ ω ∂P, (L ω, ω) ∈ T) →
      ∀ᵐ q ∂P.prod (volume : Measure unitInterval), (L q.1, f (L q.1, q.2)) ∈ T := by
    intro T hT h1
    have h2 : ∀ᵐ x ∂(P.map L) ⊗ₘ κ, x ∈ T := by
      rw [← hj]
      exact (ae_map_iff (hL.prodMk measurable_id).aemeasurable hT).2 h1
    have h3 := (Measure.ae_compProd_iff (p := fun x => x ∈ T) hT).1 h2
    have h4 := ae_of_ae_map hL.aemeasurable h3
    have hm : Measurable fun q : Ω × unitInterval => (L q.1, f (L q.1, q.2)) :=
      (hL.comp measurable_fst).prodMk (hf.comp ((hL.comp measurable_fst).prodMk measurable_snd))
    refine (Measure.ae_prod_iff_ae_ae (p := fun q => (L q.1, f (L q.1, q.2)) ∈ T) (hm hT)).2 ?_
    filter_upwards [h4] with ω h5
    have h6 : κ (L ω) = (volume : Measure unitInterval).map (fun u => f (L ω, u)) := (hfκ (L ω)).symm
    rw [h6] at h5
    exact ae_of_ae_map (hf.comp measurable_prodMk_left).aemeasurable h5
  -- `X` is a function of `L`
  have hq : ∀ r : ℚ, ∃ C : Set S, MeasurableSet C ∧ ∀ᵐ ω ∂P, e (X ω) < r ↔ L ω ∈ C := fun r =>
    hXL (e ⁻¹' Iio (r : ℝ)) (he.measurable measurableSet_Iio)
  choose C hC hCX using hq
  have h7 : ∀ᵐ q ∂P.prod (volume : Measure unitInterval),
      f (L q.1, q.2) ∈ G ∧ ∀ r : ℚ, e (X (f (L q.1, q.2))) < r ↔ L q.1 ∈ C r := by
    refine (key (Prod.snd ⁻¹' G) (measurable_snd hG) hGae).and (ae_all_iff.2 fun r => ?_)
    refine key {x | e (X x.2) < r ↔ x.1 ∈ C r} ?_ (hCX r)
    exact ((he.measurable.comp (hX.comp measurable_snd)) measurableSet_Iio).iff (measurable_fst (hC r))
  have h8 : ∀ᵐ q ∂P.prod (volume : Measure unitInterval), q.1 ∈ G ∧ ∀ r : ℚ, e (X q.1) < r ↔ L q.1 ∈ C r :=
    Measure.quasiMeasurePreserving_fst.ae (p := fun ω => ω ∈ G ∧ ∀ r : ℚ, e (X ω) < r ↔ L ω ∈ C r)
      (hGae.and (ae_all_iff.2 hCX))
  have h9 : ∀ᵐ q ∂P.prod (volume : Measure unitInterval), R q.1 = R (f (L q.1, q.2)) := by
    filter_upwards [h7, h8] with q a b
    refine hd _ _ (hGp _ b.1) (hGp _ a.1) (he.injective ?_)
    refine le_antisymm ?_ ?_
    · refine le_of_forall_gt fun x hx => ?_
      obtain ⟨r, h1, h2⟩ := exists_rat_btwn hx
      exact ((b.2 r).2 ((a.2 r).1 h1)).trans h2
    · refine le_of_forall_gt fun x hx => ?_
      obtain ⟨r, h1, h2⟩ := exists_rat_btwn hx
      exact ((a.2 r).2 ((b.2 r).1 h1)).trans h2
  have h10 : ∀ᵐ u ∂(volume : Measure unitInterval), ∀ᵐ ω ∂P, R ω = R (f (L ω, u)) := by
    have := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap (μ := (volume : Measure unitInterval)) (ν := P)
      |>.quasiMeasurePreserving.ae h9)
    exact this
  obtain ⟨u, hu⟩ := h10.exists
  exact ⟨fun l => f (l, u), hf.comp measurable_prodMk_right, hu⟩

end CriticalFK.P465
