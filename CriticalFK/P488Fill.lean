import CriticalFK.P488Pieces
import CriticalFK.P488Recon

/-! P488: the disk with a hole, filled with an independent disk of the right perimeter, has the right law. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal BigOperators Classical unitInterval
namespace CriticalFK.P488
open S48

section General
variable {A B C D : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
  (α : Measure A) (β : Measure B) (γ : Measure C) (δ : Measure D) [SFinite α] [SFinite β] [SFinite γ] [SFinite δ]

lemma swap_right : MeasurePreserving (fun z : (B × C) × D => ((z.1.1, z.2), z.1.2)) ((β.prod γ).prod δ) ((β.prod δ).prod γ) := by
  have a1 := measurePreserving_prodAssoc β γ δ
  have a2 := (MeasurePreserving.id β).prod (Measure.measurePreserving_swap (μ := γ) (ν := δ))
  have a3 := (measurePreserving_prodAssoc β δ γ).symm
  exact a3.comp (a2.comp a1)

lemma rearr : MeasurePreserving (fun x : (A × (B × C)) × D => ((x.1.1, (x.1.2.1, x.2)), x.1.2.2))
    ((α.prod (β.prod γ)).prod δ) ((α.prod (β.prod δ)).prod γ) := by
  have a1 := measurePreserving_prodAssoc α (β.prod γ) δ
  have a2 := (MeasurePreserving.id α).prod (swap_right β γ δ)
  have a3 := (measurePreserving_prodAssoc α (β.prod δ) γ).symm
  exact a3.comp (a2.comp a1)

/-- Mixtures of images of one law are images of a product. -/
lemma bind_map_eq {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] (μ : Measure X) (ν : Measure Y)
    [SFinite μ] [SFinite ν] {Θ : X → Y → Z} (h : Measurable (Function.uncurry Θ)) :
    (μ.bind fun x => ν.map (Θ x)) = (μ.prod ν).map (Function.uncurry Θ) := by
  have hx : ∀ x, Measurable (Θ x) := fun x => h.comp measurable_prodMk_left
  have hm : Measurable fun x => ν.map (Θ x) := by
    refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
    have e : (fun x => ν.map (Θ x) S) = fun x => ν (Prod.mk x ⁻¹' (Function.uncurry Θ ⁻¹' S)) := by
      funext x; rw [Measure.map_apply (hx x) hS]; rfl
    rw [e]; exact measurable_measure_prodMk_left (h hS)
  ext S hS
  rw [Measure.bind_apply hS hm.aemeasurable, Measure.map_apply h hS, Measure.prod_apply (h hS)]
  exact lintegral_congr fun x => by rw [Measure.map_apply (hx x) hS]; rfl

end General

/-- Pieces with the right laws given the word have the law of the record. -/
lemma rec_of_seeds {Z : Type} [MeasurableSpace Z] {ζ : Measure Z} [IsProbabilityMeasure ζ] {α : Measure State}
    [IsProbabilityMeasure α] {k : ℕ} (hα : α.map Prod.fst = wordLaw k) {G : State → Z → ℕ → FDisk}
    (hG : Measurable (Function.uncurry G)) (h : ∀ᵐ y ∂α, MeasurePreserving (G y) ζ (Measure.infinitePi (pl y.1))) :
    MeasurePreserving (fun x : State × Z => (x.1.1, G x.1 x.2)) (α.prod ζ) (recLaw k) := by
  have hm : Measurable fun x : State × Z => (x.1.1, G x.1 x.2) := measurable_fst.fst.prodMk hG
  refine ⟨hm, ?_⟩
  ext S hS
  rw [Measure.map_apply hm hS, Measure.prod_apply (hm hS), recLaw,
    Measure.bind_apply hS (kernel_measurable _).aemeasurable, ← hα]
  have hk : Measurable fun q : Word => ((Measure.infinitePi (pl q)).map fun f => (q, f)) S :=
    (Measure.measurable_coe hS).comp (kernel_measurable fun q => (Measure.infinitePi (pl q)).map fun f => (q, f))
  rw [lintegral_map hk measurable_fst]
  refine lintegral_congr_ae ?_
  filter_upwards [h] with y hy
  have hm2 : Measurable fun f : ℕ → FDisk => (y.1, f) := by fun_prop
  rw [Measure.map_apply hm2 hS, ← hy.map_eq, Measure.map_apply hy.measurable (hm2 hS)]
  rfl

variable {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω} {s : ℕ → State → ℕ} {pick : S07.CornerPath → Option ℕ}
  {H : ℕ → Ω → I → FDisk} {S : Word → ℕ → I → FDisk} {R : Word × (ℕ → FDisk) → I → FDisk}

/-- The disk at one level, the hole filled with `C`. -/
def fillAt (s : ℕ → State → ℕ) (pick : S07.CornerPath → Option ℕ) (H : ℕ → Ω → I → FDisk) (S : Word → ℕ → I → FDisk)
    (R : Word × (ℕ → FDisk) → I → FDisk) (x : State × (Seeds Ω × I)) (C : FDisk) : FDisk :=
  R (x.1.1, put (hole s pick x.1) (pieces H S s x.1 x.2.1) C) x.2.2

lemma measurable_fillAt (hs : ∀ m, Measurable (s m)) (hp : Measurable pick) (hH : ∀ p, Measurable (Function.uncurry (H p)))
    (hS : ∀ q i, Measurable (S q i)) (hR : Measurable (Function.uncurry R)) :
    Measurable (Function.uncurry (fillAt s pick H S R)) := by
  have h1 : Measurable fun x : (State × (Seeds Ω × I)) × FDisk =>
      put (hole s pick x.1.1) (pieces H S s x.1.1 x.1.2.1) x.2 :=
    measurable_put.comp (((measurable_hole hs hp).comp measurable_fst.fst).prodMk
      (((measurable_pieces hs hH hS).comp (measurable_fst.fst.prodMk measurable_fst.snd.fst)).prodMk measurable_snd))
  exact hR.comp ((measurable_fst.fst.fst.prodMk h1).prodMk measurable_fst.snd.snd)

variable (hT : IsDiskTree T) (hs : ∀ m, Measurable (s m)) (hp : Measurable pick) (hH : ∀ p, Measurable (Function.uncurry (H p)))
  (hH' : ∀ p, (T.law.prod volume).map (Function.uncurry (H p)) = finiteLaw p) (hS : ∀ q i, Measurable (S q i))
  (hS' : ∀ q i, (volume : Measure I).map (S q i) = pl q i) {α : Measure State} [IsProbabilityMeasure α] {k : ℕ}
  (hα : α.map Prod.fst = wordLaw k) (hc : ∀ᵐ y ∂α, Critical y.1)
include hT hs hH hH' hS hS' hα hc

/-- Word, pieces and noise before the hole is filled. -/
theorem open_law : MeasurePreserving (fun x : State × (Seeds Ω × I) => ((x.1.1, pieces H S s x.1 x.2.1), x.2.2))
    (α.prod ((seedsLaw T).prod volume)) ((recLaw k).prod volume) := by
  have := hT.1
  have : IsProbabilityMeasure (seedsLaw T) := by unfold seedsLaw; infer_instance
  have h1 := rec_of_seeds (ζ := seedsLaw T) hα (measurable_pieces hs hH hS)
    (hc.mono fun y hy => pieces_law hT hH hH' hS hS' hy)
  have hRP : SFinite (recLaw k) := by rw [← h1.map_eq]; infer_instance
  exact (h1.prod (MeasurePreserving.id (volume : Measure I))).comp
    (measurePreserving_prodAssoc α (seedsLaw T) (volume : Measure I)).symm

include hp in
theorem fill_law (hR : Measurable (Function.uncurry R))
    (hR' : ((recLaw k).prod (volume : Measure I)).map (Function.uncurry R) = finiteLaw k) :
    ((α.prod ((seedsLaw T).prod volume)).bind fun x => (finiteLaw (perim s pick x.1)).map (fillAt s pick H S R x)) =
      finiteLaw k := by
  have := hT.1
  have : IsProbabilityMeasure (seedsLaw T) := by unfold seedsLaw; infer_instance
  -- the filling as a function of a uniform number
  choose c hc1 hc2 using fun p => exists_sampler (finiteLaw p)
  have hcm : Measurable fun x : ℕ × I => c x.1 x.2 := measurable_from_prod_countable_right fun p => hc1 p
  have hfm := measurable_fillAt (Ω := Ω) hs hp hH hS hR
  let Θ : State × (Seeds Ω × I) → I → FDisk := fun x u => fillAt s pick H S R x (c (perim s pick x.1) u)
  have hc' : Measurable fun x : (State × (Seeds Ω × I)) × I => c (perim s pick x.1.1) x.2 :=
    hcm.comp (((measurable_perim hs hp).comp measurable_fst.fst).prodMk measurable_snd)
  have hΘ : Measurable (Function.uncurry Θ) := hfm.comp (measurable_fst.prodMk hc')
  have e1 : (fun x : State × (Seeds Ω × I) => (finiteLaw (perim s pick x.1)).map (fillAt s pick H S R x)) =
      fun x => (volume : Measure I).map (Θ x) := by
    funext x
    have hx : Measurable (fillAt s pick H S R x) := hfm.comp measurable_prodMk_left
    rw [← hc2 (perim s pick x.1), Measure.map_map hx (hc1 _)]
    rfl
  rw [e1, bind_map_eq _ _ hΘ]
  let G : State → Seeds Ω × I → ℕ → FDisk := fun y z => put (hole s pick y) (pieces H S s y z.1) (c (perim s pick y) z.2)
  have hG : Measurable (Function.uncurry G) :=
    measurable_put.comp (((measurable_hole hs hp).comp measurable_fst).prodMk
      (((measurable_pieces hs hH hS).comp (measurable_fst.prodMk measurable_snd.fst)).prodMk
        (hcm.comp (((measurable_perim hs hp).comp measurable_fst).prodMk measurable_snd.snd))))
  have h1 := rec_of_seeds (ζ := (seedsLaw T).prod (volume : Measure I)) hα hG (hc.mono fun y hy =>
    (hole_law (s := s) (pick := pick) hT hH hH' hS hS' hy).comp ((MeasurePreserving.id (seedsLaw T)).prod ⟨hc1 _, hc2 _⟩))
  have hRP : SFinite (recLaw k) := by rw [← h1.map_eq]; infer_instance
  have h2 := (h1.prod (MeasurePreserving.id (volume : Measure I))).comp
    (rearr α (seedsLaw T) (volume : Measure I) (volume : Measure I))
  rw [← hR', ← h2.map_eq, Measure.map_map hR h2.measurable]
  rfl

end CriticalFK.P488
#print axioms CriticalFK.P488.fill_law
