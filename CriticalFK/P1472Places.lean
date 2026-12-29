import CriticalFK.P1823Plan
import CriticalFK.P599Plan
import CriticalFK.P1602Frame

/-! P1472: from the shape of a part, read from tree and marks, to the places of its limit, read from the marked input. The limit in the chart
`marks` is `P1823.shapeSet` (`P1823.limits_ae`); the change of the chart is undone with a Borel function (`backRead`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P1472
open I01 P1823 P701
open P591 (placesOf gaugeRead gaugeRead_eq gaugeRead_measurable ballUnion_open exists_ballUnion)

/-- One Borel function of tree and marks gives the shape of the part (b,k,s,t), for all surfaces of the kind κ. -/
def SharedShape (κ : SurfaceKind) (c : FiniteChartCode) (b : Fin c.blocks) (k : ℕ) (s t : ℚ) : Prop :=
  ∃ g : S12.PrimaryInput × MosaicMarks → Shape, Measurable g ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface κ x →
      ∀ᵐ z ∂allChartMeasure x.primary c,
        Follows x.primary z.1 (fun j => refinedCell c b (x.primary.finite j z.1) (x.primary.scale j) z.2 (.inr (k,s,t)))
          (g ((x.primary.limit z.1).tree,z.2))

/-! Undoing the change of the chart. -/

def backRead (g : ReadChart) (v : S09.SphereSample × (ℕ → Bool)) : ℕ → Bool := fun i =>
  decide (∃ l : ℕ, gaugeRead g (v.1,placesOf (ballUnion i)ᶜ) l = false ∧ v.2 l = true)

theorem backRead_measurable (g : ReadChart) : Measurable (backRead g) := by
  refine measurable_pi_iff.2 fun i => measurable_to_bool ?_
  have h (l : ℕ) : Measurable fun v : S09.SphereSample × (ℕ → Bool) => gaugeRead g (v.1,placesOf (ballUnion i)ᶜ) l :=
    (measurable_pi_apply l).comp ((gaugeRead_measurable g).comp (measurable_fst.prodMk measurable_const))
  have e : (fun v => backRead g v i) ⁻¹' {true} = ⋃ l : ℕ, ({v | gaugeRead g (v.1,placesOf (ballUnion i)ᶜ) l = false} ∩
      {v : S09.SphereSample × (ℕ → Bool) | v.2 l = true}) := by
    ext v; simp [backRead]
  rw [e]
  exact .iUnion fun l => (measurableSet_eq_fun (h l) measurable_const).inter
    (measurableSet_eq_fun ((measurable_pi_apply l).comp measurable_snd) measurable_const)

theorem backRead_eq (g : ReadChart) (s : S09.SphereSample) (A : Set ST1.Sphere) :
    backRead g (s,placesOf (gaugeMap g s '' A)) = placesOf A := by
  funext i
  simp only [backRead, ← gaugeRead_eq]
  simp only [placesOf, decide_eq_true_eq, decide_eq_false_iff_not]
  refine decide_eq_decide.2 ⟨?_, ?_⟩
  · rintro ⟨l, h1, _, ⟨z, hz, rfl⟩, hl⟩
    refine ⟨z, hz, by_contra fun hi => h1 ⟨_, mem_image_of_mem _ hi, hl⟩⟩
  · rintro ⟨z, hz, hi⟩
    obtain ⟨l, hl, hl'⟩ := exists_ballUnion (isCompact_singleton (x := gaugeMap g s z))
      ((gaugeMap g s).isOpenMap _ (ballUnion_open i)) (singleton_subset_iff.2 (mem_image_of_mem _ hi))
    refine ⟨l, ?_, _, mem_image_of_mem _ hz, hl rfl⟩
    rintro ⟨_, ⟨w, hw, rfl⟩, hwl⟩
    obtain ⟨u, hu, e⟩ := hl' hwl
    exact hw ((gaugeMap g s).injective e ▸ hu)

/-! The view of the marked input. -/

/-- Marked sphere in the chart `marks`, height and tree, from the input. -/
def inputView (v : SurfaceInput) : TreeView := ((viewOf .marks v).1,v.1)

theorem inputView_measurable : Measurable inputView := (P1602.viewOf_measurable .marks).fst.prodMk measurable_fst

theorem shapeSet_view {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω) (ω : Ω) (q : Shape) :
    shapeSet (treeView x ω) q = shapeSet (inputView (surfaceInput x ω)) q := rfl

/-- **Shapes give places.** -/
theorem places_of_shape (hC : CriticalFK.S02.CLE4SphereLaw) (h1 : CriticalFK.P1823.Gap1) (h2 : CriticalFK.P1823.Gap2)
    (h6 : CriticalFK.P1823.Gap6) (h7 : CriticalFK.P1823.Gap7) {κ : SurfaceKind} {c : FiniteChartCode} {b : Fin c.blocks} {k : ℕ} {s t : ℚ}
    (h : SharedShape κ c b k s t) : P599.SharedPlaces κ c fun x P m => refinedCell c b x P m (.inr (k,s,t)) := by
  obtain ⟨g, hg, H⟩ := h
  let W : SurfaceInput × MosaicMarks → ℕ → Bool := fun v =>
    backRead .marks (v.1.2.1.1.1,placesOf (shapeSet (inputView v.1) (g (P599.treeMarks v))))
  refine ⟨W, ?_, fun Ω _ x hx => ?_⟩
  · exact (backRead_measurable .marks).comp (P599.inputSphere_measurable.prodMk (places_measurable.comp
      ((inputView_measurable.comp measurable_fst).prodMk (hg.comp P599.treeMarks_measurable))))
  · have := P599.Cut.markLaw_sfinite
    filter_upwards [H Ω x hx, (P1621.charts_ac x c).ae_le (Measure.quasiMeasurePreserving_fst.ae (limits_ae hC h1 h2 h6 h7 hx))] with z e1 e2
    have e3 := e2 _ _ e1
    rw [P591.gaugePlacement_image, shapeSet_view] at e3
    have e4 := backRead_eq .marks (x.sphere z.1).1 (spatialUpperLimit fun j => x.primary.placement z.1 j ''
      refinedCell c b (x.primary.finite j z.1) (x.primary.scale j) z.2 (.inr (k,s,t)))
    rw [e3] at e4
    exact e4.symm

end CriticalFK.P1472
#print axioms CriticalFK.P1472.places_of_shape
