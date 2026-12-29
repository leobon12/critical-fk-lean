import CriticalFK.P1833Neutral

/-! P1833: the surface with fresh marks is a surface of the same kind (`fresh_surface`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P1833
open I01 P1704 P1637

variable {Ω : Type} [MeasurableSpace Ω]

section surface
variable {κ : SurfaceKind} {x : RawSurfaceData Ω} {T : Measure ST1.Sphere → ℝ → ST1.Sphere}

/-- The new finite marks converge to the new marks of the sphere. -/
theorem fresh_spatial (hC : S02.CLE4SphereLaw) (h9 : S08.P5_9) (hx : IsSurface κ x)
    (hT : ∀ (A : Type) [MeasurableSpace A] (ρ : A → Measure ST1.Sphere), Measurable ρ →
      (∀ a, IsProbabilityMeasure (ρ a)) → Measurable fun p : A × ℝ => T (ρ p.1) p.2)
    (hl : ∀ ρ : Measure ST1.Sphere, IsProbabilityMeasure ρ → unif.map (T ρ) = ρ)
    (hlim : ∀ᵐ ω ∂x.primary.law, ∀ ρ : ℕ → Measure ST1.Sphere, (∀ j, IsProbabilityMeasure (ρ j)) →
      S09.FiniteWeakly ρ ((x.sphere ω).1.1.1.2 : Measure ST1.Sphere) →
        ∀ᵐ u ∂unif, Tendsto (fun j => T (ρ j) u) atTop (𝓝 (T ((x.sphere ω).1.1.1.2 : Measure ST1.Sphere) u))) :
    ∀ᵐ s ∂x.primary.law.prod cube, (fresh x T).SpatialComparison s := by
  obtain ⟨hp,hs,hc,hac,hsp⟩ := P703.surface_basic hx
  have hf := P704.finite_measurable hx
  have hμ : Measurable fun ω => ((x.sphere ω).1.1.1.2 : Measure ST1.Sphere) :=
    P49.state_area_measurable.comp (by fun_prop : Measurable fun ω => (x.sphere ω).1.1.1)
  let ν := x.primary.law.prod cube
  have hfst : MeasurePreserving Prod.fst ν x.primary.law := measurePreserving_fst
  have hgood : ∀ᵐ ω ∂x.primary.law, P705.GoodMarked (x.sphere ω) :=
    ae_of_ae_map hs.aemeasurable (hac.ae_le (P705.good_marked hC h9))
  have hconv : ∀ᵐ s ∂ν, ∀ i : Fin 3, Tendsto (fun j => T (placed x.primary j s.1) (s.2 i)) atTop
      (𝓝 (T ((x.sphere s.1).1.1.1.2 : Measure ST1.Sphere) (s.2 i))) := by
    refine ae_all_iff.2 fun i => ?_
    have hms : MeasurableSet {s : Ω × (Fin 3 → ℝ) | Tendsto (fun j => T (placed x.primary j s.1) (s.2 i)) atTop
        (𝓝 (T ((x.sphere s.1).1.1.1.2 : Measure ST1.Sphere) (s.2 i)))} :=
      measurableSet_tendsto_fun (fun j => points_measurable hT (placed_measurable hf hc j) (placed_prob _ j) i)
        (points_measurable hT hμ (fun ω => (x.sphere ω).1.1.1.2.2) i)
    refine (Measure.ae_prod_iff_ae_ae hms).2 ?_
    filter_upwards [hlim, hsp] with ω h1 h2
    exact (measurePreserving_eval (fun _ : Fin 3 => unif) i).quasiMeasurePreserving.ae (h1 _ (placed_prob _ · ω) h2.2.2.1)
  have hinj : ∀ᵐ s ∂ν, ∀ j, Function.Injective (points x.primary T j s) := by
    refine ae_all_iff.2 fun j => ?_
    refine (Measure.ae_prod_iff_ae_ae (points_meas hT hf hc j injective_measurable)).2 ?_
    exact Eventually.of_forall fun ω => (stage_law hT hl j ω).2
  filter_upwards [hconv, hinj, hfst.quasiMeasurePreserving.ae hsp, hfst.quasiMeasurePreserving.ae (flag_ae hx),
    hfst.quasiMeasurePreserving.ae hgood] with s h1 h2 h3 h4 h6
  refine spatial_of (bare_spatial h3 h4 h6) h4 h3.1 fun i => (h1 i).congr fun j => ?_
  have h5 : (newMarks (x.primary.finite j s.1) (points x.primary T j s)).val i =
      (x.primary.placement s.1 j).symm (T (placed x.primary j s.1) (s.2 i)) := by
    rw [newMarks_val _ (h2 j) i]
    unfold points
    rw [coordinate_eq, Homeomorph.symm_apply_apply]
  exact ((congrArg (x.primary.placement s.1 j) h5).trans ((x.primary.placement s.1 j).apply_symm_apply _)).symm

theorem fresh_core [IsProbabilityMeasure x.primary.law] (h : Core x.primary) : Core (fresh x T).primary := core_remarked (up_core _ h)

theorem fresh_mosaics [IsProbabilityMeasure x.primary.law] (h : HasMosaicLimits x.primary) : HasMosaicLimits (fresh x T).primary :=
  mosaics_remarked (up_mosaics _ h)

/-- **The surface with fresh marks is a surface of the same kind**, when its input law still has the exploration (K13). -/
theorem fresh_surface (hC : S02.CLE4SphereLaw) (h9 : S08.P5_9) (hx : IsSurface κ x)
    (hT : ∀ (A : Type) [MeasurableSpace A] (ρ : A → Measure ST1.Sphere), Measurable ρ →
      (∀ a, IsProbabilityMeasure (ρ a)) → Measurable fun p : A × ℝ => T (ρ p.1) p.2)
    (hl : ∀ ρ : Measure ST1.Sphere, IsProbabilityMeasure ρ → unif.map (T ρ) = ρ)
    (hlim : ∀ᵐ ω ∂x.primary.law, ∀ ρ : ℕ → Measure ST1.Sphere, (∀ j, IsProbabilityMeasure (ρ j)) →
      S09.FiniteWeakly ρ ((x.sphere ω).1.1.1.2 : Measure ST1.Sphere) →
        ∀ᵐ u ∂unif, Tendsto (fun j => T (ρ j) u) atTop (𝓝 (T ((x.sphere ω).1.1.1.2 : Measure ST1.Sphere) u))) :
    P589.KindClause κ (inputLaw (fresh x T)) → IsSurface κ (fresh x T) := by
  intro hE
  have hsp := fresh_spatial hC h9 hx hT hl hlim
  have hsph := fresh_sphere hx hT
  have hneu := fresh_neutral hx hT hl
  have hf := P704.finite_measurable hx
  obtain ⟨hp,-,hc,-,-⟩ := P703.surface_basic hx
  have hh : Measurable (fresh x T).height := (P704.height_measurable hx).comp measurable_fst
  have hch := charts_measurable hT hf hc
  cases κ with
  | free =>
    have hx' := hx
    obtain ⟨⟨⟨⟨h1,h2,h3⟩,h4⟩,-,-,h5,h6,-⟩,-⟩ := hx'
    refine ⟨⟨⟨⟨h1,fun j => ⟨(h2 j).1,finite_measurable hT hf hc j,
      law_stays hT hl hf hc j (fun g hg => pair_redraw _ hg) (h2 j).2.2⟩,fresh_core h3⟩,fresh_mosaics h4⟩,hsph,hh,?_,?_,hsp⟩,hch,hneu,hE⟩
    · refine (fresh_pair_law hx hT hl).le.absolutelyContinuous.trans ?_
      exact (bind_ac h5 pairDraw).trans pair_redrawn.le.absolutelyContinuous
    · refine Measure.AbsolutelyContinuous.trans ?_ (fresh_pair_law hx hT hl).symm.le.absolutelyContinuous
      exact pair_redrawn.symm.le.absolutelyContinuous.trans (bind_ac h6 pairDraw)
  | unit n =>
    have hx' := hx
    obtain ⟨⟨h1,h1',h2,h3⟩,h4,-,-,h0,h5,h6,-⟩ := hx'
    refine ⟨⟨h1,h1',fun j => ⟨finite_measurable hT hf hc j,
      law_stays hT hl hf hc j (fun g hg => exact_redraw _ _ hg) (h2 j).2⟩,fresh_core h3⟩,fresh_mosaics h4,hsph,hh,
      Measure.quasiMeasurePreserving_fst.ae h0,?_,?_,hsp,hch,hneu,hE⟩
    · refine (fresh_sphere_law hx hT hl).le.absolutelyContinuous.trans ?_
      exact (bind_ac h5 sphereDraw).trans blue_redraw.le.absolutelyContinuous
    · refine Measure.AbsolutelyContinuous.trans ?_ (fresh_sphere_law hx hT hl).symm.le.absolutelyContinuous
      exact blue_redraw.symm.le.absolutelyContinuous.trans (bind_ac h6 sphereDraw)

end surface

end CriticalFK.P1833
#print axioms CriticalFK.P1833.fresh_surface
