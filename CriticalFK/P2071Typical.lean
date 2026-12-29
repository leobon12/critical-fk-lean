import CriticalFK.P1654
import CriticalFK.P1867
import CriticalFK.P1473

/-! P2071: what is used of a typical point (sample, marks) of a surface, and that almost every point is typical. The limits of the cells of a
mosaic are stated mark by mark; as countably many distances read them, they hold almost everywhere for the product. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2071
open I01 P1654 P1382 P1652 P564

variable {Ω : Type} [MeasurableSpace Ω]

/-- If the distances from the test points converge, the sets converge to their upper limit. -/
theorem limit_of_dists {A : ℕ → Set ST1.Sphere} (h : ∀ q, ∃ l, Tendsto (fun j => setDist (P1654.pt q) (A j)) atTop (𝓝 l)) :
    SpatialSetLimit A (spatialUpperLimit A) := by
  have key : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ j ≥ N, ∀ k ≥ N, Close ε (A j) (A k) := fun ε hε => by
    obtain ⟨M, η, hη, hM⟩ := exists_tests hε
    choose l hl using h
    have h1 : ∀ᶠ j in atTop, ∀ n < M, |setDist (P1654.pt n) (A j) - l n| < η / 2 :=
      (eventually_all_finite (finite_Iio M)).2 fun n _ => by
        have := Metric.tendsto_nhds.1 (hl n) (η / 2) (by positivity)
        simpa only [Real.dist_eq] using this
    obtain ⟨N, hN⟩ := eventually_atTop.1 h1
    refine ⟨N, fun j hj k hk => hM _ _ fun n hn => ?_⟩
    have a := abs_lt.1 (hN j hj n hn)
    have b := abs_lt.1 (hN k hk n hn)
    exact abs_lt.2 ⟨by linarith [a.1, b.2], by linarith [a.2, b.1]⟩
  intro ε hε
  obtain ⟨N, hN⟩ := key (ε / 2) (by positivity)
  filter_upwards [eventually_ge_atTop N] with j hj
  constructor
  · -- a point of A j has partners in all later sets
    intro y hy
    choose w hw using fun k : ℕ => (hN j hj (max k N) (le_max_right _ _)).1 y hy
    have hJ : Tendsto (fun k => max k N) (Ultrafilter.of (atTop : Filter ℕ)) atTop :=
      (tendsto_atTop_mono (fun k => le_max_left k N) tendsto_id).mono_left (Ultrafilter.of_le _)
    obtain ⟨u, hu, hwu⟩ := P1824.limit_point (A := A) hJ (w := w) (.of_forall fun k => (hw k).1)
    refine ⟨u, hu, lt_of_le_of_lt ?_ (half_lt_self hε)⟩
    exact le_of_tendsto (tendsto_const_nhds.dist hwu) (.of_forall fun k => (hw k).2.le)
  · intro u hu
    obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.1 (mem_iInter.1 hu N) (ε / 2) (by positivity)
    obtain ⟨k, hk, hy⟩ := mem_iUnion₂.1 hy
    obtain ⟨w, hw, h2⟩ := (hN j hj k hk).2 y hy
    exact ⟨w, hw, by linarith [dist_triangle w y u, dist_comm u y]⟩

theorem admissible_ev {κ : SurfaceKind} {x : RawSurfaceData Ω} (hx : IsSurface κ x) (h : ℕ) :
    MeasurableSet {z : Ω × MosaicMarks | eventuallyAdmissible x.primary z.1 h z.2} := by
  have m1 : ∀ j, Measurable fun z : Ω × MosaicMarks => partOf (rawStage x j z.1) := fun j =>
    measurable_partOf.comp ((P1382.stage_measurable hx j).comp measurable_fst)
  have e : {z : Ω × MosaicMarks | eventuallyAdmissible x.primary z.1 h z.2} =
      ⋃ N : ℕ, ⋂ j : ℕ, ⋂ (_ : N ≤ j), {z | finiteMosaicAdmissible (x.primary.finite j z.1) (x.primary.scale j) h z.2} := by
    ext z
    simp only [eventuallyAdmissible, mem_ofPred_eq, eventually_atTop, mem_iUnion, mem_iInter]
  rw [e]
  refine .iUnion fun N => .iInter fun j => .iInter fun _ => ?_
  exact measurableSet_setOfPred.2 ((P1115.admissible_measurable (x.primary.scale j) h).comp ((m1 j).fst.prodMk measurable_snd))

/-- **The cells of all mosaics converge at almost every point.** -/
theorem limits_ae {κ : SurfaceKind} {x : RawSurfaceData Ω} (hx : IsSurface κ x) :
    ∀ᵐ z ∂x.primary.law.prod mosaicMarkLaw, ∀ h, eventuallyAdmissible x.primary z.1 h z.2 → ∀ i < (mosaicRequests h).length,
      SpatialSetLimit (fun j => retainedCell x.primary j z.1 h z.2 i) (spatialUpperLimit fun j => retainedCell x.primary j z.1 h z.2 i) := by
  have hP : IsProbabilityMeasure x.primary.law := (P589.surface_core κ x hx).1
  have key : ∀ (h i q : ℕ), i < (mosaicRequests h).length → ∀ᵐ z ∂x.primary.law.prod mosaicMarkLaw, eventuallyAdmissible x.primary z.1 h z.2 →
      ∃ l, Tendsto (fun j => setDist (P1654.pt q) (retainedCell x.primary j z.1 h z.2 i)) atTop (𝓝 l) := fun h i q hi => by
    have m1 : ∀ j, Measurable fun z : Ω × MosaicMarks => setDist (P1654.pt q) (retainedCell x.primary j z.1 h z.2 i) := fun j => by
      have h1 := (raw_measurable (x.primary.scale j) h i (.cell q)).comp
        ((measurable_partOf.comp ((P1382.stage_measurable hx j).comp measurable_fst)).prodMk (measurable_snd (α := Ω) (β := MosaicMarks)))
      convert h1 using 2 with z
      simp only [Function.comp_apply, raw, placed_cell]
    have m2 : MeasurableSet {z : Ω × MosaicMarks | eventuallyAdmissible x.primary z.1 h z.2 →
        ∃ l, Tendsto (fun j => setDist (P1654.pt q) (retainedCell x.primary j z.1 h z.2 i)) atTop (𝓝 l)} :=
      (admissible_ev hx h).himp (measurableSet_exists_tendsto m1)
    refine (Measure.ae_prod_iff_ae_ae m2).2 ?_
    filter_upwards [surface_limits hx h] with ω h1
    filter_upwards [h1] with m h2 ha
    exact ⟨_, setDist_tendsto (h2 ha i hi).1 _⟩
  filter_upwards [ae_all_iff.2 fun h => ae_all_iff.2 fun i => ae_all_iff.2 fun q => ae_all_iff.2 fun hi => key h i q hi] with z hz h ha i hi
  exact limit_of_dists fun q => hz h i q hi ha

/-- What is used of a point. -/
structure Typical (y : RawSurfaceData Ω) (z : Ω × MosaicMarks) : Prop where
  sample : P1824.Sample y z.1
  side : ∀ e, P1822.Node (y.primary.limit z.1).tree e → ∃ U, IsOpen U ∧ P1822.limitCell y z.1 e = closure U
  quiet : P1160.Quiet (y.primary.limit z.1) z.2
  covers : ∀ c, P1824.Real y c z → ∀ᶠ j in atTop, P1824.Covers c (y.primary.finite j z.1) (y.primary.scale j) z.2
  seen : P1867.Seen y.primary z.1
  fit : P1819.Fit y.primary z.1 z.2
  limits : ∀ h, eventuallyAdmissible y.primary z.1 h z.2 → ∀ i < (mosaicRequests h).length,
    SpatialSetLimit (fun j => retainedCell y.primary j z.1 h z.2 i) (spatialUpperLimit fun j => retainedCell y.primary j z.1 h z.2 i)

theorem typical_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hC : CriticalFK.S02.T1_1) (h9 : CriticalFK.S08.P5_9)
    {κ : SurfaceKind} {y : RawSurfaceData Ω} (hy : IsSurface κ y) : ∀ᵐ z ∂y.primary.law.prod mosaicMarkLaw, Typical y z := by
  have := (P589.surface_core κ y hy).1
  have := P599.Cut.markLaw_sfinite
  have up : ∀ {q : Ω → Prop}, (∀ᵐ ω ∂y.primary.law, q ω) → ∀ᵐ z ∂y.primary.law.prod mosaicMarkLaw, q z.1 :=
    fun h => Measure.quasiMeasurePreserving_fst.ae h
  filter_upwards [up (P1824.sample_ae h1 h3 hC h9 hy), up (P1473.sound_ae h1 h3 hC h9 hy),
    P1160.quiet_ae (P1819.tree_measurable hy) ((P1692.base_ae (P1621.kind_of_surface hy) h1 h3).mono fun ω h => h.2),
    ae_all_iff.2 fun c => P1473.late_covers h1 h3 κ Ω y hy c, P1867.good_ae h1 h3 (P599.marked_of_surface κ y hy), limits_ae hy]
    with z a1 a2 a3 a4 a5 a6
  exact ⟨a1, P1473.cell_side a2, a3, a4, a5.1, a5.2.1, a6⟩

end CriticalFK.P2071
#print axioms CriticalFK.P2071.typical_ae
