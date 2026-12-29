import CriticalFK.P1382Build
import CriticalFK.P1382Tail
import CriticalFK.P1382Use
import CriticalFK.P542Restrict
import CriticalFK.P1599Input

/-! P1382: the repaired recoupling (`UnitRecoupling`, `FreeRecoupling`) from eight independent gaps. `P703.Gap1` itself is
not provable as stated; it is not a conclusion here. The coupling is proved (`exists_follows`);
the gaps say that one clause of an extraction passes to every recoupling which follows suitable events. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1382
open I01

abbrev Clause := ∀ (Ω : Type) [MeasurableSpace Ω], RawSurfaceData Ω → Prop

/-- For every surface there is a list of events such that the clause holds for each recoupling which follows them. -/
def Transfers (C : Clause) : Prop :=
  ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface κ x →
    P542.Settled x.primary → ∃ e : Events Ω, e.Valid x ∧
      ∀ (Ω' : Type) [MeasurableSpace Ω'] (y : RawSurfaceData Ω') (r : ℕ → ℕ), Follows x e y r → C Ω' y

theorem Transfers.and {C D : Clause} (hC : Transfers C) (hD : Transfers D) :
    Transfers fun Ω _ y => C Ω y ∧ D Ω y := by
  intro κ Ω _ x hx hs
  obtain ⟨e, he, h1⟩ := hC κ Ω x hx hs
  obtain ⟨f, hf, h2⟩ := hD κ Ω x hx hs
  exact ⟨e.join f, he.join hf, fun Ω' _ y r h => ⟨h1 Ω' y r h.left, h2 Ω' y r h.right⟩⟩

/-- "All pieces of a request are valid" and "the mosaic is admissible" are eventually constant, for surfaces of both kinds.
This is `P548.SurfacesSettle`, which follows from `P548.Gap1` and `P548.Gap2` by `P548.surfacesSettle_of`: it is NOT a new
task, put that theorem here when those two are proved. Without it the clauses of Gap5 and Gap6 say nothing about a sample
where validity oscillates, and a recoupling could turn such samples into valid ones. -/
def Gap1 : Prop :=
  ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface κ x → P542.Settled x.primary

/-- Labels and joint cylinder laws. `PrimaryLabels`: use `tailEvents` with the preimages of a countable basis under
`finitePrimarySource`, `finitePrimaryTarget`, `finitePrimary` at the scale of stage i, then `tail_transfer`, `ae_limit` and
`tendsto_transfer`; the clause on v reads the limit only. `L7_2_joint_repaired`: measurability of `finiteRead`, `finiteTree`
for y through `finite_law`; for the convergence of the cylinder laws put `primarySurvival x.primary k` into the limit
events (stage event `univ`) and use the law of `Z j` with the error 2^(-j) in `Follows`. Measurability of the finite readers:
P564Joint.finitePrimary_measurable, P551Finite, P538NeutralContract. -/
def Gap2 : Prop := Transfers fun _ _ y =>
  S12.L7_2_joint_repaired (primaryExperiment y.primary) ∧ PrimaryLabels y.primary

/-- Exploration moduli and finite requests. All five parts of `ExplorationMesh` and `PrimaryRequests` have the form: for
countably many parameters there are (rational) constants such that from some stage on the stage lies in a set which depends
on the parameters and on the scale of the stage. So take `tailEvents` for all codes of (address, ε, s) or
(address, face, ε, ε', rank, rank', t, η) with rational entries (the clauses are monotone in ε, s, t, η), apply
`tail_transfer`; the parts on lifetimes read the limit and pass by `ae_limit`. The only work is that the sets are Borel in
(map, chart): the map has countably many shapes (P1302Borel.caller_reader, P564FanBorel), and for a fixed shape
"the placed cell is small" is a strict bound on a sup over a compact set, continuous in the chart (`placeOf`). -/
def Gap3 : Prop := Transfers fun _ _ y => ExplorationMesh y.primary ∧ PrimaryRequests y.primary

/-- Cells and the parts of `SpatialComparison` without loops: positive placements, flag mesh, areas, three marks, area
unit. Positivity is asked at EVERY stage: it is an open and closed condition on the chart, so it passes through the
law of one stage (as the clause `Inverse` in `exists_follows`), not through tails. Mesh and one-sided cell comparison:
tails with a finite union of rational balls around the limit cell. Weak convergence of areas: tails for a countable dense
set of continuous functions and rational intervals, total mass one (P538, `S09.FiniteWeakly`). Marks and area unit:
`tendsto_transfer`. For a fixed map the readers are continuous in the chart. -/
def Gap4 : Prop := Transfers fun _ _ y => PrimaryCellComparison y.primary ∧ ∀ᵐ ω ∂y.primary.law,
  (∀ j, S09.PositivePlacement (y.finiteMarked j ω).1 (y.primary.placement ω j)) ∧
  S09.placedFlagMesh (fun j => (y.finiteMarked j ω).1) (y.primary.placement ω) ∧
  S09.FiniteWeakly (fun j => S09.placedArea (y.finiteMarked j ω).1
    (y.primary.placement ω j)) ((y.sphere ω).1.1.1.2 : Measure ST1.Sphere) ∧
  (∀ i : Fin 3, Tendsto (fun j =>
    y.primary.placement ω j ((y.primary.finite j ω).2.1.1.2.val i)) atTop (𝓝 ((y.sphere ω).1.2 i))) ∧
  Tendsto (fun j => pairAreaUnit (y.primary.scale j) *
    (2 * ((y.primary.finite j ω).1 + 1) : ℝ)) atTop (𝓝 (Real.exp (2 * y.height ω)))

/-- Cauchy property of the placed pieces, for almost every m. The marks are not part of a stage and tails give only
convergence in measure in m, so use the free choice of `count`. Fix h and a finite measure equivalent to `mosaicMarkLaw`.
Let F_i(ω) be the function m ↦ (all pieces valid or not, placed cells), in the separable metric space of functions modulo
null sets with convergence in measure (compact sets with Hausdorff distance, empty set isolated). In x, F_i(ω) converges, by
`Settled` and the Cauchy property (where validity fails from some stage on put a constant). Events: tails of "F_i lies in the
ball of radius 4^(-k) around the centre D", D in a countable dense set. Choose `count j` so large that for k ≤ j the balls
which are listed cover the limit up to probability 2^(-j). Then F of stage j of y is 2·4^(-j)-close to the limit at π ω up to
probability 3·2^(-j), and Borel-Cantelli in ω and in m gives almost every m. For a fixed map the pieces are Borel in m
(P532Measurability, P1302Borel.pieces_reader). -/
def Gap5 : Prop := Transfers fun _ _ y => PrimaryObservationCauchy y.primary

/-- Limits of cells, stars, areas and perimeters of admissible mosaics, for almost every m. Same method as Gap5 (fast
`count`, convergence in measure in m, Borel-Cantelli) for the function m ↦ (admissible or not, cells, stars, areas,
perimeters) with values in a separable metric space; admissibility converges by `Settled`. The limit in y is again the
upper limit (P538SetLimits.spatialSetLimit_of_cauchy; for stars P538Stars.lean) and the liminf. Independent of the
statement of Gap5; the author of either should first prove the common lemma on fast convergence. -/
def Gap6 : Prop := Transfers fun _ _ y => HasMosaicLimits y.primary

/-- Comparison of all loops. Take a countable dense set of finite lists of (loop, length) in `ST3.Loop`. The stage event
for a list l and rational ε: for injective parametrizations of the placed interfaces there is a partial matching with l
within ε, with both perimeters within ε, and all other loops have diameter ≤ ε. At a sample of x choose l close to the
finitely many limit loops of diameter > ε/2 with their intrinsic lengths; `tail_transfer` gives the matching for y and
the triangle inequality the matching with the limit sphere. The parametrizations are any injective ones; their loop does
not depend on the choice up to orientation, so fix them from the finite map (S09DefsPlacements, P208, P223Loops). -/
def Gap7 : Prop := Transfers fun _ _ y => ∀ᵐ ω ∂y.primary.law,
  S09.FullLoopComparison (fun j => (y.finiteMarked j ω).1) (y.sphere ω).1 (y.primary.placement ω)

/-- The central loop: its placed parametrization converges, and `S09.MarkedComparison` holds with areas of both sides.
Tails with rational balls of a countable dense set of loops and rational intervals for the areas and perimeters; x gives a
witness H for `MarkedComparison` which is an unrelated placement, so state the stage event as "there is a placement with
the finite list of bounds" (it does not read the chart, and the map with its loop has countably many shapes), choose one witness for each stage of y by a diagonal argument in ε, and any positive
placement at the first stages. -/
def Gap8 : Prop := Transfers fun _ _ y => ∀ᵐ ω ∂y.primary.law,
  (∃ η : ℕ → ST3.ParametrizedLoop,
    (∀ j, Function.Injective (η j) ∧ Set.range (η j) =
      y.primary.placement ω j '' ST1.interfaceTrace
        (ST1.representative (y.primary.finite j ω).2.1.1.1).1.val
        (ST1.representative (y.primary.finite j ω).2.1.1.1).2
        (markedLoop (y.primary.finite j ω)).loop) ∧
    Tendsto (fun j => ST3.dLoop (ST3.loopOf (η j)) (y.sphere ω).2.1) atTop (𝓝 0)) ∧
  S09.MarkedComparison (fun j => y.finiteMarked j ω) (y.sphere ω)

/-- All clauses which read finite stages and limit together. -/
theorem all_transfer (h2 : Gap2) (h3 : Gap3) (h4 : Gap4) (h5 : Gap5) (h6 : Gap6) (h7 : Gap7) (h8 : Gap8) :
    Transfers fun _ _ y => S12.L7_2_joint_repaired (primaryExperiment y.primary) ∧
      PrimaryCellComparison y.primary ∧ PrimaryLabels y.primary ∧ ExplorationMesh y.primary ∧
      PrimaryRequests y.primary ∧ PrimaryObservationCauchy y.primary ∧ HasMosaicLimits y.primary ∧
      ∀ᵐ ω ∂y.primary.law, y.SpatialComparison ω := by
  intro κ Ω _ x hx hs
  obtain ⟨e, he, h⟩ := (h2.and (h3.and (h4.and (h5.and (h6.and (h7.and h8)))))) κ Ω x hx hs
  refine ⟨e, he, fun Ω' _ y r hf => ?_⟩
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, ⟨a5, a6⟩, a7, a8, a9, a10⟩ := h Ω' y r hf
  refine ⟨a1, a5, a2, a3, a4, a7, a8, ?_⟩
  filter_upwards [a6, a9, a10] with ω ⟨b1, b2, b3, b4, b5⟩ b6 ⟨b7, b8⟩
  exact ⟨b1, b2, b3, b6, b4, b7, b8, b5⟩

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- The recoupling with all clauses, for both kinds. -/
theorem recouple (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) (h4 : Gap4) (h5 : Gap5) (h6 : Gap6) (h7 : Gap7)
    (h8 : Gap8) {κ : SurfaceKind} {x : RawSurfaceData Ω} (hx : IsSurface κ x)
    (hh : Measurable x.height) (hsp : Measurable x.sphere)
    (hc : S12.D7_1 (primaryExperiment x.primary) ∧ S12.L7_2_encoding_repaired (primaryExperiment x.primary) ∧
      S12.L7_2_mesh_exact (primaryExperiment x.primary) ∧ PrimaryCellsFill x.primary) (unit : ℕ → ℝ)
    {B : ℕ → Set (S09.SphereMarked × ℝ)} (hB : ∀ c, MeasurableSet (B c)) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (y : RawSurfaceData Ω') (r : ℕ → ℕ), StrictMono r ∧
      y.primary.scale = x.primary.scale ∘ r ∧ NearRawStages x y r B ∧ HasRawELLimits y (unit ∘ r) ∧
      (∀ j, Measurable (y.primary.finite j) ∧
        y.primary.law.map (y.primary.finite j) = x.primary.law.map (x.primary.finite (r j))) ∧
      (Measurable y.sphere ∧ Measurable y.height ∧ y.primary.law.map (fun ω => (y.sphere ω,y.height ω)) =
        x.primary.law.map (fun ω => (x.sphere ω,x.height ω))) ∧
      (S12.D7_1 (primaryExperiment y.primary) ∧ S12.L7_2_encoding_repaired (primaryExperiment y.primary) ∧
        S12.L7_2_mesh_exact (primaryExperiment y.primary) ∧ PrimaryCellsFill y.primary) ∧
      (S12.L7_2_joint_repaired (primaryExperiment y.primary) ∧
        PrimaryCellComparison y.primary ∧ PrimaryLabels y.primary ∧ ExplorationMesh y.primary ∧
        PrimaryRequests y.primary ∧ PrimaryObservationCauchy y.primary ∧ HasMosaicLimits y.primary ∧
        ∀ᵐ ω ∂y.primary.law, y.SpatialComparison ω) ∧
      (HasMeasurableCharts y.primary ∧ IsNeutralEmbedding y) ∧
      ∃ π : Ω' → Ω, Measurable π ∧ y.primary.law.map π = x.primary.law ∧ ∀ ω, y.primary.limit ω = x.primary.limit (π ω) ∧
        y.sphere ω = x.sphere (π ω) ∧ y.height ω = x.height (π ω) := by
  obtain ⟨e, he, h⟩ := all_transfer h2 h3 h4 h5 h6 h7 h8 κ Ω x hx (h1 κ Ω x hx)
  obtain ⟨Ω', m, y, r, hf, a1, a2, a3⟩ := exists_follows hx unit (he.join (nearEvents_valid hsp hh hB))
  refine ⟨Ω', m, y, r, hf.1, hf.2.2.1, near_of_follows hB hf.right, a3, finite_law hf,
    sphere_law hf hsp hh, limit_clauses hf hc.1 hc.2.1 hc.2.2.1 hc.2.2.2, h Ω' y r hf.left, ⟨a1, a2⟩, ?_⟩
  obtain ⟨-, -, -, π, -, b1, b2, b3, -⟩ := hf
  exact ⟨π, b1.1, b2, b3⟩

/-- **Repaired `P703.Gap1`** from the gaps. -/
theorem UnitRecoupling_plan (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) (h4 : Gap4) (h5 : Gap5) (h6 : Gap6)
    (h7 : Gap7) (h8 : Gap8) : UnitRecoupling := by
  intro n Ω _ x hx B hB
  obtain ⟨⟨t, sc, fl, d, en, me, -, -, -, -, fi, -, -⟩, -, ms, mh, h0, ac1, ac2, -, -, -⟩ := id hx
  obtain ⟨Ω', m, y, r, hr, hsc, hn, hl, b1, ⟨b2, b3, b4⟩, ⟨c1, c2, c3, c4⟩,
    ⟨d1, d2, d3, d4, d5, d6, d7, d8⟩, ⟨e1, e2⟩, π, p1, p2, p3⟩ :=
    recouple h1 h2 h3 h4 h5 h6 h7 h8 (κ := .unit n) hx mh ms ⟨d, en, me, fi⟩ (fun _ => 1) hB
  have hS : y.primary.law.map y.sphere = x.primary.law.map x.sphere := by
    have := congrArg (Measure.map Prod.fst) b4
    rwa [Measure.map_map measurable_fst (b2.prodMk b3), Measure.map_map measurable_fst (ms.prodMk mh)] at this
  have hH : y.primary.law.map y.height = x.primary.law.map x.height := by
    have := congrArg (Measure.map Prod.snd) b4
    rwa [Measure.map_map measurable_snd (b2.prodMk b3), Measure.map_map measurable_snd (ms.prodMk mh)] at this
  refine ⟨Ω', m, y, r, hr, ⟨⟨t.comp hr.tendsto_atTop, ?_, fun j => ⟨(b1 j).1, ?_⟩, c1, c2, c3, d1, d2, d3, d4,
    c4, d5, d6⟩, d7, b2, b3, ?_, hS ▸ ac1, hS ▸ ac2, d8, e1, e2,
    P1599.input_of_read (κ := .unit n) hx p1 p2 p3⟩, hn, hl⟩
  · rw [hsc, sc]; rfl
  · rw [(b1 j).2, (fl (r j)).2, hsc]; rfl
  · have h3 : ∀ᵐ z ∂x.primary.law.map x.height, z = 0 :=
      (ae_map_iff mh.aemeasurable (measurableSet_singleton 0)).2 h0
    rw [← hH] at h3
    exact ae_of_ae_map b3.aemeasurable h3

/-- The same for maps of random size. -/
theorem FreeRecoupling_plan (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) (h4 : Gap4) (h5 : Gap5) (h6 : Gap6)
    (h7 : Gap7) (h8 : Gap8) : FreeRecoupling := by
  intro Ω _ x hx unit _ B hB
  obtain ⟨⟨⟨⟨t, fl, d, en, me, -, -, -, -, fi, -, -⟩, -⟩, ms, mh, ac1, ac2, -⟩, -, -⟩ := id hx
  obtain ⟨Ω', m, y, r, hr, hsc, hn, hl, b1, ⟨b2, b3, b4⟩, ⟨c1, c2, c3, c4⟩,
    ⟨d1, d2, d3, d4, d5, d6, d7, d8⟩, ⟨e1, e2⟩, π, p1, p2, p3⟩ :=
    recouple h1 h2 h3 h4 h5 h6 h7 h8 (κ := .free) hx mh ms ⟨d, en, me, fi⟩ unit hB
  refine ⟨Ω', m, y, r, hr, ⟨⟨⟨⟨?_, fun j => ⟨?_, (b1 j).1, ?_⟩, c1, c2, c3, d1, d2, d3, d4, c4, d5, d6⟩, d7⟩,
    b2, b3, b4 ▸ ac1, b4 ▸ ac2, d8⟩, e1, e2, P1599.input_of_read (κ := .free) hx p1 p2 p3⟩, hn, hl, P1599.inputLaw_of_read hx p1 p2 p3⟩
  · rw [hsc]; exact t.comp hr.tendsto_atTop
  · rw [hsc]; exact (fl (r j)).1
  · rw [(b1 j).2, (fl (r j)).2.2, hsc]; rfl

/-- **Proposition 8.5** for the maps with a central loop, from these gaps and the other gaps of P703. -/
theorem P8_5_surface_repaired_plan (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) (h4 : Gap4) (h5 : Gap5) (h6 : Gap6)
    (h7 : Gap7) (h8 : Gap8) (k2 : P703.Gap2) (k3 : P703.Gap3) (k4 : P703.Gap4) (k5 : P703.Gap5)
    (k6 : P703.Gap6) (k7 : P703.Gap7) : I01.P8_5_surface :=
  P8_5_surface_of_near (FreeRecoupling_plan h1 h2 h3 h4 h5 h6 h7 h8)
    (UnitRecoupling_plan h1 h2 h3 h4 h5 h6 h7 h8) k2 k3 k4 k5 k6 k7

end CriticalFK.P1382
