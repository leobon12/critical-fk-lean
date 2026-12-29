import CriticalFK.P1637Defs
import CriticalFK.P1599Glue
import CriticalFK.P969Restrict
import CriticalFK.P1513

/-! P1637: an extraction along all sizes gives the whole supply: it may be read along every index map which tends to infinity.
The lemmas of P542 and P969 for subsequences, for such maps. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1637
open I01

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {r : ℕ → ℕ}

theorem exploration_along (h : ExplorationMesh p) (ht : Tendsto r atTop atTop) :
    ExplorationMesh (P542.restrictPrimary p r) := by
  change ∀ᵐ ω ∂p.law, _
  filter_upwards [h] with ω hω
  refine ⟨fun a ε hε => ?_, fun a ε hε v hv => ?_, fun ε hε => ⟨?_, fun a => ?_⟩, fun a ε hε =>
    ht.eventually (hω.2.2.2.1 a ε hε), fun ε hε => ⟨ht.eventually (hω.2.2.2.2 ε hε).1,
    fun a => ht.eventually ((hω.2.2.2.2 ε hε).2 a)⟩⟩
  · obtain ⟨s, hs, h1⟩ := hω.1 a ε hε
    exact ⟨s, hs, ht.eventually h1⟩
  · obtain ⟨h0, t, h1, h2, h3⟩ := hω.2.1 a ε hε v hv
    exact ⟨h0, t, h1, h2, ht.eventually h3⟩
  · obtain ⟨s, hs, h1⟩ := (hω.2.2.1 ε hε).1
    exact ⟨s, hs, ht.eventually h1⟩
  · obtain ⟨s, hs, h1⟩ := (hω.2.2.1 ε hε).2 a
    exact ⟨s, hs, ht.eventually h1⟩

theorem requests_along (h : PrimaryRequests p) (hr : Tendsto r atTop atTop) :
    PrimaryRequests (P542.restrictPrimary p r) := by
  change ∀ᵐ ω ∂p.law, _
  filter_upwards [h] with ω hω a i hai hv
  obtain ⟨face, ε, ε', k, k', t, η, h1, h2, h3, h4, h5⟩ := hω a i hai hv
  exact ⟨face, ε, ε', k, k', t, η, h1, h2, h3, h4, hr.eventually h5⟩

theorem cauchy_along (hs : P969.ValidSettles p) (h : PrimaryObservationCauchy p) (hr : Tendsto r atTop atTop) :
    PrimaryObservationCauchy (P542.restrictPrimary p r) := by
  intro q
  change ∀ᵐ ω ∂p.law, _
  filter_upwards [h q, hs q] with ω h1 h2
  filter_upwards [h1, h2] with m h1 h2 hv i hi ε hε
  have hv' : ∀ᶠ j in atTop, P542.PiecesValid p ω q m (r j) := hv
  obtain ⟨N, hN⟩ := h1 (h2 (hr.frequently hv'.frequently)) i hi ε hε
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hr.eventually_ge_atTop N)
  exact ⟨M, fun j hj k hk => hN (r j) (hM j hj) (r k) (hM k hk)⟩

theorem cells_along (h : PrimaryCellComparison p) (hr : Tendsto r atTop atTop) :
    PrimaryCellComparison (P542.restrictPrimary p r) := by
  change ∀ᵐ ω ∂p.law, _
  filter_upwards [h] with ω hω
  refine ⟨fun a ε hε => ?_, fun ε hε => hr.eventually (hω.2 ε hε)⟩
  simp only [P542.cell_restrict]
  exact hr.eventually (hω.1 a ε hε)

theorem labels_along (h : PrimaryLabels p) (hr : Tendsto r atTop atTop) :
    PrimaryLabels (P542.restrictPrimary p r) := by
  change ∀ᵐ ω ∂p.law, _
  filter_upwards [h] with ω hω a
  obtain ⟨h1, h2, h3, h4⟩ := hω a
  exact ⟨h1.comp hr, fun i => (h2 i).comp hr, h3, h4.comp hr⟩

theorem joint_along (h : S12.L7_2_joint_repaired (primaryExperiment p)) (hr : Tendsto r atTop atTop) :
    S12.L7_2_joint_repaired (primaryExperiment (P542.restrictPrimary p r)) := by
  obtain ⟨⟨a, b, c, d, e⟩, f, g, i, k⟩ := h
  have hread : ∀ n, (primaryExperiment (P542.restrictPrimary p r)).finiteRead n =
      (primaryExperiment p).finiteRead (r n) := P542.finiteRead_restrict p r
  refine ⟨⟨fun n => a (r n), b, fun n => c (r n), d, fun n φ hφ hb => ?_⟩, fun n => ?_, g, i, k⟩
  · simp only [hread]
    exact (e n φ hφ hb).comp hr
  · rw [hread]; exact f (r n)

theorem primary_along (hs : P969.ValidSettles p) (h : IsPrimaryExtraction p) (hr : Tendsto r atTop atTop) :
    IsPrimaryExtraction (P542.restrictPrimary p r) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  exact ⟨h1.comp hr, fun j => h2 (r j), h3, h4, h5, joint_along h6 hr, cells_along h7 hr, labels_along h8 hr,
    exploration_along h9 hr, h10, requests_along h11 hr, cauchy_along hs h12 hr⟩

theorem weakly_along {μ : ℕ → Measure ST3.Sphere} {ν : Measure ST3.Sphere} (h : S09.FiniteWeakly μ ν)
    (hr : Tendsto r atTop atTop) : S09.FiniteWeakly (fun n => μ (r n)) ν :=
  ⟨fun n => h.1 (r n), h.2.1, fun f hf hb => (h.2.2 f hf hb).comp hr⟩

theorem loops_along {x : ℕ → S09.FiniteSample} {y : S09.SphereSample} {H : ∀ n, S09.Source (x n) ≃ₜ ST3.Sphere}
    (h : S09.FullLoopComparison x y H) (hr : Tendsto r atTop atTop) :
    S09.FullLoopComparison (fun n => x (r n)) y (fun n => H (r n)) := by
  obtain ⟨η, h1, h2⟩ := h
  exact ⟨fun n => η (r n), fun n => h1 (r n), fun ε hε => hr.eventually (h2 ε hε)⟩

theorem spatial_along {x : RawSurfaceData Ω} {ω : Ω} (h : x.SpatialComparison ω) (ht : Tendsto r atTop atTop) :
    (x.restrict r).SpatialComparison ω := by
  obtain ⟨h1, h2, h3, h4, h5, ⟨η, h6, h7⟩, ⟨H, θ, a, b, c, d, e, f, g, i, k, l⟩, h9⟩ := h
  exact ⟨fun j => h1 (r j), fun ε hε => ht.eventually (h2 ε hε), weakly_along h3 ht,
    loops_along h4 ht, fun i => (h5 i).comp ht, ⟨fun j => η (r j), fun j => h6 (r j), h7.comp ht⟩,
    ⟨fun j => H (r j), fun j => θ (r j), fun j => a (r j), fun ε hε => ht.eventually (b ε hε),
      weakly_along c ht, loops_along d ht, fun j => e (r j), f.comp ht, fun s => (g s).comp ht,
      fun s => (i s).comp ht, fun s => (k s).comp ht, l.comp ht⟩, h9.comp ht⟩

theorem raw_along (hm : MosaicLimitsExist) {x : RawSurfaceData Ω} (hs : P969.ValidSettles x.primary)
    (hx : IsRawChartExtraction x) (hr : Tendsto r atTop atTop) : IsRawChartExtraction (x.restrict r) := by
  have hn := P542.neutral_restrict (κ := .free) hx r
  have hX := hx.2.2.2
  obtain ⟨⟨⟨hp, -⟩, h5, h6, h7, h8, h9⟩, h10, -⟩ := hx
  have hp' : IsPrimaryExtraction (x.restrict r).primary := primary_along hs hp hr
  refine ⟨⟨⟨hp', hm Ω _ hp'⟩, h5, h6, h7, h8, ?_⟩, fun j => h10 (r j), hn, hX⟩
  filter_upwards [h9] with ω hω using spatial_along hω hr

theorem valid_settles (h1 : S48.TreeExists) (h2 : S48.FanTheorem) {x : RawSurfaceData Ω} (hx : IsRawChartExtraction x) :
    P969.ValidSettles x.primary := P1513.Gap1_of h1 h2 Ω x.primary (Or.inl hx.1.1.1) hx.1.1.2

/-- **One extraction along all sizes serves every sequence of sizes, without a subsequence.** -/
theorem supply_of_all (hT : S48.TreeExists) (hF : S48.FanTheorem) (hm : MosaicLimitsExist) [StandardBorelSpace Ω]
    {x : RawSurfaceData Ω} (hx : IsRawChartExtraction x) (hsc : x.primary.scale = fun j : ℕ => (j : ℝ) + 1)
    (hp : ∀ a, primaryPast x.primary a ≤ ‹MeasurableSpace Ω›) (hsrc : Measurable fun ω => (x.primary.limit ω).sources) :
    P1599.Supply (P1599.inputLaw x) (fun P => x.primary.law.map (P1599.stageRead x (⌊P⌋₊ - 1))) P1599.wholeSizes := by
  intro P N hP hlim
  have hs := valid_settles hT hF hx
  let u : ℕ → ℕ := fun j => ⌊P j⌋₊ - 1
  have hu : Tendsto u atTop atTop := (tendsto_sub_atTop_nat 1).comp (tendsto_nat_floor_atTop.comp hlim)
  refine ⟨Ω, inferInstance, inferInstance, x.restrict u, id, strictMono_id, fun _ _ => rfl,
    ⟨hp, hsrc, fun s hst =>
      show IsRawChartExtraction (x.restrict (u ∘ s)) from raw_along hm hs hx (hu.comp hst.tendsto_atTop), rfl⟩, funext fun j => ?_, fun j => rfl⟩
  obtain ⟨h0, n, hn⟩ := hP j
  have hn1 : 1 ≤ n := by
    rw [← hn] at h0
    exact Nat.one_le_iff_ne_zero.2 fun h => by subst h; simp at h0
  change x.primary.scale (⌊P j⌋₊ - 1) = P j
  rw [hsc, ← hn, Nat.floor_natCast]
  push_cast [Nat.cast_sub hn1]; ring

end CriticalFK.P1637
#print axioms CriticalFK.P1637.supply_of_all
