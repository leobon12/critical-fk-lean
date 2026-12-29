import CriticalFK.I01StatementsActualDensity

noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P563
open I01

theorem pad_eventuallyEq {α : Type*} (n : ℕ) (f : ℕ → α) :
    (fun j => f (max n j)) =ᶠ[atTop] f := by
  filter_upwards [eventually_ge_atTop n] with j hj
  rw [max_eq_right hj]

theorem pad_tendsto {α : Type*} {l : Filter α} {f : ℕ → α}
    (h : Tendsto f atTop l) (n : ℕ) : Tendsto (fun j => f (max n j)) atTop l :=
  h.congr' (pad_eventuallyEq n f).symm

theorem pad_eventually (n : ℕ) (q : ℕ → Prop) :
    (∀ᶠ j in atTop, q (max n j)) ↔ ∀ᶠ j in atTop, q j :=
  eventually_congr ((pad_eventuallyEq n q).mono fun _ h => h.to_iff)

def padPrimary {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (n : ℕ) :
    PrimaryData Ω where
  law := p.law
  scale j := p.scale (max n j)
  finite j := p.finite (max n j)
  limit := p.limit
  placement ω j := p.placement ω (max n j)

theorem primaryFiniteRead_pad {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    (n j : ℕ) : primaryFiniteRead (padPrimary p n) j = primaryFiniteRead p (max n j) := by
  funext ω q
  unfold primaryFiniteRead
  dsimp only [padPrimary]
  split <;> rfl

theorem finitePrimaryCell_pad {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    (n j : ℕ) (ω : Ω) (a : S12.Address) :
    finitePrimaryCell (padPrimary p n) ω j a = finitePrimaryCell p ω (max n j) a := by
  unfold finitePrimaryCell
  dsimp only [padPrimary]
  split <;> rfl

theorem primary_joint_pad {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    (n : ℕ) (h : S12.L7_2_joint_repaired (primaryExperiment p)) :
    S12.L7_2_joint_repaired (primaryExperiment (padPrimary p n)) := by
  rcases h with ⟨⟨hfinite, htree, harea, hlimarea, hjoint⟩, hread, hlimread, hs, hc⟩
  refine ⟨⟨fun j => hfinite (max n j), htree, fun j => harea (max n j),
    hlimarea, ?_⟩, ?_, hlimread, hs, hc⟩
  swap
  · intro j
    change Measurable (primaryFiniteRead (padPrimary p n) j)
    rw [primaryFiniteRead_pad]
    exact hread (max n j)
  intro k f hf hb
  simp only [primaryExperiment, primaryFiniteRead_pad]
  exact pad_tendsto (hjoint k f hf hb) n

theorem explorationMesh_pad {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    (n : ℕ) (h : ExplorationMesh p) : ExplorationMesh (padPrimary p n) := by
  filter_upwards [h] with ω hω
  rcases hω with ⟨hs, he, hr, hb, hsl⟩
  refine ⟨?_, ?_, ?_, ?_,
    fun ε hε => ⟨(pad_eventually n _).2 (hsl ε hε).1, fun a => (pad_eventually n _).2 ((hsl ε hε).2 a)⟩⟩
  · intro a ε hε
    obtain ⟨s, hs, h⟩ := hs a ε hε
    exact ⟨s, hs, (pad_eventually n _).2 h⟩
  · intro a ε hε v hv
    obtain ⟨hvfin, t, ht, htv, h⟩ := he a ε hε v hv
    exact ⟨hvfin, t, ht, htv, (pad_eventually n _).2 h⟩
  · intro ε hε
    obtain ⟨⟨s, hs, h⟩, h'⟩ := hr ε hε
    refine ⟨⟨s, hs, (pad_eventually n _).2 h⟩, ?_⟩
    intro a
    obtain ⟨s, hs, h⟩ := h' a
    exact ⟨s, hs, (pad_eventually n _).2 h⟩
  · intro a ε hε
    exact (pad_eventually n _).2 (hb a ε hε)

theorem primaryRequests_pad {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    (n : ℕ) (h : PrimaryRequests p) : PrimaryRequests (padPrimary p n) := by
  filter_upwards [h] with ω hω
  intro a i ha hv
  obtain ⟨face, ε, ε', r, r', t, η, hε, hε', hη, ht, hj⟩ := hω a i ha hv
  exact ⟨face, ε, ε', r, r', t, η, hε, hε', hη, ht, (pad_eventually n _).2 hj⟩

theorem primaryObservationCauchy_pad {Ω : Type} [MeasurableSpace Ω]
    (p : PrimaryData Ω) (n : ℕ) (h : PrimaryObservationCauchy p) :
    PrimaryObservationCauchy (padPrimary p n) := by
  intro k
  filter_upwards [h k] with ω hω
  filter_upwards [hω] with m hm
  intro ha i hi ε hε
  obtain ⟨N, hN⟩ := hm ((pad_eventually n _).1 ha) i hi ε hε
  exact ⟨N, fun j hj k hk => hN (max n j) (hj.trans (le_max_right n j))
    (max n k) (hk.trans (le_max_right n k))⟩

theorem primary_pad {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    (n : ℕ) (h : IsPrimaryExtraction p) : IsPrimaryExtraction (padPrimary p n) := by
  rcases h with ⟨hscale, hfinite, hcoding, hencoding, hmesh, hjoint, hcell,
    hlabels, hexplore, hfill, hrequests, hobs⟩
  refine ⟨pad_tendsto hscale n, fun j => hfinite (max n j), hcoding,
    hencoding, hmesh, primary_joint_pad p n hjoint, ?_, ?_,
    explorationMesh_pad p n hexplore, hfill, primaryRequests_pad p n hrequests,
    primaryObservationCauchy_pad p n hobs⟩
  · filter_upwards [hcell] with ω hω
    refine ⟨?_, ?_⟩
    · intro a ε hε
      simp only [finitePrimaryCell_pad]
      exact (pad_eventually n _).2 (hω.1 a ε hε)
    · intro ε hε
      exact (pad_eventually n _).2 (hω.2 ε hε)
  · filter_upwards [hlabels] with ω hω
    intro a
    exact ⟨pad_tendsto (hω a).1 n,
      fun i => pad_tendsto ((hω a).2.1 i) n, (hω a).2.2.1,
      pad_tendsto (hω a).2.2.2 n⟩

theorem spatialUpperLimit_pad (A : ℕ → Set ST1.Sphere) (n : ℕ) :
    spatialUpperLimit (fun j => A (max n j)) = spatialUpperLimit A := by
  apply subset_antisymm
  · intro x hx
    simp only [spatialUpperLimit, mem_iInter] at hx ⊢
    intro k
    apply closure_mono _ (hx k)
    intro y hy
    rcases mem_iUnion.1 hy with ⟨j, hj⟩
    rcases mem_iUnion.1 hj with ⟨hjk, hy⟩
    exact mem_iUnion.2 ⟨max n j, mem_iUnion.2 ⟨hjk.trans (le_max_right _ _), hy⟩⟩
  · intro x hx
    simp only [spatialUpperLimit, mem_iInter] at hx ⊢
    intro k
    apply closure_mono _ (hx (max n k))
    intro y hy
    rcases mem_iUnion.1 hy with ⟨j, hj⟩
    rcases mem_iUnion.1 hj with ⟨hjk, hy⟩
    refine mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨(le_max_right n k).trans hjk, ?_⟩⟩
    rwa [max_eq_right ((le_max_left n k).trans hjk)]

theorem spatialSetLimit_pad (A : ℕ → Set ST1.Sphere) (K : Set ST1.Sphere)
    (n : ℕ) (h : SpatialSetLimit A K) : SpatialSetLimit (fun j => A (max n j)) K :=
  fun ε hε => (pad_eventually n _).2 (h ε hε)

theorem mosaic_pad {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    (n : ℕ) (h : HasMosaicLimits p) : HasMosaicLimits (padPrimary p n) := by
  intro k
  filter_upwards [h k] with ω hω
  filter_upwards [hω] with m hm
  intro ha i hi
  have ha' : eventuallyAdmissible p ω k m := (pad_eventually n _).1 ha
  rcases hm ha' i hi with ⟨hc, hs, hv, hp⟩
  change SpatialSetLimit (fun j => retainedCell p (max n j) ω k m i)
      (spatialUpperLimit (fun j => retainedCell p (max n j) ω k m i)) ∧
    SpatialSetLimit (fun j => retainedStar p (max n j) ω k m i)
      (spatialUpperLimit (fun j => retainedCell p (max n j) ω k m i)) ∧
    Tendsto (fun j => retainedArea p (max n j) ω k m i) atTop
      (𝓝 (liminf (fun j => retainedArea p (max n j) ω k m i) atTop)) ∧
    Tendsto (fun j => retainedPerimeter p (max n j) ω k m i) atTop
      (𝓝 (liminf (fun j => retainedPerimeter p (max n j) ω k m i) atTop))
  rw [spatialUpperLimit_pad (fun j => retainedCell p j ω k m i) n,
    liminf_congr (pad_eventuallyEq n (fun j => retainedArea p j ω k m i)),
    liminf_congr (pad_eventuallyEq n (fun j => retainedPerimeter p j ω k m i))]
  exact ⟨spatialSetLimit_pad _ _ n hc, spatialSetLimit_pad _ _ n hs,
    pad_tendsto hv n, pad_tendsto hp n⟩

end CriticalFK.P563
