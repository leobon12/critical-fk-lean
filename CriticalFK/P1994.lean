import CriticalFK.P1994Cells
import CriticalFK.P1994Borel
import CriticalFK.P1622Plan
import CriticalFK.P1629Final
import CriticalFK.P1630Final
import CriticalFK.P1630Close

/-! P1994: `P1622.Gap5`. On surfaces of every kind almost every sample has a chart whose block covers K, stays in W and leaves a
reservoir, for a set of marks of positive mass. The charts come from the finite compiler for deterministic buffers; countably many
buffers serve all gauges; the pieces of the block lie in the buffer, whose closure lies in W. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P1994
open I01 P596

variable {Ω : Type} [MeasurableSpace Ω]

/-- Charts which split and leave a free piece, for all clean buffers which leave some room, at both kinds of sizes. -/
theorem supply (h1 : FiniteChartCompilation) (h2 : U7_11a) (h3 : P596.Gap3) {κ : SurfaceKind} {x : RawSurfaceData Ω} (hx : IsSurface κ x)
    (B : ℕ) (b : S12.PrivateBuffers B ST1.Sphere) (hb : b.Separated) (hr : (interior (reserveRegion b)).Nonempty) :
    ∀ᵐ ω ∂x.primary.law, CleanAt x.primary b ω → P550.SupportedCharts x.primary b ω fun c => c.Separable ∧ c.HasReservoir := by
  cases κ with
  | unit n =>
    filter_upwards [P865.Products.supply_unit (P1629.Gap2_of h1) h3 n x hx B b hb hr] with ω h hc
    exact (h hc).mono _ _ _ fun c hc => ⟨hc.1, hc.2 n rfl⟩
  | free =>
    obtain ⟨U, hU, hne, hsub⟩ := P1629.exists_free b hr
    filter_upwards [P865.Products.supply_free h1 h2 P553.U7_11a_first_of x hx B _ (P1629.shrink_separated hb isClosed_closure hsub) hr,
      P1629.room_marked hx.1.1] with ω h hR hc
    exact P1629.add_reservoir hR hU hne ((h (P1629.shrink_clean hc)).mono _ _ _ fun c hc => hc.1)

/-- Finite unions of basic sets. -/
abbrev Basic := Finset (TopologicalSpace.countableBasis ST1.Sphere)

def Basic.union (A : Basic) : Set ST1.Sphere := ⋃ B ∈ A, (B : Set ST1.Sphere)

theorem Basic.union_open (A : Basic) : IsOpen A.union :=
  isOpen_biUnion fun B _ => (TopologicalSpace.isBasis_countableBasis ST1.Sphere).isOpen B.2

/-- A protected set in a buffer, with some room outside. -/
abbrev Shell := {q : Basic × Basic // closure q.1.union ⊆ q.2.union ∧ ((closure q.1.union)ᶜ).Nonempty}

instance : Countable Shell := by
  have : Countable (TopologicalSpace.countableBasis ST1.Sphere) := (TopologicalSpace.countable_countableBasis _).to_subtype
  infer_instance

def Shell.buffers (A : Shell) : S12.PrivateBuffers 1 ST1.Sphere := ⟨fun _ => ∅, fun _ => closure A.1.1.union, fun _ => A.1.2.union⟩

theorem Shell.separated (A : Shell) : A.buffers.Separated :=
  ⟨fun _ => ⟨isCompact_empty, isClosed_closure.isCompact, A.1.2.union_open, empty_subset _, A.2.1⟩,
    fun i j h => (h (Subsingleton.elim i j)).elim⟩

theorem Shell.room (A : Shell) : (interior (reserveRegion A.buffers)).Nonempty := by
  have h : reserveRegion A.buffers = (closure A.1.1.union)ᶜ := congrArg compl (iUnion_const _)
  rw [h, isClosed_closure.isOpen_compl.interior_eq]
  exact A.2.2

/-- A compact set in an open set which is not everything has a shell in between. -/
theorem exists_shell {H T : Set ST1.Sphere} (hH : IsCompact H) (hT : IsOpen T) (h : H ⊆ T) (hne : Tᶜ.Nonempty) :
    ∃ A : Shell, H ⊆ closure A.1.1.union ∧ closure A.1.2.union ⊆ T := by
  have hB := TopologicalSpace.isBasis_countableBasis ST1.Sphere
  obtain ⟨V, hV, v1, v2, -⟩ := exists_open_between_and_isCompact_closure hH hT h
  obtain ⟨C, c1, c2⟩ := basic_between hB hH hV v1
  obtain ⟨V', hV', w1, w2, -⟩ := exists_open_between_and_isCompact_closure hH (Basic.union_open C) c1
  obtain ⟨A, a1, a2⟩ := basic_between hB hH hV' w1
  have hAC : closure (Basic.union A) ⊆ Basic.union C := (closure_mono a2).trans w2
  exact ⟨⟨(A, C), hAC, hne.mono (compl_subset_compl.2 (hAC.trans (c2.trans (subset_closure.trans v2))))⟩,
    fun y hy => subset_closure (a1 hy), (closure_mono c2).trans v2⟩

section place
variable {x : RawSurfaceData Ω} {B : ℕ} {b : S12.PrivateBuffers B ST1.Sphere} {c : FiniteChartCode} {ω : Ω} {m : MosaicMarks}

/-- The region of the block lies in its buffer. -/
theorem region_buffer {j : ℕ} (hc : (finiteRetention x.primary b j ω c.key.requests m).Complete b)
    (hg : retainedChartCode x.primary b j ω c.key.requests m = c) (a : Fin B) (i : Fin c.blocks) (hi : i.val = a.val) :
    x.primary.placement ω j '' blockRegion c i (x.primary.finite j ω) (x.primary.scale j) m ⊆ b.buffer a := by
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨k, hy⟩ := mem_iUnion.1 hy
  cases hp : blockPiece c i (x.primary.finite j ω) (x.primary.scale j) m k with
  | none => rw [hp] at hy; exact hy.elim
  | some p =>
    rw [hp] at hy
    have hy : y ∈ p.cell ∪ p.star := hy
    obtain ⟨r, hr, hp⟩ := Option.bind_eq_some_iff.1 hp
    have h1 : c.groups[i.val]?.getD [] = (List.range (mosaicRequests c.key.requests).length).filter
        (fun r => (finiteRetention x.primary b j ω c.key.requests m).assignment r = some a) := by
      have h1 := congrArg FiniteChartCode.groups hg
      change retentionGroups x.primary b j ω c.key.requests m = c.groups at h1
      rw [← h1, hi]
      simp [retentionGroups]
    have h2 : (finiteRetention x.primary b j ω c.key.requests m).assignment r = some a := by
      have h2 := List.mem_of_getElem? hr
      rw [List.getD_eq_getElem?_getD, h1] at h2
      simpa using (List.mem_filter.1 h2).2
    refine hc.2 r a h2 ?_
    have h4 : mosaicPieceAt (x.primary.finite j ω) (x.primary.scale j) c.key.requests m r = some p := hp
    simp only [finiteRetention, retainedCell, retainedStar, h4, Option.map_some, Option.getD_some]
    rw [← image_union]
    exact mem_image_of_mem _ hy

/-- **The block stays in W** if the closure of its buffer does so in the gauge of the sample. -/
theorem places_inside (g : ReadChart) (h : ∀ᶠ j in atTop, (finiteRetention x.primary b j ω c.key.requests m).Complete b ∧
      c.Realized (x.primary.finite j ω) (x.primary.scale j) m ∧ retainedChartCode x.primary b j ω c.key.requests m = c)
    (a : Fin B) (i : Fin c.blocks) (hi : i.val = a.val) {W : Set ℂ} (hW : IsOpen W)
    (hb : closure (b.buffer a) ⊆ (gaugeMap g (x.sphere ω).1).symm '' (IGBlueprint.pt '' W)) :
    P598.PlacesInside W (blockPlaces g x c i (ω, m)) := by
  let G := gaugeMap g (x.sphere ω).1
  have h1 : IsCompact ((IGBlueprint.pt '' W : Set ST1.Sphere)ᶜ) :=
    (OnePoint.isOpenEmbedding_coe.isOpenMap W hW).isClosed_compl.isCompact
  have h2 : IsClosed (G '' closure (b.buffer a)) := G.isClosedMap _ isClosed_closure
  obtain ⟨l, l1, l2⟩ := P591.exists_ballUnion h1 h2.isOpen_compl (compl_subset_compl.2 (by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨w, hw, rfl⟩ := hb hy
    simpa [G] using hw))
  refine ⟨l, l1, fun r hr => ?_⟩
  simp only [blockPlaces, decide_eq_false_iff_not]
  rintro ⟨y, hy, hyl⟩
  refine l2 hyl ?_
  rw [P591.gaugePlacement_image] at hy
  refine image_mono ?_ hy
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  refine (iInter_subset _ N).trans (closure_mono (iUnion₂_subset fun j hj => ?_))
  obtain ⟨k1, k2, k3⟩ := hN j hj
  exact (image_mono (whole_region k2 hr)).trans (region_buffer k1 k3 a i hi)
end place

/-- Good charts at almost every sample, before the choice of Borel sets. -/
theorem good_charts (h1 : FiniteChartCompilation) (h2 : U7_11a) (h3 : P596.Gap3) {κ : SurfaceKind} {x : RawSurfaceData Ω} (hx : IsSurface κ x)
    (g : ReadChart) {K W : Set ℂ} (hK : IsCompact K) (hW : IsOpen W) (hKW : K ⊆ W) :
    ∀ᵐ ω ∂x.primary.law, ∃ e, mosaicMarkLaw {u | P598.Good g x K W e (ω, u)} ≠ 0 := by
  have := (P589.SurfaceInputMeasurable_of κ Ω x hx).1
  obtain ⟨hf, hc⟩ := P865.Products.surface_measurable hx
  choose β hβ _ hbuf hin _ hfree hclean using fun A : Shell => P865.exists_clean x.primary hf hc A.buffers A.separated one_pos
  have h1 := ae_all_iff.2 fun A : Shell => supply h1 h2 h3 hx 1 (β A) (hβ A) (hfree A A.room)
  filter_upwards [h1, ae_all_iff.2 hclean] with ω h1 h2
  let G := gaugeMap g (x.sphere ω).1
  obtain ⟨A, a1, a2⟩ := exists_shell (H := G.symm '' (IGBlueprint.pt '' K)) (T := G.symm '' (IGBlueprint.pt '' W))
    ((hK.image OnePoint.continuous_coe).image G.symm.continuous)
    (G.symm.isOpenMap _ (OnePoint.isOpenEmbedding_coe.isOpenMap W hW)) (image_mono (image_mono hKW))
    ⟨G.symm (OnePoint.infty : ST1.Sphere), by
      rintro ⟨_, ⟨w, _, rfl⟩, he⟩
      exact OnePoint.coe_ne_infty w (G.symm.injective he)⟩
  obtain ⟨h, E, _, hpos, H⟩ := h1 A (h2 A)
  let D : FiniteChartCode → Set MosaicMarks := fun c => {m | (c.Separable ∧ c.HasReservoir) ∧ c.key.requests = h ∧
    ∀ᶠ j in atTop, (finiteRetention x.primary (β A) j ω h m).Complete (β A) ∧
      finiteProtectionCovered x.primary (β A) j ω h m ∧ c.Realized (x.primary.finite j ω) (x.primary.scale j) m ∧
      retainedChartCode x.primary (β A) j ω h m = c}
  have hE : E ⊆ ⋃ c, D c := by
    intro m hm
    obtain ⟨c, hc, _, _, hj⟩ := H m hm
    exact mem_iUnion.2 ⟨c, hc, P550.stable_code_requests _ _ ω h m c (hj.mono fun _ h => h.2.2.2), hj⟩
  obtain ⟨c, hc⟩ : ∃ c, mosaicMarkLaw (D c) ≠ 0 := by
    by_contra hn
    push Not at hn
    exact hpos.1.ne' (measure_mono_null hE (measure_iUnion_null hn))
  obtain ⟨m₀, hm₀⟩ := nonempty_of_measure_ne_zero hc
  obtain ⟨j₀, hj₀⟩ := hm₀.2.2.exists
  have hB : c.blocks = 1 := blocks_eq hj₀.2.2.2
  refine ⟨⟨c, Fin.cast hB.symm 0⟩, fun h0 => hc (measure_mono_null ?_ h0)⟩
  rintro m ⟨hs, hr, hj⟩
  subst hr
  refine ⟨⟨hs.1, stable_of (hj.mono fun _ h => h.2.2.1), protects_of g x (hj.mono fun _ h => ⟨h.1, h.2.1, h.2.2.2⟩) 0 _ rfl
    (a1.trans (hin A 0))⟩, hs.2, places_inside g (hj.mono fun _ h => ⟨h.1, h.2.2.1, h.2.2.2⟩) 0 _ rfl hW ?_⟩
  rw [hbuf A]
  exact a2

/-- `P1622.Gap5` from the finite compiler and the splitting of the lattice. -/
theorem Gap5_of_compiler (h1 : FiniteChartCompilation) (h2 : U7_11a) (h3 : P596.Gap3) : CriticalFK.P1622.Gap5 := by
  intro κ Ω _ _ x T F L hx K W hK hKW _
  refine ⟨fun e => {p | P598.Good .marks x K _ e p}, fun e => ⟨good_measurable hx.1 .marks hK _ e, fun _ h => h⟩, ?_⟩
  exact good_charts h1 h2 h3 hx.1 .marks hK W.isOpen hKW

/-- **Good charts exist on surfaces of every kind.** -/
theorem Gap5_of (h1 : CriticalFK.S48.TreeExists) (h2 : CriticalFK.S48.FanTheorem) (h3 : CriticalFK.I01.PrimaryExtractionExists)
    (h4 : CriticalFK.I01.MosaicLimitsExist) : CriticalFK.P1622.Gap5 :=
  Gap5_of_compiler (P1629.FiniteChartCompilation_of h1 h2 h3 h4) (P1630.U7_11a_of h1 h2) (P1630.Gap3_of h1 h2)

end CriticalFK.P1994
#print axioms CriticalFK.P1994.Gap5_of
