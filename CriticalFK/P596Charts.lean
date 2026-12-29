import CriticalFK.P596Buffers
import CriticalFK.P591Reading
import CriticalFK.P550Support
import CriticalFK.I01StatementsActualSpatial

/-! P596. From charts for deterministic buffers to charts whose blocks cover given
disjoint compact sets in the (random) gauge of the surface. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P596
open I01

/-- What the use of a chart asks for: a split lattice, and for exact sizes a free piece. -/
def GoodCode (κ : SurfaceKind) (c : FiniteChartCode) : Prop :=
  c.Separable ∧ ∀ n, κ = .unit n → c.HasReservoir

/-- Charts of positive mass for all separated buffers which leave some room. -/
def ChartSupply (κ : SurfaceKind) {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) : Prop :=
  ∀ (B : ℕ) (b : S12.PrivateBuffers B ST1.Sphere), b.Separated →
    (interior (reserveRegion b)).Nonempty →
      ∀ᵐ ω ∂p.law, P550.SupportedCharts p b ω (GoodCode κ)

section
variable {Ω : Type} [MeasurableSpace Ω]

theorem blocks_eq {p : PrimaryData Ω} {B : ℕ} {b : S12.PrivateBuffers B ST1.Sphere} {j h : ℕ}
    {ω : Ω} {m : MosaicMarks} {c : FiniteChartCode} (hc : retainedChartCode p b j ω h m = c) :
    c.blocks = B := by
  subst hc
  simp [FiniteChartCode.blocks, retainedChartCode, finiteChartCode, retentionGroups]

theorem region_sub {x : RawSurfaceData Ω} {B : ℕ} {b : S12.PrivateBuffers B ST1.Sphere} {j : ℕ}
    {ω : Ω} {m : MosaicMarks} {c : FiniteChartCode}
    (hc : retainedChartCode x.primary b j ω c.key.requests m = c) (a : Fin B) (i : Fin c.blocks)
    (hi : i.val = a.val) :
    retentionRegion (finiteRetention x.primary b j ω c.key.requests m) a ⊆
      x.primary.placement ω j '' blockRegion c i (x.primary.finite j ω) (x.primary.scale j) m := by
  intro y hy
  obtain ⟨r, hy⟩ := mem_iUnion.1 hy
  obtain ⟨hr, hy⟩ := mem_iUnion.1 hy
  let ps := finiteMosaicPieces (x.primary.finite j ω) (x.primary.scale j) c.key.requests m
  have hy' : ∃ P, ps[r]? = some P ∧ y ∈ x.primary.placement ω j '' (P.cell ∪ P.star) := by
    simp only [finiteRetention, retainedCell, retainedStar, mosaicPieceAt] at hy
    cases hP : ps[r]? with
    | none => simp only [ps] at hP; simp [hP] at hy
    | some P =>
      simp only [ps] at hP
      refine ⟨P, rfl, ?_⟩
      rw [image_union]
      simpa [hP] using hy
  obtain ⟨P, hP, q, hq, rfl⟩ := hy'
  refine mem_image_of_mem _ ?_
  have hlen : r < (mosaicRequests c.key.requests).length := by
    have h1 := (List.getElem?_eq_some_iff.1 hP).1
    have h2 : ps.length = (mosaicRequests c.key.requests).length := by
      simp [ps, finiteMosaicPieces]
    omega
  have hg : c.groups[i.val]?.getD [] = (List.range (mosaicRequests c.key.requests).length).filter
      (fun r => (finiteRetention x.primary b j ω c.key.requests m).assignment r = some a) := by
    have h1 := congrArg FiniteChartCode.groups hc
    change retentionGroups x.primary b j ω c.key.requests m = c.groups at h1
    rw [← h1, hi]
    simp [retentionGroups]
  have hmem : r ∈ c.groups.getD i.val [] := by
    rw [List.getD_eq_getElem?_getD, hg]
    exact List.mem_filter.2 ⟨List.mem_range.2 hlen, by simpa using hr⟩
  obtain ⟨k, hk, hkr⟩ := List.mem_iff_getElem.1 hmem
  refine mem_iUnion.2 ⟨k, ?_⟩
  have : blockPiece c i (x.primary.finite j ω) (x.primary.scale j) m k = some P := by
    simp only [blockPiece, List.getElem?_eq_getElem hk, hkr]
    exact hP
  rw [this]
  exact hq

/-- The block of a patch covers every compact set which lies inside of the protected set. -/
theorem covers_of (g : ReadChart) (x : RawSurfaceData Ω) {B : ℕ}
    {b : S12.PrivateBuffers B ST1.Sphere} {c : FiniteChartCode} {ω : Ω} {m : MosaicMarks}
    (h : ∀ᶠ j in atTop, finiteProtectionCovered x.primary b j ω c.key.requests m ∧
      retainedChartCode x.primary b j ω c.key.requests m = c)
    (a : Fin B) (i : Fin c.blocks) (hi : i.val = a.val) {K : Set ℂ}
    (hK : (gaugeMap g (x.sphere ω).1).symm '' (IGBlueprint.pt '' K) ⊆ interior (b.protection a)) :
    ∃ U, IsOpen U ∧ (IGBlueprint.pt '' K : Set ST1.Sphere) ⊆ U ∧
      ∀ᶠ j in atTop, ¬ ((gaugePlacement g x ω j '' P591.uncovered c i (x.primary.finite j ω)
        (x.primary.scale j) m) ∩ U).Nonempty := by
  refine ⟨(gaugeMap g (x.sphere ω).1).symm ⁻¹' interior (b.protection a),
    isOpen_interior.preimage (gaugeMap g (x.sphere ω).1).symm.continuous, image_subset_iff.1 hK, ?_⟩
  filter_upwards [h] with j hj
  rintro ⟨_, ⟨q, hq, rfl⟩, hU⟩
  obtain ⟨t, ht, hqt⟩ := mem_iUnion₂.1 hq
  have h1 : x.primary.placement ω j q ∈ interior (b.protection a) := by
    have h2 : (gaugeMap g (x.sphere ω).1).symm (gaugePlacement g x ω j q) ∈ interior (b.protection a) := hU
    simpa [gaugePlacement] using h2
  obtain ⟨s, rfl⟩ := hqt
  have h3 := hj.1 a t ⟨_, ⟨s, rfl⟩, interior_subset h1⟩
  refine ht ?_
  rintro _ ⟨s', rfl⟩
  obtain ⟨q', hq', he⟩ := region_sub hj.2 a i hi (h3 ⟨s', rfl⟩)
  exact (x.primary.placement ω j).injective he ▸ hq'

/-- (K45; proof of `P595Test`.) If the retention is complete and has the groups of the chart, every piece near the inner compact is in the block. -/
theorem piecesNear_of (g : ReadChart) (x : RawSurfaceData Ω) {B : ℕ}
    {b : S12.PrivateBuffers B ST1.Sphere} {c : FiniteChartCode} {ω : Ω} {m : MosaicMarks}
    (h : ∀ᶠ j in atTop, (finiteRetention x.primary b j ω c.key.requests m).Complete b ∧
      retainedChartCode x.primary b j ω c.key.requests m = c)
    (a : Fin B) (i : Fin c.blocks) (hi : i.val = a.val) {K : Set ℂ}
    (hK : (gaugeMap g (x.sphere ω).1).symm '' (IGBlueprint.pt '' K) ⊆ interior (b.protection a)) :
    PiecesNear g x c i K (ω,m) := by
  let G := (gaugeMap g (x.sphere ω).1).symm
  refine ⟨{w | G (IGBlueprint.pt w) ∈ interior (b.protection a)},
    isOpen_interior.preimage (G.continuous.comp OnePoint.continuous_coe),
    fun w hw => hK ⟨_,⟨w,hw,rfl⟩,rfl⟩, ?_⟩
  filter_upwards [h] with j hj r p hp hne
  obtain ⟨_, ⟨q, hq, rfl⟩, w, hw, he⟩ := hne
  have h1 : x.primary.placement ω j q ∈ b.protection a := by
    refine interior_subset ?_
    have h2 : G (gaugePlacement g x ω j q) ∈ interior (b.protection a) := by rw [← he]; exact hw
    simpa [G, gaugePlacement] using h2
  have h3 : (finiteRetention x.primary b j ω c.key.requests m).assignment r = some a := by
    refine hj.1.1 r a ⟨_, ?_, h1⟩
    have h4 : mosaicPieceAt (x.primary.finite j ω) (x.primary.scale j) c.key.requests m r = some p := hp
    simp only [finiteRetention, retainedCell, retainedStar, h4, Option.map_some, Option.getD_some]
    rw [← image_union]
    exact mem_image_of_mem _ hq
  have hlen : r < (mosaicRequests c.key.requests).length := by
    have h1 := (List.getElem?_eq_some_iff.1 hp).1
    simpa [finiteMosaicPieces] using h1
  have hg : c.groups[i.val]?.getD [] = (List.range (mosaicRequests c.key.requests).length).filter
      (fun r => (finiteRetention x.primary b j ω c.key.requests m).assignment r = some a) := by
    have h1 := congrArg FiniteChartCode.groups hj.2
    change retentionGroups x.primary b j ω c.key.requests m = c.groups at h1
    rw [← h1, hi]
    simp [retentionGroups]
  rw [List.getD_eq_getElem?_getD, hg]
  exact List.mem_filter.2 ⟨List.mem_range.2 hlen, by simpa using h3⟩

/-- The block of a patch protects every compact set which lies inside of the protected set: complete retention gives `PiecesNear` (K45). -/
theorem protects_of (g : ReadChart) (x : RawSurfaceData Ω) {B : ℕ}
    {b : S12.PrivateBuffers B ST1.Sphere} {c : FiniteChartCode} {ω : Ω} {m : MosaicMarks}
    (h : ∀ᶠ j in atTop, (finiteRetention x.primary b j ω c.key.requests m).Complete b ∧
      finiteProtectionCovered x.primary b j ω c.key.requests m ∧
      retainedChartCode x.primary b j ω c.key.requests m = c)
    (a : Fin B) (i : Fin c.blocks) (hi : i.val = a.val) {K : Set ℂ}
    (hK : (gaugeMap g (x.sphere ω).1).symm '' (IGBlueprint.pt '' K) ⊆ interior (b.protection a)) :
    BlockProtects g x c i K (ω,m) :=
  (P591.protects_iff_open g x c i K (ω,m)).2
    ⟨covers_of g x (h.mono fun _ h => h.2) a i hi hK,piecesNear_of g x (h.mono fun _ h => ⟨h.1,h.2.2⟩) a i hi hK⟩

theorem stable_of {p : PrimaryData Ω} {c : FiniteChartCode} {ω : Ω} {m : MosaicMarks}
    (h : ∀ᶠ j in atTop, c.Realized (p.finite j ω) (p.scale j) m) :
    ∃ bound, (ω,m) ∈ stableChartEvent p c bound := by
  refine ⟨m.2.sum, h.mono fun j hj => ⟨⟨hj.1.1, fun i hi => ?_⟩, hj⟩⟩
  exact List.single_le_sum (fun _ _ => Nat.zero_le _) i hi

/-- At almost every sample there are one chart and different blocks which cover the given
disjoint compact sets, with positive mass of the marks. -/
theorem covering_charts {κ : SurfaceKind} {x : RawSurfaceData Ω} (hs : ChartSupply κ x.primary)
    (g : ReadChart) {n : ℕ} {K : Fin n → Set ℂ} (hK : ∀ i, IsCompact (K i))
    (hd : Pairwise fun i l => Disjoint (K i) (K l)) :
    ∀ᵐ ω ∂x.primary.law, ∃ (c : FiniteChartCode) (β : Fin n → Fin c.blocks), GoodCode κ c ∧
      Function.Injective β ∧ mosaicMarkLaw {m | (ω,m) ∈ ⋃ bound, stableChartEvent x.primary c bound ∧
        ∀ i, BlockProtects g x c (β i) (K i) (ω,m)} ≠ 0 := by
  have h1 : ∀ᵐ ω ∂x.primary.law, ∀ A : BufferIndex ST1.Sphere n,
      P550.SupportedCharts x.primary A.buffers ω (GoodCode κ) :=
    ae_all_iff.2 fun A => hs n A.buffers A.separated A.room
  filter_upwards [h1] with ω h1
  let G := gaugeMap g (x.sphere ω).1
  have hcomp : ∀ i, IsCompact (G.symm '' (IGBlueprint.pt '' K i)) := fun i =>
    ((hK i).image OnePoint.continuous_coe).image G.symm.continuous
  have hdis : Pairwise fun i l => Disjoint (G.symm '' (IGBlueprint.pt '' K i))
      (G.symm '' (IGBlueprint.pt '' K l)) := fun i l hil =>
    (disjoint_image_iff G.symm.injective).2 ((disjoint_image_iff OnePoint.coe_injective).2 (hd hil))
  have hfree : ∀ i, G.symm (OnePoint.infty : ST1.Sphere) ∉ G.symm '' (IGBlueprint.pt '' K i) := by
    rintro i ⟨_, ⟨w, _, rfl⟩, he⟩
    exact OnePoint.coe_ne_infty w (G.symm.injective he)
  obtain ⟨A, hA⟩ := exists_buffers hcomp hdis hfree
  obtain ⟨h, E, _, hpos, H⟩ := h1 A
  let D : FiniteChartCode → Set MosaicMarks := fun c => {m | GoodCode κ c ∧ c.key.requests = h ∧
    ∀ᶠ j in atTop, (finiteRetention x.primary A.buffers j ω h m).Complete A.buffers ∧
      finiteProtectionCovered x.primary A.buffers j ω h m ∧
      c.Realized (x.primary.finite j ω) (x.primary.scale j) m ∧
      retainedChartCode x.primary A.buffers j ω h m = c}
  have hE : E ⊆ ⋃ c, D c := by
    intro m hm
    obtain ⟨c, hc, _, _, hj⟩ := H m hm
    exact mem_iUnion.2 ⟨c, hc, P550.stable_code_requests _ _ ω h m c (hj.mono fun _ h => h.2.2.2),
      hj⟩
  obtain ⟨c, hc⟩ : ∃ c, mosaicMarkLaw (D c) ≠ 0 := by
    by_contra hn
    push Not at hn
    exact hpos.1.ne' (measure_mono_null hE (measure_iUnion_null hn))
  obtain ⟨m₀, hm₀⟩ := nonempty_of_measure_ne_zero hc
  obtain ⟨j₀, hj₀⟩ := hm₀.2.2.exists
  have hB : c.blocks = n := blocks_eq hj₀.2.2.2
  refine ⟨c, Fin.cast hB.symm, hm₀.1, Fin.cast_injective _, fun h0 => hc (measure_mono_null ?_ h0)⟩
  rintro m ⟨_, hr, hj⟩
  subst hr
  exact ⟨mem_iUnion.2 (stable_of (hj.mono fun _ h => h.2.2.1)), fun i =>
    protects_of g x (hj.mono fun _ h => ⟨h.1, h.2.1, h.2.2.2⟩) i _ rfl (hA i)⟩

end

#print axioms covering_charts

end CriticalFK.P596
