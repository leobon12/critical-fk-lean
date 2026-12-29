import CriticalFK.P1587Cells
import CriticalFK.P1587Support
import CriticalFK.K14Disk

/-! P1587: at one sample, the places which the disk chart shows are those of the caller, and the chart protects K.
The two geometric facts about the limit are hypotheses here: `LimitCells` and `OutsideStaysOut`. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1587
open I01 P865 P872 P873

/-- The limit of the finite cells of a caller is not larger than the core. -/
def LimitCells : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface .free x → ∀ᵐ ω ∂x.primary.law, ∀ a,
    spatialUpperLimit (fun j => finitePrimaryCell x.primary ω j a) ⊆ rawCore (surfaceInput x ω) a

/-- The flags outside of a positive caller do not come into the interior of its core. -/
def OutsideStaysOut : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface .free x → ∀ᵐ ω ∂x.primary.law, ∀ a v,
    a ≠ [] → a ≠ [0] → (x.primary.limit ω).tree a = .inr v → v.2.1 = true → 0 < (x.primary.limit ω).perimeter a →
      Disjoint (interior (rawCore (surfaceInput x ω) a))
        (spatialUpperLimit fun j => x.primary.placement ω j '' flagsOutside (x.primary.finite j ω) a)

theorem upper_mono {A B : ℕ → Set ST1.Sphere} (h : ∀ᶠ j in atTop, A j ⊆ B j) :
    spatialUpperLimit A ⊆ spatialUpperLimit B := by
  obtain ⟨n,hn⟩ := eventually_atTop.1 h
  intro z hz
  refine mem_iInter.2 fun k => ?_
  refine closure_mono (iUnion₂_subset fun j hj => ?_) (mem_iInter.1 hz (max n k))
  exact (hn j (le_of_max_le_left hj)).trans (subset_biUnion_of_mem (u := B) (show j ≥ k from le_of_max_le_right hj))

theorem upper_congr {A B : ℕ → Set ST1.Sphere} (h : ∀ᶠ j in atTop, A j = B j) :
    spatialUpperLimit A = spatialUpperLimit B :=
  (upper_mono (h.mono fun _ h => h.subset)).antisymm (upper_mono (h.mono fun _ h => h.symm.subset))

theorem upper_empty : spatialUpperLimit (fun _ => ∅) = ∅ := by
  refine eq_empty_of_forall_notMem fun z hz => ?_
  have := mem_iInter.1 hz 0
  simp at this

section Sample
variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {ω : Ω} {a n : S12.Address}

theorem core_below (hc : ∀ a, spatialUpperLimit (fun j => finitePrimaryCell x.primary ω j a) =
    rawCore (surfaceInput x ω) a) (a e : S12.Address) (g : ReadChart) :
    P598.core g (surfaceInput x ω) (P598.below' a e) ⊆ P598.core g (surfaceInput x ω) a := by
  rw [core_eq, core_eq, ← hc, ← hc]
  exact image_mono (upper_mono (.of_forall fun j => cell_below _ _ _ _ _))

theorem part_subset (hc : ∀ a, spatialUpperLimit (fun j => finitePrimaryCell x.primary ω j a) =
    rawCore (surfaceInput x ω) a) (r : ℕ) :
    diskPart (surfaceInput x ω) a r ⊆ P598.core .marks (surfaceInput x ω) a := by
  unfold diskPart
  rcases refineCode r with ⟨k,e⟩ | ⟨k,s,t⟩
  · dsimp only; split_ifs
    · exact core_below hc a e _
    · exact empty_subset _
  · dsimp only; split_ifs
    · exact subset_rfl
    · exact empty_subset _

/-- The refined pieces of the chart show the callers below a. -/
theorem places_eq (hc : ∀ a, spatialUpperLimit (fun j => finitePrimaryCell x.primary ω j a) =
      rawCore (surfaceInput x ω) a)
    {c : FiniteChartCode} {i : ℕ} (hr : c.rows = [[.terminal i]]) (hg : c.groups = [[i]])
    (hi : (P865.reqs c)[i]? = some (.terminal n .start)) (hF : Follow x.primary ω n a)
    (hpos : ∀ᶠ j in atTop, ∀ d, finiteCaller (x.primary.finite j ω) a = some d → d.positive = true)
    (b : Fin c.blocks) (m : MosaicMarks) :
    blockPlaces .marks x c b (ω,m) = diskPlaces (surfaceInput x ω) a := by
  have key : ∀ r, spatialUpperLimit (fun j => gaugePlacement .marks x ω j ''
      refinedCell c b (x.primary.finite j ω) (x.primary.scale j) m (refineCode r)) =
        diskPart (surfaceInput x ω) a r := by
    intro r
    rw [P591.gaugePlacement_image]
    unfold diskPart
    rcases refineCode r with ⟨k,e⟩ | ⟨k,s,t⟩
    · dsimp only
      split_ifs with hk
      · rw [core_eq, ← hc]
        congr 1
        refine upper_congr ?_
        filter_upwards [hF, hpos] with j ⟨d,h1,h2⟩ h3
        rw [refined_cells hr hg hi h2 (h3 d h1)]
        simp only [hk, ite_true]
        exact descend_cell _ _ _ _ h1
      · rw [upper_congr (B := fun _ => ∅), upper_empty, image_empty]
        filter_upwards [hF, hpos] with j ⟨d,h1,h2⟩ h3
        rw [refined_cells hr hg hi h2 (h3 d h1)]
        simp only [hk, ite_false, image_empty]
    · dsimp only
      split_ifs with hk
      · rw [core_eq, ← hc]
        congr 1
        refine upper_congr ?_
        filter_upwards [hF, hpos] with j ⟨d,h1,h2⟩ h3
        rw [refined_cells hr hg hi h2 (h3 d h1)]
        simp only [hk, ite_true]
        unfold finitePrimaryCell
        rw [h1]
      · rw [upper_congr (B := fun _ => ∅), upper_empty, image_empty]
        filter_upwards [hF, hpos] with j ⟨d,h1,h2⟩ h3
        rw [refined_cells hr hg hi h2 (h3 d h1)]
        simp only [hk, ite_false, image_empty]
  funext r l
  exact congrFun (congrArg P591.placesOf (key r)) l

theorem places_inside (hc : ∀ a, spatialUpperLimit (fun j => finitePrimaryCell x.primary ω j a) =
      rawCore (surfaceInput x ω) a) {U : Window}
    (h : P598.core .marks (surfaceInput x ω) a ⊆ pt '' (U : Set ℂ)) :
    P598.PlacesInside (U : Set ℂ) (diskPlaces (surfaceInput x ω) a) := by
  obtain ⟨l,hl,h0⟩ := (inside_iff (core_closed .marks (surfaceInput x ω) a)
    (OnePoint.isOpenEmbedding_coe.isOpenMap _ U.isOpen)).1 h
  refine ⟨l,hl,fun r _ => ?_⟩
  simp only [P591.placesOf, decide_eq_false_iff_not] at h0
  simp only [diskPlaces, P591.placesOf, decide_eq_false_iff_not]
  exact fun hne => h0 (hne.mono (inter_subset_inter_left _ (part_subset hc r)))

/-- No other piece of the schedule comes near K (K45): such a piece with its star is near the flags outside of the disk, and flags are small. -/
theorem pieces_near {K : Set ℂ} (hK : IsCompact K)
    (hout : Disjoint (interior (rawCore (surfaceInput x ω) a))
      (spatialUpperLimit fun j => x.primary.placement ω j '' flagsOutside (x.primary.finite j ω) a))
    (h1 : pt '' K ⊆ gaugeMap .marks (x.sphere ω).1 '' interior (rawCore (surfaceInput x ω) a))
    (hfl : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ t q q', dist (x.primary.placement ω j (ST1.flagInclusion _ t q))
      (x.primary.placement ω j (ST1.flagInclusion _ t q')) < ε)
    {c : FiniteChartCode} {i : ℕ} (hg : c.groups = [[i]]) {n' : S12.Address} {i₀ : ℕ} (hS : Sched (P865.reqs c) i n n' i₀)
    (hF : Follow x.primary ω n a) (b : Fin c.blocks) (hb : b.val = 0) {m : MosaicMarks}
    (hadm : eventuallyAdmissible x.primary ω c.key.requests m) : PiecesNear .marks x c b K (ω,m) := by
  set f := gaugeMap .marks (x.sphere ω).1 with hf
  have hC : IsCompact (f.symm '' (pt '' K)) := (hK.image OnePoint.continuous_coe).image f.symm.continuous
  have hsub : f.symm '' (pt '' K) ⊆ interior (rawCore (surfaceInput x ω) a) := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨w, hw, rfl⟩ := h1 hz
    rwa [f.symm_apply_apply]
  obtain ⟨U, hU, hCU, hev⟩ := (P591.disjoint_upperLimit_iff _ _ hC).1 (hout.mono_left hsub)
  obtain ⟨δ, hδ, hδU⟩ := hC.exists_thickening_subset_open hU hCU
  refine ⟨pt ⁻¹' (f '' Metric.thickening (δ/2) (f.symm '' (pt '' K))),
    (f.isOpenMap _ Metric.isOpen_thickening).preimage OnePoint.continuous_coe, fun z hz =>
      ⟨f.symm (pt z), Metric.self_subset_thickening (half_pos hδ) _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩, f.apply_symm_apply _⟩, ?_⟩
  filter_upwards [hev, hfl _ (half_pos hδ), hF, hadm] with j h2 h3 ⟨d, h4, h5⟩ h6 k p hp hne
  have hgi : c.groups.getD b.val [] = [i] := by rw [hg, hb]; rfl
  rw [hgi, List.mem_singleton]
  by_contra hk
  obtain ⟨_, ⟨y, hy, rfl⟩, w, ⟨u, hu, hu'⟩, hw⟩ := hne
  have e : u = x.primary.placement ω j y := f.injective (hu'.trans hw)
  obtain ⟨t, s, s', rfl, hs'⟩ := region_outside hS h6 h5 h4 hp hk hy
  refine h2 ⟨_, mem_image_of_mem _ hs', hδU ?_⟩
  obtain ⟨v, hv, hd⟩ := Metric.mem_thickening_iff.1 (e ▸ hu)
  refine Metric.mem_thickening_iff.2 ⟨v, hv, ?_⟩
  have := dist_triangle (x.primary.placement ω j (ST1.flagInclusion _ t s')) (x.primary.placement ω j (ST1.flagInclusion _ t s)) v
  linarith [h3 t s' s]

/-- The chart protects K. -/
theorem protects {K : Set ℂ} (hK : IsCompact K)
    (hout : Disjoint (interior (rawCore (surfaceInput x ω) a))
      (spatialUpperLimit fun j => x.primary.placement ω j '' flagsOutside (x.primary.finite j ω) a))
    (hroom : ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ K, pt '' Metric.closedBall z δ ⊆ P598.core .marks (surfaceInput x ω) a)
    {c : FiniteChartCode} {i : ℕ} (hr : c.rows = [[.terminal i]]) (hg : c.groups = [[i]])
    (hfl : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ t q q', dist (x.primary.placement ω j (ST1.flagInclusion _ t q))
      (x.primary.placement ω j (ST1.flagInclusion _ t q')) < ε)
    {n' : S12.Address} {i₀ : ℕ} (hS : Sched (P865.reqs c) i n n' i₀) (hF : Follow x.primary ω n a)
    (b : Fin c.blocks) (m : MosaicMarks) (hadm : eventuallyAdmissible x.primary ω c.key.requests m) :
    BlockProtects .marks x c b K (ω,m) := by
  have hi := hS.terminal
  have hb : b.val = 0 := by
    have h1 : c.blocks = 1 := by change c.rows.length = 1; rw [hr]; rfl
    have := b.2; omega
  have hC : IsCompact (pt '' K : Set ST1.Sphere) := hK.image OnePoint.continuous_coe
  rw [P591.protects_iff_open, ← P591.disjoint_upperLimit_iff _ _ hC, P591.gaugePlacement_image]
  obtain ⟨l,hl,hl'⟩ := (room_iff hK _).1 hroom
  have h1 : pt '' K ⊆ gaugeMap .marks (x.sphere ω).1 '' interior (rawCore (surfaceInput x ω) a) := by
    rw [Homeomorph.image_interior]
    exact hl.trans (interior_maximal hl' (P591.ballUnion_open l))
  refine ⟨?_,pieces_near hK hout h1 hfl hg hS hF b hb hadm⟩
  refine Disjoint.mono h1 (image_mono (upper_mono ?_))
    ((disjoint_image_iff (gaugeMap .marks (x.sphere ω).1).injective).2 hout)
  filter_upwards [hF] with j ⟨d,h2,h3⟩
  exact image_mono (uncovered_subset hr hg hi h3 h2 b)

end Sample

end CriticalFK.P1587
#print axioms CriticalFK.P1587.places_eq
#print axioms CriticalFK.P1587.pieces_near
#print axioms CriticalFK.P1587.protects
