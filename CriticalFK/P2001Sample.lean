import CriticalFK.P1948Repair
import CriticalFK.P2001Same
import CriticalFK.P2001Entry
import CriticalFK.P1858Meas

/-! P2001: `P1948.Gap3` at one sample. The terminal of the block follows one caller a' (`P1374.follow`). The limit cut shows the tree below a', and the first
place shows the core of a'. So a' and a have the same area and the same core, and a' = a (`same_caller`). -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2001
open I01 P1432 P1587 P1768

variable {Ω : Type} [MeasurableSpace Ω]

/-- The first refined piece of a block is the cell of its first entry. -/
theorem first_cell {c : FiniteChartCode} {b : Fin c.blocks} {x : PalmSample} {P : ℝ} {m : MosaicMarks} {d}
    (hd : blockEntry c b x P m 0 = some d) : refinedCell c b x P m (.inl (0,[])) = d.disk.cell := by
  change (((blockEntry c b x P m 0).bind fun d => descendCaller x.2.1 d []).map (·.disk.cell)).getD ∅ = _
  rw [hd]; rfl

/-- **One sample.** -/
theorem block_is_disk {x : RawSurfaceData Ω} {z : Ω × MosaicMarks} {c : FiniteChartCode} {b : Fin c.blocks} {i : ℕ}
    (hr : c.rows[b] = [.terminal i]) {C : ChartCut c} (H : P1761.Sound x z.1)
    (hsub : ∀ a, rawCore (surfaceInput x z.1) a ⊆ spatialUpperLimit fun j => finitePrimaryCell x.primary z.1 j a)
    (hm : ∀ ε : ℝ, 0 < ε → ∃ A : Finset S12.Address, ∀ a, a ∉ A ∧ (∃ v, (x.primary.limit z.1).tree a = .inr v) →
      ∀ y ∈ (x.primary.limit z.1).cell a, ∀ u ∈ (x.primary.limit z.1).cell a, dist y u < ε)
    (hcell : ∀ a ε, 0 < ε → ∀ᶠ j in atTop, ∀ y ∈ finitePrimaryCell x.primary z.1 j a, ∃ w ∈ (x.primary.limit z.1).cell a, dist y w < ε)
    (hside : ∀ a, P1761.Positive (surfaceInput x z.1) a → ∃ i D, P1761.RingOf (surfaceInput x z.1) a i D)
    (hout : ∀ a v, a ≠ [] → a ≠ [0] → (x.primary.limit z.1).tree a = .inr v → v.2.1 = true → 0 < (x.primary.limit z.1).perimeter a →
      Disjoint (interior (rawCore (surfaceInput x z.1) a))
        (spatialUpperLimit fun j => x.primary.placement z.1 j '' flagsOutside (x.primary.finite j z.1) a))
    (hreal : ∀ᶠ j in atTop, c.Realized (x.primary.finite j z.1) (x.primary.scale j) z.2)
    (hcut : Tendsto (fun j => finiteChartCut c (x.primary.finite j z.1) (x.primary.scale j) z.2) atTop (𝓝 C))
    {a : S12.Address} (ha : P1761.Positive (surfaceInput x z.1) a) (he : entryData c b C = diskEntry (surfaceInput x z.1) a)
    (hp : blockPlaces .marks x c b z = diskPlaces (surfaceInput x z.1) a) :
    ∀ᶠ j in atTop, ∃ (d : _) (J : JoinedDisk d.disk.filling.1 d.disk.filling.2),
      finiteCaller (x.primary.finite j z.1) a = some d ∧ d = freshCaller (x.primary.finite j z.1).2.1 d.disk true ∧
      0 < d.disk.filling.1 ∧ d.disk.blue = colourAt (surfaceInput x z.1) a ∧ joinedDisk d.disk.filling.2 = some J ∧
      (blockDiskAt (actualBlockAtom c b (x.primary.finite j z.1) (x.primary.scale j) z.2) 0).1 = d.disk.filling ∧
      actualBlockSeeds c b (x.primary.finite j z.1) (x.primary.scale j) z.2 0 = localizedDiskSeeds (x.primary.finite j z.1).2.1 d.disk J := by
  obtain ⟨ha0,ha1,v,hv,hpos,hper,hsrc⟩ := id ha
  have hv' := P1761.node_of hv
  -- the cut in the limit: a fresh mode, the tree below a
  have e1 : normalMode (C.2.1 (some b) 0) = modeAt (surfaceInput x z.1) a := by
    have := congrFun (congrArg (fun e : EntryData => e.2.1) he) 0
    simpa [entryData, diskEntry] using this
  have hfr : (C.2.1 (some b) 0).1 = true := by
    have h1 : (normalMode (C.2.1 (some b) 0)).1 = true := by
      rw [e1]; simp only [modeAt, hv, Option.map_some, Option.getD_some, fresh_mode hsrc]
    by_contra h
    unfold normalMode at h1
    rw [ite_eq_right h] at h1
    exact h h1
  have e2 : C.2.2 (some b) 0 = P598.treeBelow a (surfaceInput x z.1).1 := by
    have := congrFun (congrArg (fun e : EntryData => e.2.2) he) 0
    have h : normalTree (C.2.1 (some b) 0) (C.2.2 (some b) 0) = P598.treeBelow a (surfaceInput x z.1).1 := by
      simpa [entryData, diskEntry] using this
    rwa [normalTree_fresh _ hfr] at h
  have t1 : Tendsto (fun j => (finiteChartCut c (x.primary.finite j z.1) (x.primary.scale j) z.2).2.2 (some b) 0) atTop
      (𝓝 (C.2.2 (some b) 0)) := by
    have hc : Continuous fun s : ChartCut c => s.2.2 (some b) 0 :=
      (continuous_apply 0).comp ((continuous_apply (some b)).comp (continuous_snd.comp continuous_snd))
    exact (hc.tendsto _).comp hcut
  have t2 : ∀ᶠ j in atTop, ((finiteChartCut c (x.primary.finite j z.1) (x.primary.scale j) z.2).2.1 (some b) 0).1 = true := by
    have hc : Continuous fun s : ChartCut c => (s.2.1 (some b) 0).1 :=
      continuous_fst.comp ((continuous_apply 0).comp ((continuous_apply (some b)).comp (continuous_fst.comp continuous_snd)))
    exact ((hc.tendsto _).comp hcut).eventually ((isOpen_discrete ({true} : Set Bool)).mem_nhds hfr)
  have t3 : ∀ᶠ j in atTop, ∃ v, (finiteChartCut c (x.primary.finite j z.1) (x.primary.scale j) z.2).2.2 (some b) 0 [] = .inr v := by
    have h1 := ((continuous_apply ([] : S12.Address)).tendsto _).comp t1
    rw [e2] at h1
    have h2 : P598.treeBelow a (surfaceInput x z.1).1 [] ∈ range (Sum.inr : S12.PrimaryNode → Unit ⊕ S12.PrimaryNode) := by
      rw [tree_nil hv]; exact mem_range_self _
    filter_upwards [h1.eventually (isOpen_range_inr.mem_nhds h2)] with j ⟨w,hw⟩
    exact ⟨w,hw.symm⟩
  -- the entry of the block, and its name
  have hent : ∀ᶠ j in atTop, ∃ d, blockEntry c b (x.primary.finite j z.1) (x.primary.scale j) z.2 0 = some d ∧ d.fresh = true ∧
      (finiteChartCut c (x.primary.finite j z.1) (x.primary.scale j) z.2).2.2 (some b) 0 =
        callerTree (x.primary.finite j z.1).2.1 d (x.primary.scale j) (pairAreaUnit (x.primary.scale j)) := by
    filter_upwards [t2, t3] with j h1 ⟨w,h2⟩
    exact cut_entry h1 h2
  obtain ⟨q,hq⟩ : ∃ q, (mosaicRequests c.key.requests)[i]? = some q := by
    obtain ⟨j,d,h1,h2,-⟩ := hent.exists
    obtain ⟨q,hq,-⟩ := entry_named hr h1 h2
    exact ⟨q,hq⟩
  have hname : ∀ᶠ j in atTop, ∀ d, blockEntry c b (x.primary.finite j z.1) (x.primary.scale j) z.2 0 = some d → d.fresh = true →
      mosaicCaller (x.primary.finite j z.1) q.address = some d := .of_forall fun j d h1 h2 => by
    obtain ⟨q',hq',h3⟩ := entry_named hr h1 h2
    obtain rfl := Option.some.inj (hq.symm.trans hq')
    exact h3
  -- one caller a' of the limit
  obtain ⟨a',v',hva',hF⟩ := P1374.follow H.fine.base q.address (by
    filter_upwards [hent, hname] with j ⟨d,h1,h2,_⟩ h3
    exact ⟨d,h3 d h1 h2⟩)
  have hev : ∀ᶠ j in atTop, ∃ d, blockEntry c b (x.primary.finite j z.1) (x.primary.scale j) z.2 0 = some d ∧ d.fresh = true ∧
      finiteCaller (x.primary.finite j z.1) a' = some d ∧ mosaicCaller (x.primary.finite j z.1) q.address = some d ∧
      (finiteChartCut c (x.primary.finite j z.1) (x.primary.scale j) z.2).2.2 (some b) 0 =
        callerTree (x.primary.finite j z.1).2.1 d (x.primary.scale j) (pairAreaUnit (x.primary.scale j)) := by
    filter_upwards [hent, hname, hF] with j ⟨d,h1,h2,h3⟩ h4 h5
    exact ⟨d,h1,h2,h5 ▸ h4 d h1 h2,h4 d h1 h2,h3⟩
  -- the same tree
  have e3 : C.2.2 (some b) 0 = P598.treeBelow a' (surfaceInput x z.1).1 := by
    have h2 : Tendsto (fun j => P560.subtree a' (finitePrimary (x.primary.finite j z.1) (x.primary.scale j) (pairAreaUnit (x.primary.scale j))))
        atTop (𝓝 (P598.treeBelow a' (surfaceInput x z.1).1)) := by
      rw [← tree_below]
      exact tendsto_pi_nhds.2 fun e => ((rekey_continuous _).tendsto _).comp (H.labels (P560.below a' e))
    refine tendsto_nhds_unique t1 (h2.congr' ?_)
    filter_upwards [hev] with j ⟨d,_,_,h3,_,h4⟩
    rw [h4, P560.subtree_finitePrimary _ _ _ h3]
  have hn' : P598.nodeAt (surfaceInput x z.1) a' = some v' := by
    unfold P598.nodeAt
    rw [show (surfaceInput x z.1).1 a' = .inr v' from hva']
  have hvv : v.2 = v'.2 := by
    have h4 := congrFun (e2.symm.trans e3) []
    rw [tree_nil hv, tree_nil hn'] at h4
    injection h4 with h4
    exact (Prod.mk.inj h4).2
  have hA : P1160.area (x.primary.limit z.1) a = P1160.area (x.primary.limit z.1) a' := by
    unfold P1160.area P1160.val
    rw [hv', hva']
    change v.2.2.2.2.2.1 = v'.2.2.2.2.2.1
    rw [hvv]
  -- the same core
  have hc (a) : spatialUpperLimit (fun j => finitePrimaryCell x.primary z.1 j a) = rawCore (surfaceInput x z.1) a := (H.upper a).antisymm (hsub a)
  have hcore : rawCore (surfaceInput x z.1) a = rawCore (surfaceInput x z.1) a' := by
    let r := Encodable.encode (.inl (0,[]) : RefineCode)
    have hrr : refineCode r = .inl (0,[]) := by
      unfold refineCode
      rw [Encodable.encodek]; rfl
    have h1 : blockPlaces .marks x c b z r = P591.placesOf (P598.core .marks (surfaceInput x z.1) a') := by
      change P591.placesOf (spatialUpperLimit fun j => gaugePlacement .marks x z.1 j ''
        refinedCell c b (x.primary.finite j z.1) (x.primary.scale j) z.2 (refineCode r)) = _
      rw [P591.gaugePlacement_image, core_eq, ← hc, hrr]
      congr 2
      refine upper_congr ?_
      filter_upwards [hev] with j ⟨d,h1,_,h3,_⟩
      rw [first_cell h1]
      unfold finitePrimaryCell
      rw [h3]
    have h2 : diskPlaces (surfaceInput x z.1) a r = P591.placesOf (P598.core .marks (surfaceInput x z.1) a) := by
      unfold diskPlaces diskPart
      rw [hrr]
      simp only [ite_true, below_nil]
    have h3 := P1858.places_inj (core_closed .marks _ a) (core_closed .marks _ a') (h2.symm.trans ((congrFun hp r).symm.trans h1))
    rw [core_eq, core_eq] at h3
    exact (gaugeMap .marks (surfaceInput x z.1).2.1.1.1).injective.image_injective h3
  -- the core of a has interior points
  have hint : (interior (rawCore (surfaceInput x z.1) a)).Nonempty := by
    obtain ⟨o,D,-,⟨p,hp1,hD⟩,h2,-⟩ := hside a ha
    refine ⟨p,?_⟩
    rw [h2]
    have h3 : IsOpen D := by
      rw [hD]
      exact (isCompact_range (Quot.out (ST3.occurrenceLoop o)).continuous).isClosed.isOpen_compl.connectedComponentIn
    exact interior_maximal subset_closure h3 (hD ▸ mem_connectedComponentIn hp1)
  have hper' : 0 < (x.primary.limit z.1).perimeter a := by
    simpa [PrimaryLimit.perimeter, PrimaryLimit.node, hv', P598.perimOf, P598.sideOf] using hper
  obtain rfl := same_caller H.fine hm hcell ha0 hint (hout a v ha0 ha1 hv' hpos hper') hcore hA
  -- the disk
  have hblue : addressBlue q.address = P598.blueAt (surfaceInput x z.1) a := by
    refine blue_follow H.labels ?_
    filter_upwards [hev] with j ⟨d,_,_,h3,h4,_⟩
    exact ⟨d,h3,h4⟩
  filter_upwards [hev, hreal, H.fine.full a, signs_ev hv' (H.labels a)] with j ⟨d,h1,h2,h3,h4,_⟩ h5 ⟨d',h6,h7⟩ h8
  obtain rfl := Option.some.inj (h3.symm.trans h6)
  obtain ⟨J,k1,k2,k3,k4⟩ := entry_disk (H.bit j) h5 h1 h2 h7
  refine ⟨d,J,h3,?_,h7,?_,k1,k3,k4⟩
  · rw [(h8 d h3).1.trans hpos] at k2; exact k2
  · rw [P595.mosaic_blue h4, hblue, P1948.colour_eq]

end CriticalFK.P2001
#print axioms CriticalFK.P2001.block_is_disk
