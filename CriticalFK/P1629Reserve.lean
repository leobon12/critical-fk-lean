import CriticalFK.P1629Free
import CriticalFK.P874
import CriticalFK.I01DefsTreeCharts

/-! P1629: **a free piece comes for nothing.** If the buffers leave an open set `U` free, every chart code which
is complete and realized at arbitrarily late sizes has a sweep or a terminal outside of all groups
(`FiniteChartCode.HasReservoir`). Reason: `U` contains more disjoint primary disks with a triangle than the
schedule has requests, and a ring slice or a bridge serves one of them at most (`free_piece`). Only the clauses
`Room` of an extraction are used, no law. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1629
open I01 P873 P865

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω}

/-- What is used of an extraction at one sample; the same for random size and for exactly n edges. -/
structure Room (p : PrimaryData Ω) (ω : Ω) : Prop where
  closed : S12.PrefixClosed (p.limit ω).tree
  root : ∃ v, (p.limit ω).tree [] = .inr v
  requests : ∀ (a : S12.Address) (i : ℕ), a ++ [i] ≠ [0] →
    (∃ v, (p.limit ω).tree (a ++ [i]) = .inr v) →
    ∃ (face : Bool) (ε : ℚ) (rank : ℕ), 0 < ε ∧ ∀ᶠ j in atTop, ∃ s e c,
        requestJump (p.finite j ω) a (palmBlue (p.finite j ω)) ε face rank = some (s, e) ∧
        finiteCaller (p.finite j ω) a = some c ∧
        finiteCaller (p.finite j ω) (a ++ [i]) = some (detachedCaller (p.finite j ω).2.1 c e)
  cells : ∀ a ε, 0 < ε → ∀ᶠ j in atTop, ∀ z ∈ finitePrimaryCell p ω j a, ∃ w ∈ (p.limit ω).cell a, dist z w < ε
  nodes : ∀ a, Tendsto (fun j => finitePrimary (p.finite j ω) (p.scale j) (pairAreaUnit (p.scale j)) a)
    atTop (𝓝 ((p.limit ω).tree a))
  fill : ∀ U : Set ST1.Sphere, IsOpen U → U.Nonempty →
    ∃ a, (∃ v, (p.limit ω).tree a = .inr v) ∧ closure ((p.limit ω).cell a) ⊆ U ∧
      0 < (p.limit ω).perimeter a ∧ 0 < (p.limit ω).area a ∧ (p.limit ω).area a < ⊤

/-- A chronological name for every address of the limit tree. -/
theorem Room.name (H : Room p ω) (a : S12.Address) (h : ∃ v, (p.limit ω).tree a = .inr v) :
    ∃ n, ∀ᶠ j in atTop, ∃ c, finiteCaller (p.finite j ω) a = some c ∧ mosaicCaller (p.finite j ω) n = some c := by
  induction a using List.reverseRecOn with
  | nil =>
    obtain ⟨v, hv⟩ := h
    exact ⟨[], (P874.node_limit hv (H.nodes _)).2.mono fun j ⟨c, hc⟩ => ⟨c, hc, P874.root_names.1.trans hc⟩⟩
  | append_singleton a i ih =>
    by_cases h0 : a ++ [i] = [0]
    · rw [h0] at h ⊢
      obtain ⟨v, hv⟩ := h
      exact ⟨[0], (P874.node_limit hv (H.nodes _)).2.mono fun j ⟨c, hc⟩ => ⟨c, hc, P874.root_names.2.trans hc⟩⟩
    · obtain ⟨n, hn⟩ := ih (H.closed a i h)
      obtain ⟨f, ε, r, hε, hj⟩ := H.requests a i h0 h
      refine ⟨n ++ [P874.letter n f ε r], ?_⟩
      filter_upwards [hj, hn] with j ⟨s, e, c, h1, h2, h3⟩ ⟨c', h4, h5⟩
      obtain rfl : c = c' := Option.some.inj (h2.symm.trans h4)
      refine ⟨_, h3, ?_⟩
      rw [P874.mosaicCaller_letter _ f ε r rfl, h5]
      exact P874.descend_one h2 hε h1 rfl

/-- One disk with a triangle in every open set, from some size on. -/
theorem Room.disk (H : Room p ω) {U : Set ST1.Sphere} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ n, ∀ᶠ j in atTop, ∃ c, mosaicCaller (p.finite j ω) n = some c ∧
      p.placement ω j '' c.disk.cell ⊆ U ∧ ∃ t : ST1.Flag (ST4.size (p.finite j ω).1),
        (.inl t : S03.TutteSide (ST1.representative (p.finite j ω).2.1.1.1)) ∈ nameDarts (p.finite j ω) n := by
  obtain ⟨a, ⟨v, hv⟩, hsub, -, har, -⟩ := H.fill U hU hne
  obtain ⟨n, hn⟩ := H.name a ⟨v, hv⟩
  obtain ⟨δ, hδ, hδU⟩ := (isClosed_closure (s := (p.limit ω).cell a)).isCompact.exists_cthickening_subset_open hU hsub
  obtain ⟨hlim, -⟩ := P874.node_limit hv (H.nodes a)
  have hav : (p.limit ω).area a = v.2.2.2.2.2.1 := by
    simp [PrimaryLimit.area, PrimaryLimit.node, hv]
  have hcont : Continuous (fun v : S12.PrimaryNode => v.2.2.2.2.2.1) := by fun_prop
  have hpos := ((hcont.tendsto _).comp hlim).eventually_const_lt (hav ▸ har)
  refine ⟨n, ?_⟩
  filter_upwards [hn, H.cells a δ hδ, hpos] with j ⟨c, hc, hc'⟩ hcell hp
  have hx : P872.Exact c.disk :=
    (P872.state_anti hc' le_rfl (P874.requestState_zero hc') (P874.requestState_zero hc')).1
  refine ⟨c, hc', ?_, ?_⟩
  · intro z hz
    obtain ⟨w, hw, hd⟩ := hcell z (by simp only [finitePrimaryCell, hc]; exact hz)
    exact hδU (Metric.mem_cthickening_of_dist_le _ _ _ _ (subset_closure hw) hd.le)
  · have hcard := hx.good.card_inside (P505.finiteCaller_injective _ _ hc)
    have hvol : S03.diskVolume c.disk.filling.2 ≠ 0 := by
      intro h0
      simp only [Function.comp_apply, finitePrimary, hc, Sum.elim_inr, id, callerNode, h0] at hp
      simp at hp
    obtain ⟨t, ht⟩ := Finset.card_pos.mp (by rw [hcard]; omega : 0 < (Finset.univ.filter
      (fun t : ST1.Flag (ST4.size (p.finite j ω).1) =>
        range (ST1.flagInclusion (ST1.representative (p.finite j ω).2.1.1.1).1.val t) ⊆ c.disk.cell)).card)
    refine ⟨t, ?_⟩
    rw [nameDarts_eq hc']
    exact hx.good.centre_iff ((Finset.mem_filter.mp ht).2 ⟨P874.centre, rfl⟩)

/-- Any number of disjoint nonempty open sets in an open set of the sphere. -/
theorem disjoint_opens {U : Set ST1.Sphere} (hU : IsOpen U) (hne : U.Nonempty) (N : ℕ) :
    ∃ V : Fin N → Set ST1.Sphere, (∀ k, IsOpen (V k) ∧ (V k).Nonempty ∧ V k ⊆ U) ∧
      ∀ k k', k ≠ k' → Disjoint (V k) (V k') := by
  obtain ⟨x, hx⟩ := hne
  have : (𝓝[≠] x).NeBot := by
    induction x using OnePoint.rec with
    | infty => infer_instance
    | coe z => infer_instance
  have hinf : U.Infinite := infinite_of_mem_nhds x (hU.mem_nhds hx)
  obtain ⟨s, hs, hcard⟩ := hinf.exists_subset_card_eq N
  obtain ⟨W, hW, hd⟩ := (s.finite_toSet).t2_separation
  let e := (Finset.equivFinOfCardEq hcard).symm
  refine ⟨fun k => W (e k) ∩ U, fun k => ⟨(hW _).2.inter hU, ⟨e k, (hW _).1, hs (e k).2⟩, inter_subset_right⟩, ?_⟩
  intro k k' hk
  exact (hd (e k).2 (e k').2 fun h => hk (e.injective (Subtype.ext h))).mono inter_subset_left inter_subset_left

/-- **The free piece.** -/
theorem Room.reservoir (H : Room p ω) {B : ℕ} {b : S12.PrivateBuffers B ST1.Sphere} {U : Set ST1.Sphere}
    (hU : IsOpen U) (hne : U.Nonempty) (hb : ∀ a, Disjoint (b.buffer a) U) {h : ℕ} {m : MosaicMarks}
    {c : FiniteChartCode} (hc : ∀ᶠ j in atTop, (finiteRetention p b j ω h m).Complete b ∧
      c.Realized (p.finite j ω) (p.scale j) m ∧ retainedChartCode p b j ω h m = c) : c.HasReservoir := by
  obtain ⟨V, hV, hVd⟩ := disjoint_opens hU hne ((mosaicRequests h).length + 1)
  choose n hn using fun k => H.disk (hV k).1 (hV k).2.1
  obtain ⟨j, ⟨h1, h2, h3⟩, hj⟩ := (hc.and (eventually_all.mpr hn)).exists
  choose d hd hsub t ht using hj
  have hk : c.key.requests = h := by rw [← h3]; rfl
  have hA := adm_of h2.1
  rw [hk] at hA
  have hcentre : ∀ k, p.placement ω j (centreOf (p.finite j ω) (t k)) ∈ V k := fun k => by
    have hx : P872.Exact (d k).disk := (P872.state_anti (hd k) le_rfl (P874.requestState_zero (hd k))
      (P874.requestState_zero (hd k))).1
    have := ht k
    rw [nameDarts_eq (hd k)] at this
    exact hsub k ⟨_, hx.good.range_subset this ⟨P874.centre, rfl⟩, rfl⟩
  obtain ⟨k, i, r, hr, hy, hkind⟩ := free_piece hA (Nat.lt_succ_self _) n (fun k => ⟨_, hd k⟩) t ht
    (fun k k' hkk h0 => by
      have hx : P872.Exact (d k').disk := (P872.state_anti (hd k') le_rfl (P874.requestState_zero (hd k'))
        (P874.requestState_zero (hd k'))).1
      rw [nameDarts_eq (hd k')] at h0
      exact disjoint_left.mp (hVd k k' hkk) (hcentre k)
        (hsub k' ⟨_, hx.good.range_subset h0 ⟨P874.centre, rfl⟩, rfl⟩))
  refine ⟨i, r, by rw [hk]; exact hr, fun g hg hig => ?_, ?_⟩
  · rw [← h3] at hg
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hg
    have ha := of_decide_eq_true (List.mem_filter.mp hig).2
    have h4 := h1.2 i a ha
    have h5 : p.placement ω j (centreOf (p.finite j ω) (t k)) ∈ retainedCell p j ω h m i := by
      have h6 : mosaicPieceAt (p.finite j ω) (p.scale j) h m i =
          some (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i r) := by
        rw [mosaicPieceAt, pieces_get, pieceAt, hr]; rfl
      rw [P537.retainedCell_of_getElem p j ω h m i _ h6]
      exact ⟨_, hy, rfl⟩
    exact disjoint_left.mp (hb a) (h4 (Or.inl h5)) ((hV k).2.2 (hcentre k))
  · rcases hkind with h4 | h4
    · exact Or.inl h4
    · right
      rw [hk]
      cases r <;> simp_all [isTerminal, retainedTerminal]

#print axioms Room.reservoir
end CriticalFK.P1629
