import CriticalFK.P2173Nest
import CriticalFK.P2173Near
import CriticalFK.P2151Plan
import CriticalFK.P2071Block

/-! P2173: **`P2151.Gap5`** (free slots). A slice outside of the block J has near its point y (`Airy`) more inner slots than there are slots with a role. A piece of J which uses one of them lies in the disk behind the ring (`use_behind`). If a piece does this
at arbitrarily late sizes, then its limit lies in `behind`, as cells converge; so it misses y, and late it is not near y. No names, no buffers, no links are used. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2173
open I01
open P1548 (Airy behind)
open P2071 (rawAt pieceAt_raw)

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {ω : Ω} {m : MosaicMarks}

theorem cell_of {h i j : ℕ} {q : MosaicPiece (x.primary.finite j ω)} (hq : (finiteMosaicPieces (x.primary.finite j ω) (x.primary.scale j) h m)[i]? = some q) :
    retainedCell x.primary j ω h m i = x.primary.placement ω j '' q.cell := by
  unfold retainedCell mosaicPieceAt; rw [hq]; rfl

/-- The disk behind the ring, before the chart is applied. -/
def rawBehind (x : RawSurfaceData Ω) (h : ℕ) (ω : Ω) (m : MosaicMarks) (i : ℕ) : Set ST1.Sphere :=
  spatialUpperLimit fun j => x.primary.placement ω j '' (((finiteMosaicPieces (x.primary.finite j ω) (x.primary.scale j) h m)[i]?).map Inside).getD ∅

theorem behind_raw {h i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests h)[i]? = some r) : behind x h (ω,m) i = gaugeMap .marks (x.sphere ω).1 '' rawBehind x h ω m i := by
  unfold rawBehind
  rw [← P591.gaugePlacement_image]
  have hp : ∀ j, (finiteMosaicPieces (x.primary.finite j ω) (x.primary.scale j) h m)[i]? = some (readMosaicPiece (x.primary.finite j ω) (x.primary.scale j) (mosaicRequests h) m i r) := fun j => by
    rw [P874.pieces_get, hi]; rfl
  unfold behind
  rw [hi]
  cases r with
  | central t u => simp only [hp, P1995.callerAt, Inside, P865.request_eq, Option.map_some, Option.getD_some]
  | _ => 
    simp only [hp, P1995.jumpAt, Inside, P865.request_eq, Option.map_some, Option.getD_some, Option.bind_some]

/-- If a piece lies in the disk at arbitrarily late sizes, its limit does. -/
theorem limit_sub {A B : ℕ → Set ST1.Sphere} (hA : SpatialSetLimit A (spatialUpperLimit A)) (h : ∃ᶠ j in atTop, A j ⊆ B j) : spatialUpperLimit A ⊆ spatialUpperLimit B := by
  intro u hu
  refine mem_iInter.2 fun k => Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨j,j1,j2,j3⟩ := (h.and_eventually ((hA ε hε).and (eventually_ge_atTop k))).exists
  obtain ⟨y,hy,hd⟩ := j2.2 u hu
  exact ⟨y,mem_iUnion₂.2 ⟨j,j3,j1 hy⟩,by rwa [dist_comm]⟩

/-- **One good point.** -/
theorem free_at (S : P1867.Seen x.primary ω) (g : P1819.Fit x.primary ω m) {c : FiniteChartCode} (hR : ∀ᶠ j in atTop, c.Realized (x.primary.finite j ω) (x.primary.scale j) m)
    (hL : ∀ i < (mosaicRequests c.key.requests).length, SpatialSetLimit (fun j => retainedCell x.primary j ω c.key.requests m i) (rawAt x c.key.requests ω m i))
    {J : List ℕ} (hb : c.blocks = 1) (hg : c.groups = [J]) (hA : Airy x c.key.requests J (ω,m)) : ∀ᶠ j in atTop, P1629.Free c (x.primary.finite j ω) (x.primary.scale j) m := by
  have hl : P1311.Legal x.primary ω m c.key.requests := hR.mono fun j hj => hj.1.2.1
  have hgr : ∀ b : Fin c.blocks, c.groups[b.val]?.getD [] = J := fun b => by
    have := b.2
    rw [hg, show b.val = 0 by omega]; rfl
  -- one slice
  have key : ∀ i r, (mosaicRequests c.key.requests)[i]? = some r → r.isChunk = true → i ∉ J → ∀ᶠ j in atTop, ∃ p s, (finiteMosaicPieces (x.primary.finite j ω) (x.primary.scale j) c.key.requests m)[i]? = some p ∧
      s ∈ P875.sliceLabels p false ∧ ¬ P1630.Taboo c (x.primary.finite j ω) (x.primary.scale j) m s ∧
      ∀ k ∈ J, ∀ q, (finiteMosaicPieces (x.primary.finite j ω) (x.primary.scale j) c.key.requests m)[k]? = some q → ¬ P1629.Uses q s := by
    intro i r hi hr hiJ
    have hil := (List.getElem?_eq_some_iff.1 hi).1
    have hp : ∀ j, (finiteMosaicPieces (x.primary.finite j ω) (x.primary.scale j) c.key.requests m)[i]? = some (readMosaicPiece (x.primary.finite j ω) (x.primary.scale j) (mosaicRequests c.key.requests) m i r) := fun j => by
      rw [P874.pieces_get, hi]; rfl
    obtain ⟨y,hy,hyJ⟩ := hA i r hi hr hiJ
    rw [pieceAt_raw] at hy
    obtain ⟨u,hu,rfl⟩ := hy
    -- pieces which use slots at late sizes miss the point
    have hk : ∀ k ∈ J, ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ j in atTop, ∀ q, (finiteMosaicPieces (x.primary.finite j ω) (x.primary.scale j) c.key.requests m)[k]? = some q →
        q.cell ⊆ Inside (readMosaicPiece (x.primary.finite j ω) (x.primary.scale j) (mosaicRequests c.key.requests) m i r) → ∀ z ∈ q.cell, ε ≤ dist (x.primary.placement ω j z) u := by
      intro k hkJ
      by_cases hfr : ∃ᶠ j in atTop, retainedCell x.primary j ω c.key.requests m k ⊆ x.primary.placement ω j '' (((finiteMosaicPieces (x.primary.finite j ω) (x.primary.scale j) c.key.requests m)[i]?).map Inside).getD ∅
      · by_cases hkl : k < (mosaicRequests c.key.requests).length
        · have h1 : rawAt x c.key.requests ω m k ⊆ rawBehind x c.key.requests ω m i := limit_sub (hL k hkl) hfr
          have h2 : u ∉ rawAt x c.key.requests ω m k := fun h => hyJ k hkJ (by rw [pieceAt_raw, behind_raw hi]; exact image_mono h1) (by rw [pieceAt_raw]; exact mem_image_of_mem _ h)
          obtain ⟨ε,hε,h3⟩ := Metric.isOpen_iff.1 (P2071.rawAt_closed (x := x) (ω := ω) (m := m) c.key.requests k).isOpen_compl u h2
          refine ⟨ε / 2,half_pos hε,?_⟩
          filter_upwards [hL k hkl (ε / 2) (half_pos hε)] with j j1 q hq _ z hz
          by_contra hn
          obtain ⟨w,hw,hd⟩ := j1.1 (x.primary.placement ω j z) (by rw [cell_of hq]; exact mem_image_of_mem _ hz)
          refine h3 (Metric.mem_ball.2 ?_) hw
          linarith [dist_triangle w (x.primary.placement ω j z) u, dist_comm w (x.primary.placement ω j z), not_le.1 hn]
        · refine ⟨1,one_pos,.of_forall fun j q hq => ?_⟩
          exact absurd (List.getElem?_eq_some_iff.1 (P1685.piece_read hq).1).1 hkl
      · refine ⟨1,one_pos,?_⟩
        filter_upwards [not_frequently.1 hfr] with j j1 q hq hsub
        exact absurd (by rw [cell_of hq, hp j]; exact image_mono hsub) j1
    choose! ε ε1 ε2 using hk
    obtain ⟨δ,δ1,δ2⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ k ∈ J, δ ≤ ε k := by
      clear ε2 hyJ hiJ hA hgr hg
      induction J with
      | nil => exact ⟨1,one_pos,by simp⟩
      | cons k J ih =>
        obtain ⟨δ,h1,h2⟩ := ih fun k hk => ε1 k (List.mem_cons_of_mem _ hk)
        refine ⟨min δ (ε k),lt_min h1 (ε1 k List.mem_cons_self),fun k' hk' => ?_⟩
        rcases List.mem_cons.1 hk' with rfl | hk'
        · exact min_le_right _ _
        · exact (min_le_left _ _).trans (h2 k' hk')
    have hall : ∀ᶠ j in atTop, ∀ k ∈ J, ∀ q, (finiteMosaicPieces (x.primary.finite j ω) (x.primary.scale j) c.key.requests m)[k]? = some q →
        q.cell ⊆ Inside (readMosaicPiece (x.primary.finite j ω) (x.primary.scale j) (mosaicRequests c.key.requests) m i r) → ∀ z ∈ q.cell, ε k ≤ dist (x.primary.placement ω j z) u :=
      (eventually_all_finite J.finite_toSet).2 ε2
    have hnear : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∃ y ∈ (readMosaicPiece (x.primary.finite j ω) (x.primary.scale j) (mosaicRequests c.key.requests) m i r).cell, dist (x.primary.placement ω j y) u < ε := by
      intro ε hε
      filter_upwards [hL i hil ε hε] with j j1
      obtain ⟨z,hz,hd⟩ := j1.2 u hu
      rw [cell_of (hp j)] at hz
      obtain ⟨y,hy,rfl⟩ := hz
      exact ⟨y,hy,hd⟩
    filter_upwards [hR,hall,slots_near S g hl hi hr hnear δ1 (P1685.bound c)] with j j1 j2 ⟨a,b,a1,b1,j3,j4⟩
    obtain ⟨T,t1,t2⟩ := P1685.taboo_bound c _ _ _ j1
    have hreq := P865.request_eq (x := x.primary.finite j ω) (P := x.primary.scale j) (q := mosaicRequests c.key.requests) (m := m) i r
    obtain ⟨f1,-,f3⟩ := P1685.chunk_data (hp j) (j1.1.2.1 _ (List.mem_of_getElem? (hp j))) (by rw [hreq]; exact hr)
    -- a slot without a role near the point
    have hnd : (((P1867.panelAt x.primary ω m c.key.requests i r j).interface a b false).map Prod.fst).Nodup := by
      unfold RingPanel.interface
      rw [List.zipIdx_map_fst]
      exact List.Nodup.filterMap (fun k k' v h1 h2 => f1.same h1 h2) ((List.nodup_finRange _).filter _)
    obtain ⟨s,hs,hsT⟩ : ∃ s ∈ ((P1867.panelAt x.primary ω m c.key.requests i r j).interface a b false).map Prod.fst, s ∉ T := by
      by_contra hn
      push Not at hn
      have h1 := Finset.card_le_card (s := (((P1867.panelAt x.primary ω m c.key.requests i r j).interface a b false).map Prod.fst).toFinset) (t := T) fun s hs => hn s (List.mem_toFinset.1 hs)
      rw [List.toFinset_card_of_nodup hnd, List.length_map] at h1
      omega
    obtain ⟨o,o1,o2,o3,o4⟩ := iface_mem.1 hs
    have hsl : s ∈ P875.sliceLabels (readMosaicPiece (x.primary.finite j ω) (x.primary.scale j) (mosaicRequests c.key.requests) m i r) false := P1685.slice_mem.2 ⟨o,a1.trans o1,o2.trans_le b1,o3,o4⟩
    refine ⟨_,s,hp j,hsl,fun h => hsT (t2 s h),fun k hkJ q hq hU => ?_⟩
    obtain ⟨h1,h2⟩ := use_behind j1.1 (hp j) (by rw [hreq]; exact hr) hsl (fun h => hiJ (h ▸ hkJ)) hq hU
    obtain ⟨z,z1,z2⟩ := P1685.on_point h2 (f3 a b o s o1 o2 o4)
    exact absurd (j4 z z2) (not_lt.2 ((δ2 k hkJ).trans (j2 k hkJ q hq h1 z z1)))
  have hev : ∀ᶠ j in atTop, ∀ i ∈ Iio (mosaicRequests c.key.requests).length, ∀ r, (mosaicRequests c.key.requests)[i]? = some r → r.isChunk = true → i ∉ J → ∃ p s,
      (finiteMosaicPieces (x.primary.finite j ω) (x.primary.scale j) c.key.requests m)[i]? = some p ∧ s ∈ P875.sliceLabels p false ∧ ¬ P1630.Taboo c (x.primary.finite j ω) (x.primary.scale j) m s ∧
      ∀ k ∈ J, ∀ q, (finiteMosaicPieces (x.primary.finite j ω) (x.primary.scale j) c.key.requests m)[k]? = some q → ¬ P1629.Uses q s := by
    refine (eventually_all_finite (finite_Iio _)).2 fun i hi => ?_
    by_cases h : ∃ r, (mosaicRequests c.key.requests)[i]? = some r ∧ r.isChunk = true ∧ i ∉ J
    · obtain ⟨r,h1,h2,h3⟩ := h
      filter_upwards [key i r h1 h2 h3] with j hj _ _ _ _ using hj
    · exact .of_forall fun j r h1 h2 h3 => absurd ⟨r,h1,h2,h3⟩ h
  filter_upwards [hR,hev] with j j1 j2 b a hab
  have ha' : a.val < ((mosaicRequests c.key.requests).filter MosaicRequest.isChunk).length := a.isLt
  obtain ⟨i,r,hr,hrc,hra⟩ := P1629.rank_ex MosaicRequest.isChunk _ _ ha'
  have hiJ : i ∉ J := fun hiJ => hab (Finset.mem_filter.2 ⟨Finset.mem_univ _,by
    rw [P878.group_rows j1 b, List.mem_dedup]
    refine List.mem_append_left _ (List.mem_flatMap.2 ⟨i,by rw [hgr b]; exact hiJ,?_⟩)
    unfold pieceRows
    rw [hr]
    simp only [hrc, ite_true]
    have : chunkRank (mosaicRequests c.key.requests) i = a.val := hra
    rw [this]
    simp⟩)
  obtain ⟨p,s,h1,h2,h3,h4⟩ := j2 i (List.getElem?_eq_some_iff.1 hr).1 r hr hrc hiJ
  have hpr : p.request = r := Option.some.inj ((P1685.piece_read h1).1.symm.trans hr)
  have h5 := P1685.piece_rank MosaicRequest.isChunk h1 (by rw [hpr]; exact hrc)
  rw [hra] at h5
  exact ⟨p,s,h5,h2,h3,fun k hk => h4 k (by rwa [hgr b] at hk)⟩

/-- **`P2151.Gap5`.** -/
theorem Gap5_of (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) : CriticalFK.P2151.Gap5 := by
  intro Ω _ _ y hy
  filter_upwards [P1867.good_ae hT hF (P599.marked_of_surface _ y hy),P2071.limits_ae hy] with z ⟨a1,a2,_⟩ a3 c bound J hz _ hb hg hA
  have hR : ∀ᶠ j in atTop, c.Realized (y.primary.finite j z.1) (y.primary.scale j) z.2 := (hz : ∀ᶠ j in atTop, _).mono fun j hj => hj.2
  exact free_at a1 a2 hR (a3 _ (hR.mono fun j hj => hj.1)) hb hg hA

end CriticalFK.P2173
#print axioms CriticalFK.P2173.Gap5_of
