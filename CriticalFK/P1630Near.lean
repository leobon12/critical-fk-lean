import CriticalFK.P1630Defs

/-! P1630: near places never belong to two blocks. At a retained sample the limit pieces of different blocks are
disjoint compact sets, so the finite pieces keep a positive distance, while a slice with a bounded number of outer
bases shrinks. Hence from some size on no slice of K outer bases touches pieces of two blocks (`Short`). The buffers
themselves may touch: the distance comes from the LIMIT pieces, not from the buffers. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P1630
open I01

/-- The place of a piece with its star. -/
def Touches {x : PalmSample} (S : Set (ST1.FlagSphere (ST1.representative x.2.1.1.1).1.val)) (q : MosaicPiece x) : Prop :=
  (S ∩ (q.cell ∪ q.star)).Nonempty

/-- No slice of at most `K` outer bases of a designated ring touches retained pieces of two blocks. -/
def Short (K : ℕ) (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) : Prop :=
  ∀ (k : ℕ) (p : MosaicPiece x), mosaicPieceAt x P c.key.requests m k = some p → p.request.isChunk = true →
    ∀ lo hi : ℕ, hi ≤ lo + K → ∀ (b b' i i' : ℕ) (q q' : MosaicPiece x),
      i ∈ c.groups[b]?.getD [] → i' ∈ c.groups[b']?.getD [] →
      mosaicPieceAt x P c.key.requests m i = some q → mosaicPieceAt x P c.key.requests m i' = some q' →
      Touches (p.panel.slice lo hi) q → Touches (p.panel.slice lo hi) q' → b = b'

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω}

/-- Short slices are small, for all designated rings of a chart at once. -/
theorem slices_small {ω : Ω} {h : ℕ} {m : MosaicMarks} (g : P1374.Base p ω) (hR : RingMesh p ω)
    (ha : eventuallyAdmissible p ω h m) (K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ (k : ℕ) (q : MosaicPiece (p.finite j ω)),
      mosaicPieceAt (p.finite j ω) (p.scale j) h m k = some q → q.request.isChunk = true →
      ∀ lo hi : ℕ, hi ≤ lo + K → Small ε (p.placement ω j '' q.panel.slice lo hi) := by
  have big : ∀ s : ℝ, 0 < s → ∀ᶠ j in atTop, ∀ lo hi : ℕ, hi ≤ lo + K → (hi : ℝ) - lo ≤ s * p.scale j := by
    intro s hs
    filter_upwards [g.scale.eventually_ge_atTop ((K : ℝ) / s)] with j hj lo hi hl
    have h1 : (hi : ℝ) ≤ lo + K := by exact_mod_cast hl
    have h2 : (K : ℝ) ≤ p.scale j * s := (div_le_iff₀ hs).1 hj
    linarith [mul_comm s (p.scale j)]
  have one : ∀ k ∈ Finset.range (mosaicRequests h).length, ∀ᶠ j in atTop, ∀ (q : MosaicPiece (p.finite j ω)),
      mosaicPieceAt (p.finite j ω) (p.scale j) h m k = some q → q.request.isChunk = true →
      ∀ lo hi : ℕ, hi ≤ lo + K → Small ε (p.placement ω j '' q.panel.slice lo hi) := by
    intro k hk
    have hr := List.getElem?_eq_getElem (Finset.mem_range.1 hk)
    set r := (mosaicRequests h)[k]'(Finset.mem_range.1 hk)
    by_cases hc : ∃ t u, r = .central t u
    · obtain ⟨t, u, hc⟩ := hc
      obtain ⟨s, hs, H⟩ := (hR ε hε).1
      filter_upwards [H, big s hs] with j h1 h2 q hq _ lo hi hl
      obtain ⟨r', hr', rfl⟩ := P1159.piece_request hq
      cases hr.symm.trans hr'
      have e : (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m k r).panel = centralPanel (p.finite j ω) := by
        rw [hc]; rfl
      rw [e]
      exact h1 lo hi (h2 lo hi hl)
    · have hcall : ∀ᶠ j in atTop, r.isChunk = true → ∃ d, mosaicCaller (p.finite j ω) r.address = some d := by
        filter_upwards [ha] with j hj hch
        have hv := (hj.2.1 _ (List.mem_of_getElem? (P1159.piece_at hr))).2.1
        generalize r = r at hv hch hc
        cases r with
        | face a ε | chunk a ε t u =>
          simp only [readMosaicPiece, MosaicRequest.address] at hv ⊢
          split at hv
          · simp at hv
          · exact P1311.state_caller hv
        | central t u => exact absurd ⟨t, u, rfl⟩ hc
        | _ => simp [MosaicRequest.isChunk] at hch
      by_cases hch : r.isChunk = true
      swap
      · refine .of_forall fun j q hq hq' => ?_
        obtain ⟨r', hr', rfl⟩ := P1159.piece_request hq
        cases hr.symm.trans hr'
        rw [P562.readMosaicPiece_request] at hq'
        exact absurd hq' hch
      obtain ⟨a, v, -, hf⟩ := P1374.follow g r.address (hcall.mono fun j hj => hj hch)
      obtain ⟨s, hs, H⟩ := (hR ε hε).2 a
      filter_upwards [H, big s hs, hf, g.scale.eventually_gt_atTop 0] with j h1 h2 h3 hP q hq _ lo hi hl
      obtain ⟨r', hr', rfl⟩ := P1159.piece_request hq
      cases hr.symm.trans hr'
      have none_small : ∀ lo hi, Small ε (p.placement ω j ''
          (emptyPanel (ST1.representative (p.finite j ω).2.1.1.1)).slice lo hi) := by
        intro lo hi
        rw [emptyPanel_slice, image_empty]
        exact fun x hx => hx.elim
      generalize r = r at h3 hch hc
      cases r with
      | face b κ | chunk b κ t u =>
        simp only [MosaicRequest.address] at h3
        cases hju : mosaicJump (p.finite j ω) b (p.scale j) κ true (m.2[k]?.getD 0) with
        | none =>
          simp only [readMosaicPiece, MosaicPiece.panel, MosaicRequest.address, hju]
          exact none_small lo hi
        | some y =>
          obtain ⟨l, e⟩ := y
          have he : (requestTrace (p.finite j ω) a)[l]? = some e := by
            obtain ⟨i, -, hi⟩ := Option.bind_eq_some_iff.1 hju
            obtain ⟨e', he', hi⟩ := Option.bind_eq_some_iff.1 hi
            cases hi
            rw [← P1374.trace_same h3]; exact he'
          have hst : mosaicState (p.finite j ω) b l = requestState (p.finite j ω) a l := by
            simp only [mosaicState, requestState, h3]
          cases hz : requestState (p.finite j ω) a l with
          | none =>
            simp only [readMosaicPiece, MosaicPiece.panel, MosaicRequest.address, hju, hst, hz]
            exact none_small lo hi
          | some z =>
            simp only [readMosaicPiece, MosaicPiece.panel, MosaicRequest.address, hju, hst, hz, List.head?_cons]
            exact h1 l z e hz he lo hi (h2 lo hi hl)
      | central t u => exact absurd ⟨t, u, rfl⟩ hc
      | _ => simp [MosaicRequest.isChunk] at hch
  filter_upwards [(Finset.eventually_all _).2 one] with j hj k q hq
  refine hj k ?_ q hq
  obtain ⟨r, hr, -⟩ := P1159.piece_request hq
  exact Finset.mem_range.2 (List.getElem?_eq_some_iff.1 hr).1

theorem upperLimit_closed (A : ℕ → Set ST1.Sphere) : IsClosed (spatialUpperLimit A) :=
  isClosed_iInter fun _ => isClosed_closure

/-- By compactness the sets come near their upper limit; no convergence is needed. -/
theorem near_upper (A : ℕ → Set ST1.Sphere) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ y ∈ A j, ∃ w ∈ spatialUpperLimit A, dist y w < ε := by
  have hm : ∀ k l : ℕ, k ≤ l → closure (⋃ j ≥ l, A j) ⊆ closure (⋃ j ≥ k, A j) := fun k l h =>
    closure_mono (iUnion_mono fun j => iUnion_mono' fun hj => ⟨h.trans hj, le_rfl⟩)
  have hU : IsOpen (Metric.thickening ε (spatialUpperLimit A)) := Metric.isOpen_thickening
  obtain ⟨k, hk⟩ := exists_subset_nhds_of_isCompact' (V := fun k : ℕ => closure (⋃ j ≥ k, A j))
    (fun k l => ⟨max k l, hm _ _ (le_max_left _ _), hm _ _ (le_max_right _ _)⟩)
    (fun _ => isClosed_closure.isCompact) (fun _ => isClosed_closure)
    (hU.mem_nhdsSet.mpr fun x hx => Metric.self_subset_thickening hε _ hx)
  filter_upwards [eventually_ge_atTop k] with j hj y hy
  exact Metric.mem_thickening_iff.1 (hk (subset_closure (mem_iUnion₂.2 ⟨j, hj, hy⟩)))

/-- The limit places of piece number `i`: its cell and its star. -/
def limitPlace (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (i : ℕ) : Set ST1.Sphere :=
  spatialUpperLimit (fun j => retainedCell p j ω h m i) ∪ spatialUpperLimit (fun j => retainedStar p j ω h m i)

theorem limitPlace_closed (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (i : ℕ) : IsClosed (limitPlace p ω h m i) :=
  (upperLimit_closed _).union (upperLimit_closed _)

theorem place_near (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (i : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ y ∈ retainedCell p j ω h m i ∪ retainedStar p j ω h m i, ∃ w ∈ limitPlace p ω h m i, dist y w < ε := by
  filter_upwards [near_upper (fun j => retainedCell p j ω h m i) hε, near_upper (fun j => retainedStar p j ω h m i) hε]
    with j h1 h2 y hy
  rcases hy with hy | hy
  · obtain ⟨w, hw, h⟩ := h1 y hy; exact ⟨w, .inl hw, h⟩
  · obtain ⟨w, hw, h⟩ := h2 y hy; exact ⟨w, .inr hw, h⟩

/-- The limit piece of a block lies in its buffer. -/
theorem limit_in_buffer {B : ℕ} {b : S12.PrivateBuffers B ST1.Sphere} (hb : b.Separated) {ω : Ω} {h : ℕ} {m : MosaicMarks}
    (hl : (limitRetention p b ω h m).Complete b) {i : ℕ} {a : Fin B}
    (hf : ∀ᶠ j in atTop, (finiteRetention p b j ω h m).assignment i = some a) :
    limitPlace p ω h m i ⊆ b.buffer a := by
  have hmeet : (limitPlace p ω h m i ∩ b.protection a).Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at hn
    obtain ⟨δ, hδ, hd⟩ := hn.symm.exists_thickenings (hb.1 a).2.1 (limitPlace_closed p ω h m i)
    obtain ⟨j, h1, h2⟩ := (hf.and (place_near p ω h m i hδ)).exists
    have h4 : ((retainedCell p j ω h m i ∪ retainedStar p j ω h m i) ∩ b.protection a).Nonempty := by
      simpa using List.find?_some h1
    obtain ⟨y, hy, hy'⟩ := h4
    obtain ⟨w, hw, hyw⟩ := h2 y hy
    exact disjoint_left.1 hd (Metric.self_subset_thickening hδ _ hy') (Metric.mem_thickening_iff.2 ⟨w, hw, hyw⟩)
  exact hl.2 i a (hl.1 i a hmeet)

/-- Finitely many disjoint pairs of closed sets have a common positive distance. -/
theorem common_distance (L : ℕ → Set ST1.Sphere) (hL : ∀ i, IsClosed (L i)) (n : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i < n, ∀ i' < n, Disjoint (L i) (L i') → ∀ y ∈ L i, ∀ y' ∈ L i', δ ≤ dist y y' := by
  have one : ∀ i i', ∀ᶠ δ : ℝ in 𝓝[>] 0, Disjoint (L i) (L i') → ∀ y ∈ L i, ∀ y' ∈ L i', δ ≤ dist y y' := by
    intro i i'
    by_cases hd : Disjoint (L i) (L i')
    · obtain ⟨δ, hδ, h⟩ := hd.exists_thickenings (hL i).isCompact (hL i')
      filter_upwards [Ioo_mem_nhdsGT hδ] with η hη _ y hy y' hy'
      by_contra hlt
      exact disjoint_left.1 h (Metric.self_subset_thickening hδ _ hy)
        (Metric.mem_thickening_iff.2 ⟨y', hy', (not_le.1 hlt).trans hη.2⟩)
    · exact .of_forall fun _ h => absurd h hd
  have h := (Finset.eventually_all (Finset.range n)).2 fun i _ => (Finset.eventually_all (Finset.range n)).2 fun i' _ => one i i'
  obtain ⟨δ, h1, h2⟩ := (h.and self_mem_nhdsWithin).exists
  exact ⟨δ, h2, fun i hi i' hi' => h1 i (Finset.mem_range.2 hi) i' (Finset.mem_range.2 hi')⟩

/-- **Short slices touch one block only**, from some size on. The limits of the mosaics are not used. -/
theorem short_ev (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (K : FiniteChartCode → ℕ) :
    OnRetained fun c => Short (K c) c := by
  intro Ω _ p hp B b hb c bound
  have := hp.prob
  have hsf : SFinite mosaicMarkLaw := by
    have := P551.seeds_probability
    unfold mosaicMarkLaw; infer_instance
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (hp.base h1 h3),
    Measure.quasiMeasurePreserving_fst.ae hp.mesh] with z g hM
  rintro ⟨hc, hst, hcl, -, hret⟩
  have ha : eventuallyAdmissible p z.1 c.key.requests z.2 := hst.mono fun j hj => hj.2.1
  set n := (mosaicRequests c.key.requests).length
  have hbuf : ∀ i, ∀ a : ℕ, i ∈ c.groups[a]?.getD [] → ∃ ha : a < B, limitPlace p z.1 c.key.requests z.2 i ⊆ b.buffer ⟨a, ha⟩ := by
    intro i a hia
    have h5 : ∀ᶠ j in atTop, ∃ ha : a < B, (finiteRetention p b j z.1 c.key.requests z.2).assignment i = some ⟨a, ha⟩ :=
      hret.mono fun j hj => P878.group_assignment (by rw [hj.2.2]; exact hia)
    obtain ⟨j, haB, -⟩ := h5.exists
    exact ⟨haB, limit_in_buffer hb hcl (h5.mono fun j ⟨_, hj⟩ => hj)⟩
  obtain ⟨δ, hδ, hd⟩ := common_distance (limitPlace p z.1 c.key.requests z.2) (limitPlace_closed p z.1 _ _) n
  have hδ' : 0 < δ / 4 := by positivity
  have hnear := (Finset.eventually_all (Finset.range n)).2 fun i _ => place_near p z.1 c.key.requests z.2 i hδ'
  filter_upwards [hnear, slices_small g hM.2.2.1 ha (K c) hδ'] with j hj hs
  intro k q hq hch lo hi hl a a' i i' q₁ q₂ hia hia' hq₁ hq₂ hy hy'
  obtain ⟨y, hy, hy₁⟩ := hy
  obtain ⟨y', hy', hy₂⟩ := hy'
  have lt_of : ∀ {i} {q : MosaicPiece (p.finite j z.1)}, mosaicPieceAt (p.finite j z.1) (p.scale j) c.key.requests z.2 i = some q → i < n := by
    intro i q hq
    obtain ⟨r, hr, -⟩ := P1159.piece_request hq
    exact (List.getElem?_eq_some_iff.1 hr).1
  have put : ∀ {i} {q : MosaicPiece (p.finite j z.1)} {y}, mosaicPieceAt (p.finite j z.1) (p.scale j) c.key.requests z.2 i = some q →
      y ∈ q.cell ∪ q.star → p.placement z.1 j y ∈ retainedCell p j z.1 c.key.requests z.2 i ∪ retainedStar p j z.1 c.key.requests z.2 i := by
    intro i q y hq hy
    simp only [retainedCell, retainedStar, hq, Option.map_some, Option.getD_some]
    exact hy.imp (mem_image_of_mem _) (mem_image_of_mem _)
  obtain ⟨w, hw, hyw⟩ := hj i (Finset.mem_range.2 (lt_of hq₁)) _ (put hq₁ hy₁)
  obtain ⟨w', hw', hyw'⟩ := hj i' (Finset.mem_range.2 (lt_of hq₂)) _ (put hq₂ hy₂)
  have h6 := hs k q hq hch lo hi hl _ (mem_image_of_mem _ hy) _ (mem_image_of_mem _ hy')
  obtain ⟨haB, hLa⟩ := hbuf i a hia
  obtain ⟨haB', hLa'⟩ := hbuf i' a' hia'
  by_contra hne
  have hdis := (hb.2 ⟨a, haB⟩ ⟨a', haB'⟩ fun h => hne (congrArg Fin.val h)).mono hLa hLa'
  have h7 := hd i (lt_of hq₁) i' (lt_of hq₂) hdis w hw w' hw'
  have h8 := dist_triangle4 w (p.placement z.1 j y) (p.placement z.1 j y') w'
  have h9 := dist_comm w (p.placement z.1 j y)
  linarith

end CriticalFK.P1630
#print axioms CriticalFK.P1630.short_ev
