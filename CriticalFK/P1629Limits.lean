import CriticalFK.P1629Normal
import CriticalFK.P1629Reserve
import CriticalFK.P864Geometry
import CriticalFK.P1160Good

/-! P1629: the first schedule, what is asked of it at one sample. New is the clause `Escapes`: every ring slice has, for all large sizes,
many inner slots on ONE small leaf below it, and this leaf misses every protected set which the slice misses. `free_of`: so every chart code of this
schedule has free slots (`Free`), hence `Absorbs` by `absorbs_of_sample`. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P1629
open I01 P873 P865
open P872 (Cut InteriorSeeds ringBlock)

section defs
variable {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (ω : Ω)

/-- The central ring in equal slices. -/
def RingSupply : Prop := ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, 0 < N ∧ FineBlock p ω δ (ringBlock N) ∧
  ∀ u, InteriorSeeds u → ∀ᶠ j in atTop, RingAt (p.finite j ω) (p.scale j) u (ringBlock N)

/-- The explicit block with these data is a chart of the caller `n`, which is the limit disk `a`; the child with the label `s` is the limit disk
`child a (num s)`. -/
structure Chart (n a : S12.Address) (κ κ' : ℚ) (D : ℕ) (cuts : List Cut) (num : ℕ → ℕ) : Prop where
  pos : 0 < κ ∧ 0 < κ' ∧ 0 < D
  nodup : (cuts.filterMap (cutLabel κ')).Nodup
  same : ∀ᶠ j in atTop, SameCut (p.finite j ω) (p.scale j) n κ κ'
  chart : ∀ u, InteriorSeeds u → ∀ᶠ j in atTop,
    ChartAt (p.finite j ω) (p.scale j) u n (keyedBlock (ownKeys n) n κ D cuts) (kidLabels κ' cuts)
  kids : ∀ s ∈ kidLabels κ' cuts, Present p ω (child a (num s)) ∧ Follows p ω (child n s) (child a (num s))

/-- Fine charts, with finitely many children which are kept. -/
def NodeSupply : Prop := ∀ δ : ℝ, 0 < δ → ∀ a, Present p ω a → ∀ (I : Finset ℕ) n, Follows p ω n a →
  ∃ κ κ' D cuts num, Chart p ω n a κ κ' D cuts num ∧ FineBlock p ω δ (keyedBlock (ownKeys n) n κ D cuts) ∧
    ∀ i ∈ I, Present p ω (child a i) → ∃ s ∈ kidLabels κ' cuts, num s = i

/-- The child number `i` of the limit disk `a` is cut off by a bridge, by a ring. -/
def Kid (ring : Bool) (a : S12.Address) (i : ℕ) : Prop := ∀ᶠ j in atTop, ∃ (l : ℕ) (e : _) (c : _),
  finiteCaller (p.finite j ω) a = some c ∧ (requestTrace (p.finite j ω) a)[l]? = some e ∧
    finiteCaller (p.finite j ω) (child a i) = some (detachedCaller (p.finite j ω).2.1 c e) ∧
    ((∃ side runs, e.step = .face side runs) ↔ ring = true)

/-- Charts whose only children are bridges, and which keep given ones. -/
def BridgeSupply : Prop := ∀ a, Present p ω a → ∀ I : Finset ℕ, (∀ i ∈ I, Present p ω (child a i) ∧ Kid p ω false a i) →
  ∀ n, Follows p ω n a → ∃ κ κ' cuts num, Chart p ω n a κ κ' 1 cuts num ∧ (∀ c ∈ cuts, ∃ r, c = .jump false r) ∧
    ∀ i ∈ I, ∃ s ∈ kidLabels κ' cuts, num s = i

/-- The slots `S j` are an arc of the rim of the limit disk `a`, with a limit of positive length. -/
def ArcAt (a : S12.Address) (S : ℕ → Set ℕ) : Prop := ∃ (lo len : ℕ → ℕ) (α ℓ : ℝ), 0 < ℓ ∧
  Tendsto (fun j => (lo j : ℝ) / p.scale j) atTop (𝓝 α) ∧ Tendsto (fun j => (len j : ℝ) / p.scale j) atTop (𝓝 ℓ) ∧
  ∀ᶠ j in atTop, ∃ d, finiteCaller (p.finite j ω) a = some d ∧ lo j + len j ≤ d.disk.boundary.length ∧
    S j = {v | ∃ t, lo j ≤ t ∧ t < lo j + len j ∧ d.disk.boundary[t]? = some v}

/-- Every arc of a rim has a part which one bridge takes off. -/
def RimSupply : Prop := ∀ a, Present p ω a → ∀ S, ArcAt p ω a S →
  ∃ i S', Present p ω (child a i) ∧ Kid p ω false a i ∧ ArcAt p ω (child a i) S' ∧ ∀ᶠ j in atTop, S' j ⊆ S j

/-- The inner bases of a slice contain an arc of the rim behind the ring, for the central ring and for every other ring. -/
def CoreSupply : Prop := ∀ α β : ℝ, 0 ≤ α → α < β → β ≤ 1 →
  (∃ S, ArcAt p ω [0] S ∧ ∀ᶠ j in atTop, ∀ v ∈ S j, v ∈ ((centralPanel (p.finite j ω)).interface
    ⌈α * palmBlue (p.finite j ω)⌉₊ ⌊β * palmBlue (p.finite j ω)⌋₊ false).map Prod.fst) ∧
  ∀ a i, Present p ω a → Present p ω (child a i) → Kid p ω true a i → ∃ S, ArcAt p ω (child a i) S ∧ ∀ᶠ j in atTop,
    ∀ l z e c side runs, finiteCaller (p.finite j ω) a = some c → requestState (p.finite j ω) a l = some z →
      (requestTrace (p.finite j ω) a)[l]? = some e → e.step = .face side runs →
      finiteCaller (p.finite j ω) (child a i) = some (detachedCaller (p.finite j ω).2.1 c e) →
      ∀ v ∈ S j, v ∈ ((facePanel (p.finite j ω).2.1 z e).interface ⌈α * runs.length⌉₊ ⌊β * runs.length⌋₊ false).map Prod.fst

/-- The place of the piece number `i` in the limit. -/
def limPlace (h : ℕ) (m : MosaicMarks) (i : ℕ) : Set ST1.Sphere := spatialUpperLimit fun j => retainedCell p j ω h m i

/-- The slice number `i` has a leaf with many of its inner slots, which misses the sets `F a` missed by the slice. -/
def Escapes {B : ℕ} (F : Fin B → Set ST1.Sphere) (h : ℕ) (m : MosaicMarks) (i : ℕ) (r : MosaicRequest) : Prop :=
  ∃ (t : ℕ) (n : S12.Address), (mosaicRequests h)[t]? = some (.terminal n .start) ∧
    (isRing r = true → ∃ s, Under (child r.address s) n) ∧
    (∀ a, Disjoint (limPlace p ω h m i) (F a) → Disjoint (limPlace p ω h m t) (F a)) ∧
    ∀ K : ℕ, ∀ᶠ j in atTop, ∃ d, mosaicCaller (p.finite j ω) n = some d ∧ 0 < (mosaicTrace (p.finite j ω) n).length ∧
      ∃ T : Finset ℕ, K < T.card ∧ ∀ v ∈ T, v ∈ d.disk.boundary ∧
        ∃ q, (finiteMosaicPieces (p.finite j ω) (p.scale j) h m)[i]? = some q ∧ v ∈ P875.sliceLabels q false

/-- **The first schedule.** -/
def Supply : Prop := ∀ δ : ℝ, 0 < δ → ∀ (B : ℕ) (F : Fin B → Set ST1.Sphere), (∀ a, IsClosed (F a)) →
  ∃ (N : ℕ) (L L' : List Named), 0 < N ∧
    Grown (fun n κ κ' => ∀ᶠ j in atTop, SameCut (p.finite j ω) (p.scale j) n κ κ') [] L ∧
    Grown (fun n κ κ' => ∀ᶠ j in atTop, SameCut (p.finite j ω) (p.scale j) n κ κ') [0] L' ∧
    ∀ u, InteriorSeeds u →
      (∀ᶠ j in atTop, finiteMosaicAdmissible (p.finite j ω) (p.scale j) (code (blocks N L L')) (u, joinedRanks (blocks N L L')) ∧
        ∀ i, Small δ (retainedCell p j ω (code (blocks N L L')) (u, joinedRanks (blocks N L L')) i)) ∧
      ∀ i r, (joined (blocks N L L'))[i]? = some r → r.isChunk = true →
        Escapes p ω F (code (blocks N L L')) (u, joinedRanks (blocks N L L')) i r

end defs

/-- **A slot of a leaf is used only there.** The slot is an inner base of the slice `i` and stands on the rim of a disk which is retained at its
birth. Then no other piece uses it (`Uses`, P1629Uses). -/
def LeafSlot : Prop := ∀ (x : PalmSample) (P : ℝ) (h : ℕ) (m : MosaicMarks), finiteMosaicAdmissible x P h m → ChainsQ (mosaicRequests h) →
  ∀ (i t : ℕ) (n : S12.Address) (q : MosaicPiece x) d (v : ℕ), (finiteMosaicPieces x P h m)[i]? = some q → q.request.isChunk = true →
    v ∈ P875.sliceLabels q false → (mosaicRequests h)[t]? = some (.terminal n .start) → mosaicCaller x n = some d → v ∈ d.disk.boundary →
    ∀ k q', (finiteMosaicPieces x P h m)[k]? = some q' → Uses q' v → k = i ∨ k = t

theorem rank_ex {A : Type*} (f : A → Bool) : ∀ (l : List A) (a : ℕ), a < (l.filter f).length → ∃ (i : ℕ) (r : A),
    l[i]? = some r ∧ f r = true ∧ ((l.take i).filter f).length = a
  | [], a, h => by simp at h
  | b :: l, a, h => by
    by_cases hb : f b = true
    · rcases a with _ | a
      · exact ⟨0, b, rfl, hb, by simp⟩
      · obtain ⟨i, r, h1, h2, h3⟩ := rank_ex f l a (by simpa [hb] using h)
        exact ⟨i + 1, r, h1, h2, by simp [hb, h3]⟩
    · obtain ⟨i, r, h1, h2, h3⟩ := rank_ex f l a (by simpa [hb] using h)
      exact ⟨i + 1, r, h1, h2, by simp [hb, h3]⟩

section free
variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {B : ℕ} {b : S12.PrivateBuffers B ST1.Sphere} {h : ℕ} {m : MosaicMarks}

/-- **Free slots.** -/
theorem free_of (hS : LeafSlot) (hb : b.Separated) (hq : ChainsQ (mosaicRequests h)) {c : FiniteChartCode} (hk : c.key.requests = h)
    (hlim : P872.LimitsAt p ω h m) (ha : eventuallyAdmissible p ω h m)
    (hreg : ∀ i < (mosaicRequests h).length, ∀ a : Fin B, (limPlace p ω h m i ∩ b.protection a).Nonempty →
      (limPlace p ω h m i ∩ interior (b.protection a)).Nonempty)
    (hc : ∀ᶠ j in atTop, (finiteRetention p b j ω h m).Complete b ∧ c.Realized (p.finite j ω) (p.scale j) m ∧
      retainedChartCode p b j ω h m = c)
    (hE : ∀ i r, (mosaicRequests h)[i]? = some r → r.isChunk = true → Escapes p ω b.protection h m i r) :
    ∀ᶠ j in atTop, Free c (p.finite j ω) (p.scale j) m := by
  subst hk
  have hit : ∀ᶠ j in atTop, ∀ i : Fin (mosaicRequests c.key.requests).length, ∀ a : Fin B,
      (((retainedCell p j ω c.key.requests m i ∪ retainedStar p j ω c.key.requests m i) ∩ b.protection a).Nonempty ↔
        (limPlace p ω c.key.requests m i ∩ b.protection a).Nonempty) := by
    refine eventually_all.2 fun i => eventually_all.2 fun a => ?_
    have hL := hlim ha i i.isLt
    exact P864.hit_eventually (P864.spatial_union hL.1 hL.2) (P864.upper_closed _) (hb.1 a).2.1 (hreg i i.isLt a)
  have hE' : ∀ᶠ j in atTop, ∀ i : Fin (mosaicRequests c.key.requests).length, ((mosaicRequests c.key.requests)[i]).isChunk = true →
      ∃ (t : ℕ) (n : S12.Address), (mosaicRequests c.key.requests)[t]? = some (.terminal n .start) ∧
        (∀ a, Disjoint (limPlace p ω c.key.requests m i) (b.protection a) → Disjoint (limPlace p ω c.key.requests m t) (b.protection a)) ∧
        ∃ d, mosaicCaller (p.finite j ω) n = some d ∧ ∃ T : Finset ℕ, P1685.bound c < T.card ∧ ∀ v ∈ T, v ∈ d.disk.boundary ∧
          ∃ q, (finiteMosaicPieces (p.finite j ω) (p.scale j) c.key.requests m)[i.val]? = some q ∧ v ∈ P875.sliceLabels q false := by
    refine eventually_all.2 fun i => ?_
    by_cases hi : ((mosaicRequests c.key.requests)[i]).isChunk = true
    · obtain ⟨t, n, h1, -, h2, h3⟩ := hE i _ (List.getElem?_eq_getElem i.isLt) hi
      filter_upwards [h3 (P1685.bound c)] with j ⟨d, h4, _, T, h5, h6⟩ _
      exact ⟨t, n, h1, h2, d, h4, T, h5, h6⟩
    · exact .of_forall fun j h => absurd h hi
  filter_upwards [hit, hE', hc] with j j1 j2 ⟨j3, j4, j5⟩ b₀ a hab
  have hg : c.groups = retentionGroups p b j ω c.key.requests m := by
    conv_lhs => rw [← j5]
    rfl
  -- the slice
  have ha' : a.val < ((mosaicRequests c.key.requests).filter MosaicRequest.isChunk).length := a.isLt
  obtain ⟨i, r, hr, hrc, hra⟩ := rank_ex MosaicRequest.isChunk _ _ ha'
  have hi := (List.getElem?_eq_some_iff.1 hr).1
  obtain ⟨t, n, k1, k2, d, k3, T, k4, k5⟩ := j2 ⟨i, hi⟩ (by
    have : (mosaicRequests c.key.requests)[i] = r := (List.getElem?_eq_some_iff.1 hr).2
    simpa [this] using hrc)
  obtain ⟨v, hv, hvT⟩ : ∃ v ∈ T, ¬ P1630.Taboo c (p.finite j ω) (p.scale j) m v := by
    obtain ⟨T', t1, t2⟩ := P1685.taboo_bound c _ _ _ j4
    by_contra hn
    push Not at hn
    exact absurd (Finset.card_le_card fun v hv => t2 v (hn v hv)) (by omega)
  obtain ⟨k6, q, k7, k8⟩ := k5 v hv
  have hqr : q.request = r := Option.some.inj ((P1685.piece_read k7).1.symm.trans hr)
  have hqc : q.request.isChunk = true := by rw [hqr]; exact hrc
  have hpc : pieceWithChunk (finiteMosaicPieces (p.finite j ω) (p.scale j) c.key.requests m) a = some q := by
    have := P1685.piece_rank MosaicRequest.isChunk k7 hqc
    rw [hra] at this
    exact this
  refine ⟨q, v, hpc, k8, hvT, fun k hkg q' hq' hU => ?_⟩
  -- the members of the group touch its protected set
  rw [hg] at hkg
  obtain ⟨hb₀, hass⟩ := P878.group_assignment hkg
  have hklt : k < (mosaicRequests c.key.requests).length := (List.getElem?_eq_some_iff.1 (P1685.piece_read hq').1).1
  have htouch := (j1 ⟨k, hklt⟩ ⟨b₀, hb₀⟩).1 (P537.patchAssignment_some b _ _ hass)
  have hnot : Disjoint (limPlace p ω c.key.requests m i) (b.protection ⟨b₀, hb₀⟩) := by
    rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
    intro hne
    have h1 := j3.1 i ⟨b₀, hb₀⟩ ((j1 ⟨i, hi⟩ ⟨b₀, hb₀⟩).2 hne)
    have hig : i ∈ c.groups[b₀.val]?.getD [] := by
      rw [hg]
      unfold retentionGroups
      rw [List.getElem?_map, List.getElem?_eq_getElem (by simpa using hb₀)]
      simp only [Option.map_some, Option.getD_some]
      refine List.mem_filter.2 ⟨List.mem_range.2 hi, ?_⟩
      simpa using h1
    refine hab (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
    rw [P878.group_rows j4 b₀, List.mem_dedup]
    refine List.mem_append_left _ (List.mem_flatMap.2 ⟨i, hig, ?_⟩)
    unfold pieceRows
    rw [hr]
    simp only [hrc, ite_true]
    have : chunkRank (mosaicRequests c.key.requests) i = a.val := hra
    rw [this]
    simp
  rcases hS _ _ _ _ j4.1 hq i t n q d v k7 hqc k8 k1 k3 k6 k q' hq' hU with rfl | rfl
  · exact (disjoint_iff_inter_eq_empty.1 hnot ▸ htouch).ne_empty rfl
  · exact (disjoint_iff_inter_eq_empty.1 (k2 _ hnot) ▸ htouch).ne_empty rfl

end free
end CriticalFK.P1629
#print axioms CriticalFK.P1629.free_of
