import CriticalFK.P2153Chart
import CriticalFK.P1624Assembly
import CriticalFK.P552Accounting

/-! P2153: equal kinds, equal sizes and equal branches give equal rows and equal values (`kinds_rows`, `scales`). Everything here is about two fixed blocks; nothing is random. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2153
open I01 P1548 P1624

variable {Ω : Type} [MeasurableSpace Ω]

/-- Sizes of the piece i of the first block and of the piece i' of the second: outer length of a slice; both sides, duration and side path of a passage; perimeter of a terminal. -/
def Sized (y : RawSurfaceData Ω) (b b' : Block Ω) (i i' : ℕ) : Prop :=
  (b.isChunk i = true → Agree (b.level y (.outer (chunkRank (mosaicRequests b.h) i))) (b'.level y (.outer (chunkRank (mosaicRequests b'.h) i')))) ∧
  (b.isSweep i = true → Agree (b.level y (.left (sweepRank (mosaicRequests b.h) i))) (b'.level y (.left (sweepRank (mosaicRequests b'.h) i'))) ∧
    Agree (b.level y (.right (sweepRank (mosaicRequests b.h) i))) (b'.level y (.right (sweepRank (mosaicRequests b'.h) i'))) ∧
    Agree (fun j => (finiteScales b.e.1 (y.primary.finite j b.ω) (y.primary.scale j) b.u).2.1 (sweepRank (mosaicRequests b.h) i))
      (fun j => (finiteScales b'.e.1 (y.primary.finite j b'.ω) (y.primary.scale j) b'.u).2.1 (sweepRank (mosaicRequests b'.h) i')) ∧
    Agree (fun j => (finiteScales b.e.1 (y.primary.finite j b.ω) (y.primary.scale j) b.u).2.2 (sweepRank (mosaicRequests b.h) i))
      (fun j => (finiteScales b'.e.1 (y.primary.finite j b'.ω) (y.primary.scale j) b'.u).2.2 (sweepRank (mosaicRequests b'.h) i'))) ∧
  (retainedTerminal b.h i = true → Agree (b.level y (.terminal i)) (b'.level y (.terminal i')))

/-! ### Kinds -/

theorem kind_of {r r' : Full} {W : Set ℂ} {h h' : ℕ} {u u' : MosaicMarks} {i i' : ℕ} {P P' : Part} (h1 : Reads r.1.1 (mosaicRequests h) u i P) (h2 : Reads r'.1.1 (mosaicRequests h') u' i' P')
    (h3 : SamePart W r r' P P') : ∃ q q', (mosaicRequests h)[i]? = some q ∧ (mosaicRequests h')[i']? = some q' ∧ requestKind q = requestKind q' := by
  cases P <;> cases P' <;> simp only [SamePart] at h3
  · obtain ⟨_,_,_,a,-⟩ := h1; obtain ⟨_,_,_,b,-⟩ := h2; exact ⟨_,_,a,b,rfl⟩
  · obtain ⟨_,_,a,-⟩ := h1; obtain ⟨_,_,b,-⟩ := h2; exact ⟨_,_,a,b,rfl⟩
  · obtain ⟨_,_,a,-⟩ := h1; obtain ⟨_,_,b,-⟩ := h2; exact ⟨_,_,a,b,rfl⟩
  · obtain ⟨_,_,_,_,a,-⟩ := h1; obtain ⟨_,_,_,_,b,-⟩ := h2; exact ⟨_,_,a,b,rfl⟩
  · obtain ⟨_,_,a,-⟩ := h1; obtain ⟨_,_,b,-⟩ := h2; exact ⟨_,_,a,b,rfl⟩

theorem flags_of {h h' i i' : ℕ} {q q' : MosaicRequest} (h1 : (mosaicRequests h)[i]? = some q) (h2 : (mosaicRequests h')[i']? = some q') (h3 : requestKind q = requestKind q') :
    isC h i = isC h' i' ∧ isS h i = isS h' i' ∧ retainedTerminal h i = retainedTerminal h' i' := by
  unfold isC isS retainedTerminal
  rw [h1,h2]
  cases q <;> cases q' <;> simp [requestKind] at h3 <;> simp [MosaicRequest.isChunk, MosaicRequest.isSweep]

/-! ### Limits of the rows -/

/-- The scales converge and the discrepancies vanish. -/
structure Calm (y : RawSurfaceData Ω) (b : Block Ω) (C : ChartCut b.e.1) : Prop where
  scale : Tendsto y.primary.scale atTop atTop
  cut : Tendsto (fun j => finiteChartCut b.e.1 (y.primary.finite j b.ω) (y.primary.scale j) b.u) atTop (𝓝 C)
  real : ∀ᶠ j in atTop, b.e.1.Realized (y.primary.finite j b.ω) (y.primary.scale j) b.u
  small : ∀ i : Fin b.e.1.key.schema.chunks, Tendsto (fun j => ((chartCoordinates b.e.1.key (y.primary.finite j b.ω) (y.primary.scale j) b.u).e i : ℝ) / y.primary.scale j) atTop (𝓝 0)
  comp : b.e.1.Compilable
  tidy : Tidy b.e.1 b.J

variable {y : RawSurfaceData Ω} {b b' : Block Ω} {C : ChartCut b.e.1} {C' : ChartCut b'.e.1}

theorem Calm.scales (H : Calm y b C) : Tendsto (fun j => finiteScales b.e.1 (y.primary.finite j b.ω) (y.primary.scale j) b.u) atTop (𝓝 C.1) := H.cut.fst_nhds

theorem Calm.time (H : Calm y b C) (i : ℕ) : Tendsto (fun j => (finiteScales b.e.1 (y.primary.finite j b.ω) (y.primary.scale j) b.u).2.1 i) atTop (𝓝 (C.1.2.1 i)) :=
  tendsto_pi_nhds.1 H.scales.snd_nhds.fst_nhds i

theorem Calm.path (H : Calm y b C) (i : ℕ) : Tendsto (fun j => (finiteScales b.e.1 (y.primary.finite j b.ω) (y.primary.scale j) b.u).2.2 i) atTop (𝓝 (C.1.2.2 i)) :=
  tendsto_pi_nhds.1 H.scales.snd_nhds.snd_nhds i

theorem Calm.row (H : Calm y b C) {q : SlotRowQuery} (hq : q ∈ b.e.1.rows[b.e.2]) : Tendsto (b.level y q) atTop (𝓝 (rowValue b.e.1 C.1 q)) := by
  obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.1 hq
  have hc := compiledRow_correct b.e.1 _ (H.comp.2 b.e.2 ⟨k,hk⟩)
  have h1 : ∀ i : Fin b.e.1.key.schema.first.length, Tendsto (fun j => ((chartCoordinates b.e.1.key (y.primary.finite j b.ω) (y.primary.scale j) b.u).Y i : ℝ) / y.primary.scale j) atTop (𝓝 (C.1.1 i)) := by
    intro i
    refine (tendsto_pi_nhds.1 H.scales.fst_nhds i).congr fun j => ?_
    simp [finiteScales, i.2]
  refine (P552.expression_scaled_tendsto (compiledRow b.e.1 (b.e.1.rows[b.e.2])[k]) _ _ _ _ H.scale h1 H.small).congr' ?_
  filter_upwards [H.real] with j hj
  exact (congrArg (fun o : Option ℤ => ((o.getD 0 : ℤ) : ℝ) / y.primary.scale j) (hc _ _ _ hj)).symm

/-- Rows at a stage. -/
def Stagewise (y : RawSurfaceData Ω) (b : Block Ω) (j : ℕ) : List SlotRowQuery :=
  sk b.e.1 b.J (fun s t => b.turned y (num b.J s.1,s.2) (num b.J t.1,t.2) j) (fun s t => (b.branches y (num b.J s.1,s.2) (num b.J t.1,t.2) j).length)

theorem Calm.rows (H : Calm y b C) : ∀ᶠ j in atTop, b.e.1.rows[b.e.2] = (Stagewise y b j).dedup.map (re b.e.1 b.J) :=
  H.real.mono fun _ hj => rows_read H.tidy.2.2.1 H.tidy.2.2.2 hj b.e.2 (fun _ _ => rfl) fun _ _ => rfl

/-- A row which is in the block at one late stage is in it at every late stage. -/
theorem Calm.stays (H : Calm y b C) {A : List SlotRowQuery} (hA : ∀ q ∈ A, Legal b.J.length (fun p => isC b.e.1.key.requests (num b.J p)) (fun p => isS b.e.1.key.requests (num b.J p)) (fun p => retainedTerminal b.e.1.key.requests (num b.J p)) q)
    (h : b.e.1.rows[b.e.2] = A.map (re b.e.1 b.J)) : ∀ᶠ j in atTop, ∀ q ∈ A, q ∈ Stagewise y b j := by
  filter_upwards [H.rows] with j hj q hq
  have h1 : re b.e.1 b.J q ∈ (Stagewise y b j).dedup.map (re b.e.1 b.J) := by rw [← hj, h]; exact List.mem_map_of_mem hq
  obtain ⟨q',h2,h3⟩ := List.mem_map.1 h1
  have := real_inj (sharp H.tidy.2.2.2) (legal h2) (hA q hq) h3
  exact this ▸ List.mem_dedup.1 h2

/-! ### Two blocks -/

/-- What the pieces of the plan give for two blocks. -/
structure Pals (y : RawSurfaceData Ω) (b b' : Block Ω) : Prop where
  length : b.J.length = b'.J.length
  kind : ∀ p < b.J.length, ∃ q q', (mosaicRequests b.h)[num b.J p]? = some q ∧ (mosaicRequests b'.h)[num b'.J p]? = some q' ∧ requestKind q = requestKind q'
  blue : ∀ p < b.J.length, b.blue (num b.J p) = b'.blue (num b'.J p)
  sized : ∀ p < b.J.length, Sized y b b' (num b.J p) (num b'.J p)
  branches : ∀ p < b.J.length, ∀ s < b.J.length, SameBranches y b b' (num b.J p) (num b.J s) (num b'.J p) (num b'.J s)

theorem Pals.flags (E : Pals y b b') {p : ℕ} (hp : p < b.J.length) : isC b.h (num b.J p) = isC b'.h (num b'.J p) ∧ isS b.h (num b.J p) = isS b'.h (num b'.J p) ∧
    retainedTerminal b.h (num b.J p) = retainedTerminal b'.h (num b'.J p) := by
  obtain ⟨q,q',a,b,c⟩ := E.kind p hp
  exact flags_of a b c

/-- **One list of rows for both blocks**, with the same limits. -/
theorem common_rows (E : Pals y b b') (H : Calm y b C) (H' : Calm y b' C') : ∃ (A : List SlotRowQuery) (rv : BoundaryPort → BoundaryPort → Bool) (cn : BoundaryPort → BoundaryPort → ℕ),
    b.e.1.rows[b.e.2] = A.map (re b.e.1 b.J) ∧ b'.e.1.rows[b'.e.2] = A.map (re b'.e.1 b'.J) ∧ A = (sk b.e.1 b.J rv cn).dedup ∧ A = (sk b'.e.1 b'.J rv cn).dedup ∧
      ∀ q ∈ A, rowValue b.e.1 C.1 (re b.e.1 b.J q) = rowValue b'.e.1 C'.1 (re b'.e.1 b'.J q) := by
  have hs : ∀ᶠ n in atTop, ∀ p ∈ Finset.range b.J.length, ∀ s ∈ Finset.range b.J.length, ∀ k ∈ Finset.range 2, ∀ l ∈ Finset.range 2,
      b.turned y (num b.J p,true,k) (num b.J s,false,l) n = b'.turned y (num b'.J p,true,k) (num b'.J s,false,l) n ∧
      (b.branches y (num b.J p,true,k) (num b.J s,false,l) n).length = (b'.branches y (num b'.J p,true,k) (num b'.J s,false,l) n).length := by
    refine (Finset.eventually_all _).2 fun p hp => (Finset.eventually_all _).2 fun s hs => (Finset.eventually_all _).2 fun k hk => (Finset.eventually_all _).2 fun l hl => ?_
    simp only [Finset.mem_range] at hp hs hk hl
    exact (E.branches p hp s hs k hk l hl).1
  obtain ⟨n,h1,h2,h3⟩ := (H.rows.and (H'.rows.and hs)).exists
  simp only [Finset.mem_range] at h3
  have he : Stagewise y b' n = sk b'.e.1 b'.J (fun s t => b.turned y (num b.J s.1,s.2) (num b.J t.1,t.2) n) (fun s t => (b.branches y (num b.J s.1,s.2) (num b.J t.1,t.2) n).length) := by
    refine skel_congr (fun p hp => ⟨rfl,rfl,rfl⟩) fun p hp s hs k hk l hl => ?_
    rw [← E.length] at hp hs
    exact ⟨(h3 p hp s hs k hk l hl).1.symm,(h3 p hp s hs k hk l hl).2.symm⟩
  have he' : Stagewise y b n = Stagewise y b' n := by
    rw [he]
    unfold Stagewise sk
    rw [← E.length]
    exact skel_congr (fun p hp => E.flags hp) fun p hp s hs k hk l hl => ⟨rfl,rfl⟩
  refine ⟨(Stagewise y b n).dedup,_,_,h1,by rw [he']; exact h2,rfl,by rw [he',he],fun q hq => ?_⟩
  have hr : Tendsto (b.level y (re b.e.1 b.J q)) atTop (𝓝 (rowValue b.e.1 C.1 (re b.e.1 b.J q))) := H.row (by rw [h1]; exact List.mem_map_of_mem hq)
  have hr' : Tendsto (b'.level y (re b'.e.1 b'.J q)) atTop (𝓝 (rowValue b'.e.1 C'.1 (re b'.e.1 b'.J q))) := H'.row (by rw [h2, ← he']; exact List.mem_map_of_mem hq)
  have hq0 := legal hq
  have hb := (H.stays (fun q hq => legal hq) h1).mono fun j h => h q hq
  have hb' := (H'.stays (A := (Stagewise y b' n).dedup) (fun q hq => legal hq) h2).mono fun j h => h q (he' ▸ hq)
  -- a transport, read at the late stages
  have carry : ∀ (s t : BoundaryPort) (rev : Bool) (k : ℕ), (q = .transport s t rev k ∨ q = .threshold s t rev k) → Legal b.J.length (fun p => isC b.e.1.key.requests (num b.J p)) (fun p => isS b.e.1.key.requests (num b.J p))
      (fun p => retainedTerminal b.e.1.key.requests (num b.J p)) (.transport s t rev k) → rowValue b.e.1 C.1 (re b.e.1 b.J q) = rowValue b'.e.1 C'.1 (re b'.e.1 b'.J q) := by
    rintro s t rev k hk ⟨⟨p,hp,i,hi,rfl⟩,p',hp',i',hi',rfl⟩
    refine (E.branches p hp p' hp' i hi i' hi').2 k _ _ (hr.congr' ?_) (hr'.congr' ?_)
    · filter_upwards [hb] with j hj
      have := ((mem_skel hj).2 _ _ _ _ hk).1
      rcases hk with rfl | rfl <;> · unfold Block.branches; rw [← this]; rfl
    · filter_upwards [hb'] with j hj
      have := ((mem_skel hj).2 _ _ _ _ hk).1
      rcases hk with rfl | rfl <;> · unfold Block.branches; rw [← this]; rfl
  cases q with
  | outer p => exact (E.sized p hq0.1).1 hq0.2 _ _ hr hr'
  | left p => exact ((E.sized p hq0.1).2.1 hq0.2).1 _ _ hr hr'
  | right p => exact ((E.sized p hq0.1).2.1 hq0.2).2.1 _ _ hr hr'
  | terminal p => exact (E.sized p hq0.1).2.2 hq0.2 _ _ hr hr'
  | transport s t rev k => exact carry s t rev k (.inl rfl) hq0
  | threshold s t rev k => exact carry s t rev k (.inr rfl) hq0

/-- Local numbers of a row, by positions. -/
theorem local_read (H : Calm y b C) {A : List SlotRowQuery} {rv : BoundaryPort → BoundaryPort → Bool} {cn : BoundaryPort → BoundaryPort → ℕ} (h : b.e.1.rows[b.e.2] = A.map (re b.e.1 b.J)) (hA : A = (sk b.e.1 b.J rv cn).dedup)
    {q : SlotRowQuery} (hq : q ∈ A) : localRow b.e (re b.e.1 b.J q) = real id (fun p => (chunksOf b.J.length A).idxOf p) (fun p => (sweepsOf A).idxOf p) q := by
  subst hA
  have hl := H.tidy.2.2.2
  have sh := sharp hl
  have g0 : b.e.1.groups.getD b.e.2.val [] = b.J := by
    have : b.e.2.val = 0 := by have := b.e.2.2; have h2 := H.tidy.2.1; omega
    rw [this, H.tidy.2.2.1]; rfl
  have pos : ∀ p < b.J.length, b.J.idxOf (num b.J p) = p := fun p hp => by
    rw [num, List.getD_eq_getElem _ _ hp]; exact List.Nodup.idxOf_getElem (hl.imp fun h => h.1) _ _
  have lq := legal hq
  have sw : ∀ p, p < b.J.length → isS b.e.1.key.requests (num b.J p) = true → SlotRowQuery.left p ∈ (sk b.e.1 b.J rv cn).dedup → ((compiledLayout b.e.1 b.e.2).sweeps).idxOf (sweepRank (mosaicRequests b.e.1.key.requests) (num b.J p)) =
      (sweepsOf (sk b.e.1 b.J rv cn).dedup).idxOf p := fun p hp hs hm => by
    rw [layout_sweeps hl h]
    refine idxOf_real (f := fun p => sweepRank (mosaicRequests b.e.1.key.requests) (num b.J p)) (mem_sweepsOf.2 hm) fun a ha e => ?_
    have la := legal (mem_sweepsOf.1 ha)
    exact sh.w a la.1 p hp la.2 hs e
  cases q with
  | outer p =>
    simp only [re, real, localRow, SlotRowQuery.outer.injEq]
    rw [layout_chunks hl h]
    refine idxOf_real (f := fun p => chunkRank (mosaicRequests b.e.1.key.requests) (num b.J p)) (List.mem_filter.2 ⟨List.mem_range.2 lq.1,by simpa using hq⟩) fun a ha e => ?_
    have la := legal (of_decide_eq_true (List.mem_filter.1 ha).2)
    exact sh.c_inj la.1 lq.1 la.2 lq.2 e
  | left p => simp only [re, real, localRow]; rw [sw p lq.1 lq.2 hq]
  | right p =>
    simp only [re, real, localRow]; rw [sw p lq.1 lq.2 ?_]
    refine List.mem_dedup.2 (List.mem_append_left _ (List.mem_flatMap.2 ⟨p,List.mem_range.2 lq.1,?_⟩))
    have : isS b.e.1.key.requests (num b.J p) = true := lq.2
    simp [own, this]
  | terminal p => simp only [re, real, localRow, g0, id]; rw [pos p lq.1]
  | transport s t rev k =>
    obtain ⟨⟨p,hp,i,-,rfl⟩,p',hp',i',-,rfl⟩ := lq
    simp only [re, real, localRow, g0, id]; rw [pos p hp, pos p' hp']
  | threshold s t rev k =>
    obtain ⟨⟨p,hp,i,-,rfl⟩,p',hp',i',-,rfl⟩ := lq
    simp only [re, real, localRow, g0, id]; rw [pos p hp, pos p' hp']

/-- **Kinds and rows.** -/
theorem code_eq (E : Pals y b b') (H : Calm y b C) (H' : Calm y b' C') : P598.kindCode b.e = P598.kindCode b'.e := by
  obtain ⟨A,rv,cn,h1,h2,h3,h4,-⟩ := common_rows E H H'
  have g0 : ∀ {b : Block Ω}, Tidy b.e.1 b.J → b.e.1.groups.getD b.e.2.val [] = b.J := fun {b} hT => by
    have : b.e.2.val = 0 := by have := b.e.2.2; have h2 := hT.2.1; omega
    rw [this, hT.2.2.1]; rfl
  have k1 : blockKinds b.e = blockKinds b'.e := by
    unfold blockKinds
    rw [g0 H.tidy, g0 H'.tidy]
    refine List.ext_getElem (by simpa using E.length) fun p hp hp' => ?_
    rw [List.length_map] at hp hp'
    rw [List.getElem_map, List.getElem_map]
    obtain ⟨q,q',a1,a2,a3⟩ := E.kind p hp
    have a4 := E.blue p hp
    unfold Block.blue at a4
    rw [a1,a2] at a4
    rw [num, List.getD_eq_getElem _ _ hp] at a1
    rw [num, List.getD_eq_getElem _ _ hp'] at a2
    change ((mosaicRequests b.h)[b.J[p]]?).map _ = ((mosaicRequests b'.h)[b'.J[p]]?).map _
    rw [a1,a2]
    exact congrArg some (Prod.ext a3 (Option.some.inj a4))
  have k2 : (b.e.1.rows[b.e.2]).map (localRow b.e) = (b'.e.1.rows[b'.e.2]).map (localRow b'.e) := by
    rw [h1,h2,List.map_map,List.map_map]
    refine List.map_congr_left fun q hq => ?_
    rw [Function.comp_apply, Function.comp_apply, local_read H h1 h3 hq, local_read H' h2 h4 hq, E.length]
  unfold P598.kindCode
  rw [k1,k2]

theorem ofFn_rows (c : FiniteChartCode) (b : Fin c.blocks) (f : SlotRowQuery → ℝ) : (List.ofFn fun i : Fin (c.dim b) => f c.rows[b][i]) = (c.rows[b]).map f := by
  refine List.ext_getElem (by simp [FiniteChartCode.dim]) fun k h1 h2 => ?_
  simp

theorem coe_list {n : ℕ} (l : List (Fin n)) : (do let a ← l; pure (a : ℕ)) = l.map (·.val) := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (a.val :: ·) ih

/-- The list of the values of a block, by positions. -/
theorem values_read {c : FiniteChartCode} {J : List ℕ} {b : Fin c.blocks} (s : ChartScales) {A : List SlotRowQuery} {S N : List ℕ} {w k : ℕ → ℕ} (h : c.rows[b] = A.map (re c J)) (hs : (compiledLayout c b).sweeps = S.map w)
    (hc : (compiledLayout c b).chunks.map (·.val) = N.map k) :
    P1624.blockValues c b s = A.map (fun q => rowValue c s (re c J q)) ++ S.map (fun p => s.2.1 (w p)) ++ N.map fun p => rowValue c s (.outer (k p)) := by
  have e1 : (List.ofFn fun i : Fin (c.dim b) => rowValue c s c.rows[b][i]) = A.map (fun q => rowValue c s (re c J q)) := by
    rw [ofFn_rows c b (rowValue c s), h, List.map_map]; rfl
  have e2 : (compiledLayout c b).sweeps.map s.2.1 = S.map (fun p => s.2.1 (w p)) := by rw [hs, List.map_map]; rfl
  have e3 : ((compiledLayout c b).chunks.map (·.val)).map (fun j => rowValue c s (.outer j)) = N.map fun p => rowValue c s (.outer (k p)) := by rw [hc, List.map_map]; rfl
  unfold P1624.blockValues
  rw [e1, e2, coe_list, e3]

/-- **Values of the rows, durations, side paths.** -/
theorem parameter_eq (E : Pals y b b') (H : Calm y b C) (H' : Calm y b' C') : scaleParameter b.e.1 b.e.2 C.1 = scaleParameter b'.e.1 b'.e.2 C'.1 := by
  obtain ⟨A,rv,cn,h1,h2,h3,h4,h5⟩ := common_rows E H H'
  have hl := H.tidy.2.2.2
  have hl' := H'.tidy.2.2.2
  have s1 := layout_sweeps hl (h3 ▸ h1)
  have s2 := layout_sweeps hl' (h4 ▸ h2)
  have c1 := layout_chunks hl (h3 ▸ h1)
  have c2 := layout_chunks hl' (h4 ▸ h2)
  rw [← h3] at s1 c1
  rw [← h4] at s2 c2
  rw [← E.length] at c2
  have sm : ∀ p ∈ sweepsOf A, p < b.J.length ∧ isS b.h (num b.J p) = true := fun p hp => by
    have := mem_sweepsOf.1 hp
    rw [h3] at this
    exact legal this
  have cm : ∀ p ∈ chunksOf b.J.length A, SlotRowQuery.outer p ∈ A := fun p hp => of_decide_eq_true (List.mem_filter.1 hp).2
  have hv : P1624.blockValues b.e.1 b.e.2 C.1 = P1624.blockValues b'.e.1 b'.e.2 C'.1 := by
    rw [values_read C.1 h1 s1 c1, values_read C'.1 h2 s2 c2]
    have t1 := List.map_congr_left (l := A) h5
    have t2 : (sweepsOf A).map (fun p => C.1.2.1 (sweepRank (mosaicRequests b.e.1.key.requests) (num b.J p))) = (sweepsOf A).map (fun p => C'.1.2.1 (sweepRank (mosaicRequests b'.e.1.key.requests) (num b'.J p))) :=
      List.map_congr_left fun p hp => ((E.sized p (sm p hp).1).2.1 (sm p hp).2).2.2.1 _ _ (H.time _) (H'.time _)
    have t3 : (chunksOf b.J.length A).map (fun p => rowValue b.e.1 C.1 (.outer (chunkRank (mosaicRequests b.e.1.key.requests) (num b.J p)))) =
        (chunksOf b.J.length A).map (fun p => rowValue b'.e.1 C'.1 (.outer (chunkRank (mosaicRequests b'.e.1.key.requests) (num b'.J p)))) :=
      List.map_congr_left fun p hp => by
        have h6 := h5 (.outer p) (cm p hp)
        simp only [re, real] at h6
        exact h6
    rw [t1,t2,t3]
  refine Prod.ext ?_ ?_
  · funext i
    exact congrArg (fun l : List ℝ => l[i]?.getD 0) hv
  · funext k
    change (match (compiledLayout b.e.1 b.e.2).sweeps[k]? with | some i => C.1.2.2 i | none => stepWordPath 0 []) = match (compiledLayout b'.e.1 b'.e.2).sweeps[k]? with | some i => C'.1.2.2 i | none => stepWordPath 0 []
    rw [s1,s2,List.getElem?_map,List.getElem?_map]
    cases e : (sweepsOf A)[k]? with
    | none => rfl
    | some p =>
      have hp := sm p (List.mem_of_getElem? e)
      exact ((E.sized p hp.1).2.1 hp.2).2.2.2 _ _ (H.path _) (H'.path _)

end CriticalFK.P2153
