import CriticalFK.P2153List

/-! P2153: rows, passages and slices of a chart with one block, read by positions. -/
set_option autoImplicit false
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2153
open I01 P1548

section
variable (c : FiniteChartCode) (J : List ℕ) (rv : BoundaryPort → BoundaryPort → Bool) (cn : BoundaryPort → BoundaryPort → ℕ)

/-- Number of the piece at a position. -/
def num (J : List ℕ) (p : ℕ) : ℕ := J.getD p 0
def isC (h : ℕ) (i : ℕ) : Bool := (((mosaicRequests h)[i]?).map MosaicRequest.isChunk).getD false
def isS (h : ℕ) (i : ℕ) : Bool := (((mosaicRequests h)[i]?).map MosaicRequest.isSweep).getD false

/-- The list of rows by positions, for given branches. -/
def sk : List SlotRowQuery := skel J.length (fun p => isC c.key.requests (num J p)) (fun p => isS c.key.requests (num J p)) (fun p => retainedTerminal c.key.requests (num J p)) rv cn

/-- From positions to the numbers of the chart. -/
def re : SlotRowQuery → SlotRowQuery :=
  real (num J) (fun p => chunkRank (mosaicRequests c.key.requests) (num J p)) fun p => sweepRank (mosaicRequests c.key.requests) (num J p)
end

theorem eq_range (J : List ℕ) : J = (List.range J.length).map (num J) := by
  refine List.ext_getElem (by simp) fun k h1 h2 => ?_
  rw [List.getElem_map, List.getElem_range, num, List.getD_eq_getElem _ _ h1]

theorem isC_some {h i : ℕ} (hi : isC h i = true) : ∃ r, (mosaicRequests h)[i]? = some r ∧ r.isChunk = true := by
  unfold isC at hi
  cases e : (mosaicRequests h)[i]? with
  | none => simp [e] at hi
  | some r => exact ⟨r,rfl,by simpa [e] using hi⟩

theorem isS_some {h i : ℕ} (hi : isS h i = true) : ∃ r, (mosaicRequests h)[i]? = some r ∧ r.isSweep = true := by
  unfold isS at hi
  cases e : (mosaicRequests h)[i]? with
  | none => simp [e] at hi
  | some r => exact ⟨r,rfl,by simpa [e] using hi⟩

/-- Ranks grow behind an element of the class. -/
theorem rank_lt {A : Type} (f : A → Bool) (l : List A) {i j : ℕ} {r : A} (hi : l[i]? = some r) (hf : f r = true) (hij : i < j) :
    ((l.take i).filter f).length < ((l.take j).filter f).length := by
  have e : l.take (i+1) = l.take i ++ [r] := by rw [List.take_add_one, hi]; rfl
  have h1 : ((l.take (i+1)).filter f).length = ((l.take i).filter f).length + 1 := by rw [e, List.filter_append, List.length_append]; simp [hf]
  have h2 : ((l.take (i+1)).filter f).length ≤ ((l.take j).filter f).length := ((List.take_sublist_take_left (Nat.succ_le_of_lt hij)).filter f).length_le
  omega

theorem rank_bound {A : Type} (f : A → Bool) (l : List A) {i : ℕ} {r : A} (hi : l[i]? = some r) (hf : f r = true) : ((l.take i).filter f).length < (l.filter f).length := by
  have := rank_lt f l hi hf (List.getElem?_eq_some_iff.1 hi).1
  rwa [List.take_length] at this

section
variable {c : FiniteChartCode} {J : List ℕ}

theorem num_get {p : ℕ} (hp : p < J.length) : J[p]? = some (num J p) := by rw [List.getElem?_eq_getElem hp, num, List.getD_eq_getElem _ _ hp]

theorem sharp (hl : Line c.key.requests J) : Sharp J.length (fun p => isC c.key.requests (num J p)) (fun p => isS c.key.requests (num J p)) (num J)
    (fun p => chunkRank (mosaicRequests c.key.requests) (num J p)) (fun p => sweepRank (mosaicRequests c.key.requests) (num J p)) := by
  have hn : J.Nodup := hl.imp fun h => h.1
  have hg : ∀ p < J.length, ∀ s < J.length, num J p = num J s → p = s := fun p hp s hs e => by
    simp only [num, List.getD_eq_getElem _ _ hp, List.getD_eq_getElem _ _ hs] at e
    exact (hn.getElem_inj_iff).1 e
  refine ⟨hg,fun p hp s hs h1 h2 k => ?_,fun p hp s hs h1 h2 e => ?_⟩
  · obtain ⟨r,a1,a2⟩ := isC_some h1
    obtain ⟨r',b1,b2⟩ := isC_some h2
    have := (List.pairwise_iff_getElem.1 hl p s hp hs k).2 r r' (by rw [num, List.getD_eq_getElem _ _ hp] at a1; exact a1) (by rw [num, List.getD_eq_getElem _ _ hs] at b1; exact b1) a2 b2
    refine rank_lt _ _ a1 a2 ?_
    simpa only [num, List.getD_eq_getElem _ _ hp, List.getD_eq_getElem _ _ hs] using this
  · obtain ⟨r,a1,a2⟩ := isS_some h1
    obtain ⟨r',b1,b2⟩ := isS_some h2
    refine hg p hp s hs ?_
    rcases lt_trichotomy (num J p) (num J s) with k | k | k
    · exact absurd e (rank_lt _ _ a1 a2 k).ne
    · exact k
    · exact absurd e (rank_lt _ _ b1 b2 k).ne'

theorem piece_real (h i : ℕ) (ch sw te : ℕ → Bool) (g a w : ℕ → ℕ) (p : ℕ) (hi : g p = i) (h1 : ch p = isC h i) (h2 : sw p = isS h i) (h3 : te p = retainedTerminal h i)
    (h4 : a p = chunkRank (mosaicRequests h) i) (h5 : w p = sweepRank (mosaicRequests h) i) : pieceRows h i = (own ch sw te p).map (real g a w) := by
  unfold pieceRows own
  rw [h1,h2,h3]
  unfold isC isS retainedTerminal
  cases e : (mosaicRequests h)[i]? with
  | none => simp
  | some r => cases r <;> simp [MosaicRequest.isChunk, MosaicRequest.isSweep, real, h4, h5, hi]

/-- **The rows of the block.** -/
theorem rows_read (hg : c.groups = [J]) (hl : Line c.key.requests J) {x : PalmSample} {P : ℝ} {m : MosaicMarks} (hR : c.Realized x P m) (b : Fin c.blocks)
    {rv : BoundaryPort → BoundaryPort → Bool} {cn : BoundaryPort → BoundaryPort → ℕ}
    (hrv : ∀ s t, rv s t = transportReversed (chartInterface x P c.key.requests m (num J s.1,s.2)) (chartInterface x P c.key.requests m (num J t.1,t.2)))
    (hcn : ∀ s t, cn s t = (transportValues (chartInterface x P c.key.requests m (num J s.1,s.2)) (chartInterface x P c.key.requests m (num J t.1,t.2)) (rv s t)).length) :
    c.rows[b] = (sk c J rv cn).dedup.map (re c J) := by
  have e1 : c.rows = [(J.flatMap (pieceRows c.key.requests) ++ transportRows x P c.key.requests m J).dedup] := by
    have := congrArg FiniteChartCode.rows hR.2
    rw [← this]; simp only [finiteChartCode, hg]; rfl
  have e2 : c.rows[b] = (J.flatMap (pieceRows c.key.requests) ++ transportRows x P c.key.requests m J).dedup := by
    have hb : b.val = 0 := by have := b.2; simp only [FiniteChartCode.blocks, e1, List.length_singleton] at this; omega
    rw [Fin.getElem_fin]
    have : c.rows[b.val]? = some (J.flatMap (pieceRows c.key.requests) ++ transportRows x P c.key.requests m J).dedup := by rw [e1, hb]; rfl
    exact (List.getElem?_eq_some_iff.1 this).2
  rw [e2, sk, re, ← dedup_real (sharp hl)]
  congr 1
  unfold skel
  rw [List.map_append]
  have hp : ∀ o, J.flatMap (piecePorts · o) = (ports J.length o).map fun s => (num J s.1,s.2) := fun o => by
    conv_lhs => rw [eq_range J]
    rw [List.flatMap_map, ports, List.map_flatMap]; rfl
  congr 1
  · conv_lhs => rw [eq_range J]
    rw [List.flatMap_map, List.map_flatMap, List.flatMap_def, List.flatMap_def]
    refine congrArg _ (List.map_congr_left fun p _ => ?_)
    exact piece_real _ _ _ _ _ _ _ _ p rfl rfl rfl rfl rfl rfl
  · unfold transportRows
    rw [hp, hp, List.flatMap_map, List.map_flatMap, List.flatMap_def, List.flatMap_def]
    refine congrArg _ (List.map_congr_left fun s _ => ?_)
    rw [List.flatMap_map, List.map_flatMap, List.flatMap_def, List.flatMap_def]
    refine congrArg _ (List.map_congr_left fun t _ => ?_)
    unfold pair
    rw [List.map_flatMap, hcn, ← hrv]
    refine congrArg List.flatten (List.map_congr_left fun r _ => ?_)
    rfl

variable {b : Fin c.blocks} {rv : BoundaryPort → BoundaryPort → Bool} {cn : BoundaryPort → BoundaryPort → ℕ}

theorem legal {q : SlotRowQuery} (hq : q ∈ (sk c J rv cn).dedup) : Legal J.length (fun p => isC c.key.requests (num J p)) (fun p => isS c.key.requests (num J p)) (fun p => retainedTerminal c.key.requests (num J p)) q :=
  (mem_skel (List.mem_dedup.1 hq)).1

theorem layout_sweeps (hl : Line c.key.requests J) (h : c.rows[b] = (sk c J rv cn).dedup.map (re c J)) :
    (compiledLayout c b).sweeps = (sweepsOf (sk c J rv cn).dedup).map fun p => sweepRank (mosaicRequests c.key.requests) (num J p) := by
  rw [← sweeps_real (sharp hl) fun q hq => legal hq]
  change (c.rows[b].filterMap leftOf?).dedup = _
  rw [h]; rfl

theorem layout_chunks (hl : Line c.key.requests J) (h : c.rows[b] = (sk c J rv cn).dedup.map (re c J)) :
    (compiledLayout c b).chunks.map (·.val) = (chunksOf J.length (sk c J rv cn).dedup).map fun p => chunkRank (mosaicRequests c.key.requests) (num J p) := by
  rw [← chunks_real (N := c.key.schema.chunks) (sharp hl) (fun q hq => legal hq) fun p hp => ?_]
  · unfold compiledLayout FiniteChartCode.localChunks
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [show ((List.finRange c.key.schema.chunks).filter fun a => decide (SlotRowQuery.outer a.val ∈ c.rows[b])).map (·.val) =
      ((List.finRange c.key.schema.chunks).map (·.val)).filter fun a => decide (SlotRowQuery.outer a ∈ c.rows[b]) by rw [List.filter_map]; rfl, List.map_coe_finRange_eq_range, h]
    rfl
  · obtain ⟨r,h1,h2⟩ := isC_some (legal hp).2
    exact rank_bound _ _ h1 h2

end
end CriticalFK.P2153
