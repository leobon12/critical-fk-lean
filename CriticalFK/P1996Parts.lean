import CriticalFK.P1996Pieces
import CriticalFK.P1823Plan

/-! P1996: all parts of twins at one pair of good samples (`parts_match`), from what each surface shows (`Read`) and the relations of P598. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1996
open I01 P701 P1621 P1622 P598 P1998

/-! ### One surface -/
section One
variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {c : FiniteChartCode} {b : Fin c.blocks} {z : Ω × MosaicMarks}

theorem limit_mono {A B : ∀ j, Set (ST1.FlagSphere (ST1.representative (x.primary.finite j z.1).2.1.1.1).1.val)} (h : ∀ j, A j ⊆ B j) :
    spatialUpperLimit (fun j => gaugePlacement .marks x z.1 j '' A j) ⊆ spatialUpperLimit fun j => gaugePlacement .marks x z.1 j '' B j :=
  iInter_mono fun _ => closure_mono (iUnion₂_mono fun j _ => image_mono (h j))

theorem block_get (x : PalmSample) (P : ℝ) (m : MosaicMarks) (k : ℕ) : (blockPiece c b x P m k).map (·.request) = P1823.pieceRequest c b k := by
  unfold blockPiece P1823.pieceRequest
  cases (c.groups.getD b.val [])[k]? with
  | none => rfl
  | some i =>
    show ((finiteMosaicPieces x P c.key.requests m)[i]?).map (·.request) = (mosaicRequests c.key.requests)[i]?
    cases h : (mosaicRequests c.key.requests)[i]? with
    | none => simp [finiteMosaicPieces, h]
    | some r =>
      rw [P1179.pieces_get h]
      refine congrArg some ?_
      cases r with
      | face a ε => unfold readMosaicPiece; dsimp only; split <;> rfl
      | bridge a ε => unfold readMosaicPiece; dsimp only; split <;> rfl
      | chunk a ε t u => unfold readMosaicPiece; dsimp only; split <;> rfl
      | _ => rfl

/-- Same limit if the parts of the piece agree. -/
theorem limit_congr {F F' : PartText} {k : ℕ} {u w u' w' : ℚ} (h : ∀ {x : PalmSample} (p : MosaicPiece x), P1823.pieceRequest c b k = some p.request → F p u (min w 1) = F' p u' (min w' 1)) :
    limitOf F x c b z (.inr (k,u,w)) = limitOf F' x c b z (.inr (k,u',w')) := by
  unfold limitOf
  congr 1; funext j; congr 1
  show ((blockPiece ..).map _).getD ∅ = ((blockPiece ..).map _).getD ∅
  have := block_get (c := c) (b := b) (x.primary.finite j z.1) (x.primary.scale j) z.2 k
  cases hp : blockPiece c b (x.primary.finite j z.1) (x.primary.scale j) z.2 k with
  | none => rfl
  | some p => rw [hp] at this; exact h p this.symm

theorem limit_whole (k : ℕ) : limitOf MosaicPiece.part x c b z (.inr (k,0,1)) = wholePiece x c b z k := by
  unfold limitOf wholePiece
  congr 1; funext j; congr 1
  show ((blockPiece ..).map _).getD ∅ = ((blockPiece ..).map _).getD ∅
  simp only [min_self, K14.part_full]

theorem limit_sub (k : ℕ) (u w : ℚ) : limitOf P1856.part x c b z (.inr (k,u,w)) ⊆ wholePiece x c b z k := by
  refine limit_mono fun j => ?_
  change ((blockPiece c b (x.primary.finite j z.1) (x.primary.scale j) z.2 k).map fun p => P1856.part p u (min w 1)).getD ∅ ⊆
    ((blockPiece c b (x.primary.finite j z.1) (x.primary.scale j) z.2 k).map (·.cell)).getD ∅
  cases blockPiece c b (x.primary.finite j z.1) (x.primary.scale j) z.2 k with
  | none => exact subset_rfl
  | some p => exact ring_sub p (min_le_right _ _)

/-- Whole pieces and entries stay in W. -/
theorem inside_of {W : Set ℂ} (h : PlacesInside W (blockPlaces .marks x c b z)) :
    (∀ k, wholePiece x c b z k ⊆ pt '' W) ∧ ∀ i e, limitOf P1856.part x c b z (.inl (i,e)) ⊆ pt '' W := by
  obtain ⟨n, h1, h2⟩ := h
  have key (q : RefineCode) (hq : wholePart (Encodable.encode q)) : spatialUpperLimit (fun j => gaugePlacement .marks x z.1 j ''
      I01.refinedCell c b (x.primary.finite j z.1) (x.primary.scale j) z.2 q) ⊆ pt '' W := by
    have h3 := h2 _ hq
    have e : refineCode (Encodable.encode q) = q := by unfold refineCode; rw [Encodable.encodek]; rfl
    simp only [blockPlaces, e, decide_eq_false_iff_not] at h3
    intro y hy
    by_contra h4
    exact h3 ⟨y, hy, h1 h4⟩
  have e (q : RefineCode) : refineCode (Encodable.encode q) = q := by unfold refineCode; rw [Encodable.encodek]; rfl
  refine ⟨fun k => ?_, fun i a => key (.inl (i,a)) (by unfold wholePart; rw [e]; trivial)⟩
  have h3 := key (.inr (k,0,1)) (by unfold wholePart; rw [e]; exact ⟨rfl, rfl⟩)
  refine Subset.trans (le_of_eq ?_) h3
  unfold wholePiece
  congr 1; funext j; congr 1
  show ((blockPiece ..).map _).getD ∅ = ((blockPiece ..).map _).getD ∅
  simp [K14.part_full]

theorem read_of {l : ℕ → Spot} (h2 : ∀ (A : P1823.Parts x.primary z.1) (a : S12.Address) (s t : ℝ≥0),
      (P1823.FollowsWindow x.primary z.1 A a s t → spatialUpperLimit (fun j => gaugePlacement .marks x z.1 j '' A j) = span (surfaceInput x z.1) a s t) ∧
      (P1823.FollowsRest x.primary z.1 A a s → spatialUpperLimit (fun j => gaugePlacement .marks x z.1 j '' A j) = rest .marks (surfaceInput x z.1) a s))
    (h : Located x c b z l) (h3 : EntriesAt x c b z l) : Read x c b z l where
  sweep k hk := ⟨(h.sweep k hk).1, fun u w huw => (h2 _ _ _ _).1 ((h.sweep k hk).2 u w huw)⟩
  terminal k hk := ⟨(h.terminal k hk).1, (h.terminal k hk).2.1, (h2 _ _ _ 0).2 (h.terminal k hk).2.2⟩
  entries := h3
end One

/-! ### Assembly -/

theorem mem_kind {c : FiniteChartCode} {b : Fin c.blocks} {k n : ℕ} (h : kindAt c b k = some n) : ∃ r, P1823.pieceRequest c b k = some r ∧ requestKind r = n :=
  Option.map_eq_some_iff.1 h

theorem ring_kind {r : MosaicRequest} (h : requestKind r ∈ ({1, 3, 4, 5} : Set ℕ)) (h1 : requestKind r ≠ 1) : P1823.isRing r = true := by
  cases r with
  | face | chunk | central => rfl
  | sweep => exact absurd rfl h1
  | _ => simp [requestKind] at h

/-- All parts of twins at one pair of good samples. -/
theorem parts_match {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {x : RawSurfaceData Ω} {y : RawSurfaceData Ω'} {t : ℝ} (ht : 0 < t) {z a : ℂ} (ha : a ≠ 0) {K : Set ℂ} {W : Window}
    {e e' : LocalChartType} {q : (Ω × MosaicMarks) × (Ω' × MosaicMarks)} (hd : Function.Injective (surfaceInput x q.1.1).2.1.1.1.2)
    (hP : (seenBy t z a (surfaceInput x q.1.1),surfaceInput y q.2.1) ∈ Passages .marks (points W)) (hE : (seenBy t z a (surfaceInput x q.1.1),surfaceInput y q.2.1) ∈ Ends .marks (points W))
    (hU : Unique (surfaceInput y q.2.1)) (h : MovedCharts x y z a K W e e' q) (g : Grouped e.1 e.2) (g' : Grouped e'.1 e'.2)
    {l l' : ℕ → Spot} (hx : Read x e.1 e.2 q.1 l) (hy : Read y e'.1 e'.2 q.2 l')
    (hR : ∀ k, (∃ r, P1823.pieceRequest e.1 e.2 k = some r ∧ P1823.isRing r = true) → ∀ u w : ℚ,
      limitOf P1856.part y e'.1 e'.2 q.2 (.inr (k,u,w)) = affineSphere z a ⁻¹' limitOf P1856.part x e.1 e.2 q.1 (.inr (k,u,w))) (p : RefineCode) :
    limitOf P1856.part y e'.1 e'.2 q.2 p = affineSphere z a ⁻¹' limitOf P1856.part x e.1 e.2 q.1 p := by
  obtain ⟨hgx, -, hl, hw⟩ := h
  have hin := (inside_of hgx.2.2).1
  have r0 : 0 < t⁻¹ := inv_pos.2 ht
  have cut0 (s r : ℝ≥0) : cutTime s r 0 = s := by simp [cutTime]
  have cut1 {s r : ℝ≥0} (h : s < r) : cutTime s r (min 1 1) = r := by simp [cutTime, add_tsub_cancel_of_le h.le]
  have wx (k) (hk : kindAt e.1 e.2 k = some 1) : wholePiece x e.1 e.2 q.1 k = span (surfaceInput x q.1.1) (l k).1 (l k).2.1 (l k).2.2 := by
    obtain ⟨⟨_, _, h1, _⟩, h2⟩ := hx.sweep k hk
    rw [← limit_whole, h2 0 1 (by norm_num), cut0, cut1 h1]
  have wy (k) (hk : kindAt e'.1 e'.2 k = some 1) : wholePiece y e'.1 e'.2 q.2 k = span (surfaceInput y q.2.1) (l' k).1 (l' k).2.1 (l' k).2.2 := by
    obtain ⟨⟨_, _, h1, _⟩, h2⟩ := hy.sweep k hk
    rw [← limit_whole, h2 0 1 (by norm_num), cut0, cut1 h1]
  have sweeps (k) (hk : kindAt e.1 e.2 k = some 1) := by
    have hk' := (kind_same hl k).symm.trans hk
    exact sweep_twin ht ha hd W hP hU (hx.sweep k hk).1 (hy.sweep k hk').1 (wx k hk ▸ hin k) (by rw [← wx k hk, ← wy k hk', hw k])
  have ends (k) (hk : kindAt e.1 e.2 k = some 6) := by
    have hk' := (kind_same hl k).symm.trans hk
    obtain ⟨h1, h2, h3⟩ := hx.terminal k hk
    obtain ⟨h4, h5, h6⟩ := hy.terminal k hk'
    rw [limit_whole] at h3 h6
    exact end_twin ht ha hd W hE hU h1 h2 h4 (h3 ▸ hin k) (by rw [← h3, ← h6, hw k])
  rcases p with ⟨i, d⟩ | ⟨k, u, w⟩
  · show limitOf MosaicPiece.part y e'.1 e'.2 q.2 (.inl (i,d)) = _ ⁻¹' limitOf MosaicPiece.part x e.1 e.2 q.1 (.inl (i,d))
    cases hi : terminalAt e.1 e.2 i with
    | some k =>
      have hi' := (terminal_same hl g g' i).symm.trans hi
      obtain ⟨hk, h1⟩ := hx.entries.root i k hi
      obtain ⟨hk', h2⟩ := hy.entries.root i k hi'
      cases d with
      | nil => rw [h1, h2, ← (hx.terminal k hk).2.2, ← (hy.terminal k hk').2.2, limit_whole, limit_whole, hw k]
      | cons n d => rw [hx.entries.below i k hi, hy.entries.below i k hi']; exact (ends k hk).ranked r0 n d
    | none =>
      have h1 : (compiledLayout e.1 e.2).terminals.length ≤ i := List.getElem?_eq_none_iff.1 (Option.map_eq_none_iff.1 hi)
      have h2 := same_count hl
      rw [hx.entries.swept i h1, hy.entries.swept i (h2 ▸ h1), ← h2]
      have hk : {k | kindAt e'.1 e'.2 k = some 1} = {k | kindAt e.1 e.2 k = some 1} := by ext k; exact iff_of_eq (by rw [mem_ofPred_eq, mem_ofPred_eq, kind_same hl k])
      rw [hk]
      exact (Twins.iUnion fun k hk => (sweeps k hk).2).ranked r0 _ d
  · by_cases hk : kindAt e.1 e.2 k = some 1
    · have hk' := (kind_same hl k).symm.trans hk
      obtain ⟨r, r1, r2⟩ := mem_kind hk
      obtain ⟨r', r1', r2'⟩ := mem_kind hk'
      have ex : limitOf P1856.part x e.1 e.2 q.1 (.inr (k,u,w)) = limitOf MosaicPiece.part x e.1 e.2 q.1 (.inr (k,u,w)) := limit_congr fun p hp => ring_part p (by
        rw [r1] at hp; cases hp; rw [r2]; decide) _ _
      have ey : limitOf P1856.part y e'.1 e'.2 q.2 (.inr (k,u,w)) = limitOf MosaicPiece.part y e'.1 e'.2 q.2 (.inr (k,u,w)) := limit_congr fun p hp => ring_part p (by
        rw [r1'] at hp; cases hp; rw [r2']; decide) _ _
      rw [ex, ey]
      by_cases huw : max u 0 < min w 1
      · rw [(hx.sweep k hk).2 u w huw, (hy.sweep k hk').2 u w huw]
        exact (sweeps k hk).1 u w huw
      · have none {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω) (e : LocalChartType) (z : Ω × MosaicMarks) (hk : kindAt e.1 e.2 k = some 1) :
            limitOf MosaicPiece.part x e.1 e.2 z (.inr (k,u,w)) = ∅ := by
          obtain ⟨r, r1, r2⟩ := mem_kind hk
          refine P1823.upperLimit_empty (.of_forall fun j => image_eq_empty.2 ?_)
          show ((blockPiece ..).map _).getD ∅ = ∅
          have := block_get (c := e.1) (b := e.2) (x.primary.finite j z.1) (x.primary.scale j) z.2 k
          cases hp : blockPiece e.1 e.2 (x.primary.finite j z.1) (x.primary.scale j) z.2 k with
          | none => rfl
          | some p =>
            rw [hp, r1] at this
            cases hr : p.request with
            | sweep n s s' => exact P1866.part_empty hr (by rwa [min_assoc, min_self])
            | _ => rw [Option.map_some, hr] at this; cases this; cases r2
        rw [none x e q.1 hk, none y e' q.2 hk', preimage_empty]
    · by_cases hr : ∃ r, P1823.pieceRequest e.1 e.2 k = some r ∧ P1823.isRing r = true
      · exact hR k hr u w
      · have key {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω) (e : LocalChartType) (z : Ω × MosaicMarks) (h1 : ∀ n ∈ ({1, 3, 4, 5} : Set ℕ), kindAt e.1 e.2 k ≠ some n) :
            limitOf P1856.part x e.1 e.2 z (.inr (k,u,w)) = wholePiece x e.1 e.2 z k := by
          rw [← limit_whole]
          refine limit_congr fun p hp => ?_
          have h2 (n) (hn : n ∈ ({1, 3, 4, 5} : Set ℕ)) : requestKind p.request ≠ n := fun h => h1 n hn (by unfold kindAt; rw [hp, ← h]; rfl)
          have h3 : requestKind p.request ∉ ({1, 3, 4, 5} : Set ℕ) := fun h => h2 _ h rfl
          rw [ring_part p (h2 3 (by simp)), part_whole p h3, part_whole p h3]
        have h1 : ∀ n ∈ ({1, 3, 4, 5} : Set ℕ), kindAt e.1 e.2 k ≠ some n := by
          intro n hn h
          obtain ⟨r, r1, r2⟩ := mem_kind h
          have hn1 : n ≠ 1 := fun h' => hk (h' ▸ h)
          refine hr ⟨r, r1, ?_⟩
          exact ring_kind (r2 ▸ hn) (r2 ▸ hn1)
        rw [key x e q.1 h1, key y e' q.2 fun n hn => kind_same hl k ▸ h1 n hn, hw k]

end CriticalFK.P1996
