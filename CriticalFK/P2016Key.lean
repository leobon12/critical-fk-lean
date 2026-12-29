import CriticalFK.P2016Ring

/-! P2016, copy for the `Scene` without `IsProper` of: P2095: **the key of the twin y is k'** (`key_y`). -/
noncomputable section
open Set
open scoped Classical BigOperators
namespace CriticalFK.P2016.T2095
open I01 P1402 P1893 P1987
open P1302 (callers childStep entered stopStep codeOf)
open P1752 (pieceOf durOf outerOf sweepSet)
open P1598 (rq pc sI sR sw s_spec cI cR sl c_spec stepAt codeItem sweepItems restOf termDisk InSweep ringRuns)

variable {c : FiniteChartCode} {P P' : ℝ} {m m' : MosaicMarks} {x y : PalmSample} {k' : RawChartKey c} {B : Blueprint} {W : Views}
  {a : S12.Address} {t u : MosaicTime} {j : ℕ}
variable (S : Scene c P m x P' k' m' B W y) (E : Echo c P m x P' k' m' y) (D : Draft c P' m' y)
include S E D

theorem first_y (q : S12.CoordinateKey) (hq : q ∈ c.key.schema.first) (hn : ∀ a j, q ≠ .freshMark a j) :
    mosaicFirstValue y P' c.key.requests m' q = val c k' q := by
  have hq' : q ∈ (mosaicSchema (mosaicRequests c.key.requests)).first := by
    rcases List.mem_append.1 hq with h | h
    · exact (List.mem_filter.1 h).1
    · obtain ⟨b, -, rfl⟩ := List.mem_map.1 h; exact absurd rfl (hn _ _)
  obtain ⟨⟨r, i⟩, hi, hq'⟩ := List.mem_flatMap.1 hq'
  have hi : (rq c)[i]? = some r := List.mem_zipIdx_iff_getElem?.1 hi
  have hout : r.isChunk = true → mosaicFirstValue y P' c.key.requests m' (.outer (chunkRank (rq c) i)) = val c k' (.outer (chunkRank (rq c) i)) := by
    intro hc
    have hj : chunkRank (rq c) i < c.key.schema.chunks := (List.getElem?_eq_some_iff.1 (P865.filter_get MosaicRequest.isChunk _ hi hc)).1
    have h1 := (runs_y S E D ⟨_, hj⟩).2.2.1
    have h2 := (outer_val S ⟨_, hj⟩).1
    rw [← h2, ← h1]
    simp only [mosaicFirstValue]
    cases pieceWithChunk (finiteMosaicPieces y P' c.key.requests m') (chunkRank (rq c) i) <;> rfl
  cases r with
  | terminal a t => simp [requestCoordinates] at hq'
  | fresh a =>
    simp only [requestCoordinates, List.mem_singleton] at hq'
    exact absurd hq' (hn _ _)
  | central t u | face a ε | chunk a ε t u =>
    simp only [requestCoordinates, List.mem_singleton] at hq'
    subst hq'
    exact hout rfl
  | sweep a t u =>
    have hs : sweepRank (rq c) i < c.key.schema.sweeps := (List.getElem?_eq_some_iff.1 (P865.filter_get MosaicRequest.isSweep _ hi rfl)).1
    have e1 := P865.sweep_value (x := y) (P := P') (m := m') hi rfl
    have f1 := P1117.sweep_endpoint (c := codeAt c P' m' y) (st_y D).real e1
    have f2 : wordEndpoint ((actualSweep y P' c.key.requests m' (sweepRank (rq c) i)).map Prod.fst) = _ := f1
    rw [word_y S E D hs, S.sound.ends _ hs] at f2
    simp only [requestCoordinates, List.mem_cons, List.not_mem_nil, or_false] at hq'
    rcases hq' with rfl | rfl
    · simp only [mosaicFirstValue]
      rw [e1]
      exact (congrArg Prod.fst f2).symm
    · simp only [mosaicFirstValue]
      rw [e1]
      exact (congrArg Prod.snd f2).symm
  | bridge a ε =>
    simp only [requestCoordinates, List.mem_singleton] at hq'
    subst hq'
    obtain ⟨l, e', f, h1, -, h3, -, h5, -⟩ := jump_y S E hi rfl
    obtain ⟨l', -, s, -, n', f', q1, -, -, q2, q3⟩ := S.drawn.bridge i a ε hi
    cases h1.symm.trans q1
    have hs : e'.step = .bridge s n' := congrArg Prod.fst (Option.some.inj (h3.symm.trans q2))
    simp only [mosaicFirstValue]
    rw [P1598.pc_get hi, ← q3]
    simp [h5, hs]

omit E D in
theorem mark_y (b : BirthMark) (hb : b ∈ c.key.marks) : birthMarkValue y b = val c k' (.freshMark (Encodable.encode b.1) b.2) := by
  have G := st_x S
  obtain ⟨a, ha, hr, h1, -⟩ := P1598.mark_source G.real hb
  obtain ⟨d, hd⟩ := G.caller ha
  have g1 := (P1598.birth_data G.real ha hd).1
  have g2 := P1984.birth_birth G ha hd
  obtain ⟨b, n⟩ := b
  dsimp only at h1 ⊢
  rw [← h1] at g1 g2
  obtain ⟨d', hd', -, -, hf, hc, hs, -⟩ := S.plays.2 b g1
  have hfr : d'.fresh = true := hf.2 ((S.birth b g1).trans g2)
  cases n with
  | zero =>
    have h := congrArg (fun o => o.source) hc
    simp only [codeOf, hfr, and_self, ite_true, Option.some.injEq] at h
    rw [← S.drawn.source b hb, ← h]
    simp only [birthMarkValue, hd']
  | succ i =>
    obtain ⟨v, h2, h3⟩ := S.drawn.entry b i hb
    have hs := hs hfr
    rw [← h3]
    have hi := (List.getElem?_eq_some_iff.1 h2).1
    rw [← hs] at h2
    unfold P1920.slotsOf at h2
    rw [List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.some.injEq] at h2
    simp only [birthMarkValue, hd']
    exact congrArg Nat.cast h2

theorem coords_y : (chartCoordinates c.key y P' m').Y = k'.2.2.1 ∧ (chartCoordinates c.key y P' m').e = keyDiscrepancy c k' := by
  constructor
  · funext i
    have hmem : c.key.schema.first[i] ∈ c.key.schema.first := List.getElem_mem _
    rw [← P1302.firstValue_at (P1736.schema_nodup (st_x S).real) k'.2.2.1 i]
    change _ = val c k' c.key.schema.first[i]
    simp only [chartCoordinates]
    split
    · rename_i a j h
      rw [h] at hmem ⊢
      rcases List.mem_append.1 hmem with h1 | h1
      · have := (List.mem_filter.1 h1).2; simp at this
      · obtain ⟨b, hb, h2⟩ := List.mem_map.1 h1
        cases h2
        rw [Encodable.encodek, Option.getD_some]
        exact mark_y S _ hb
    · rename_i h
      exact first_y S E D _ hmem h
  · funext j
    have h : ((actualChunkRuns y P' c.key.requests m' j).sum : ℤ) -
      (((pieceWithChunk (finiteMosaicPieces y P' c.key.requests m') j).map (·.outerCount)).getD 0 : ℕ) = (chartCoordinates c.key y P' m').e j :=
        P1117.chunk_discrepancy (c := codeAt c P' m' y) (st_y D).real j
    obtain ⟨-, h1, h2, -⟩ := runs_y S E D j
    rw [← h, h1, h2]; ring

theorem raw_y (b : Fin c.blocks) : actualReferenceRaw c b y P' m' = (k'.1 b).1.1 := by
  have h4 : actualReferenceRaw c b y P' m' = P1984.rawG (fun i => actualSweep y P' c.key.requests m' (compiledLayout c b).sweeps[i])
      (fun i => ((pieceWithChunk (finiteMosaicPieces y P' c.key.requests m') (compiledLayout c b).chunks[i].val).map (·.outerCount)).getD 0)
      (fun i => actualChunkRuns y P' c.key.requests m' (compiledLayout c b).chunks[i].val) := rfl
  have e1 : (fun i : Fin (compiledLayout c b).sweeps.length => actualSweep y P' c.key.requests m' (compiledLayout c b).sweeps[i]) =
      fun i => List.ofFn ((k'.1 b).1.1.1.2 i) := funext fun i => kept_y S E D b i
  have e2 : (fun i : Fin (compiledLayout c b).chunks.length =>
      ((pieceWithChunk (finiteMosaicPieces y P' c.key.requests m') (compiledLayout c b).chunks[i].val).map (·.outerCount)).getD 0) =
      (k'.1 b).1.1.2.1 := funext fun i => by
    have h1 := (runs_y S E D (compiledLayout c b).chunks[i]).2.2.1
    have h2 := (outer_val S (compiledLayout c b).chunks[i]).1
    rw [(S.sound.outer b i).1] at h2
    exact h1.trans (Int.ofNat.inj h2)
  have e3 : (fun i : Fin (compiledLayout c b).chunks.length => actualChunkRuns y P' c.key.requests m' (compiledLayout c b).chunks[i].val) =
      (k'.1 b).1.1.2.2 := funext fun i => (runs_y S E D (compiledLayout c b).chunks[i]).2.2.2 b i rfl
  rw [h4, e1, e2, e3]
  obtain ⟨⟨L, w⟩, n, r⟩ := (k'.1 b).1.1
  unfold P1984.rawG
  refine Prod.ext (Sigma.ext (funext fun i => List.length_ofFn) ?_) rfl
  dsimp only
  refine Function.hfunext rfl fun i i' hi => ?_
  cases hi
  refine Function.hfunext (by rw [List.length_ofFn]) fun q q' hq => ?_
  have hq' : q.val = q'.val := by
    have hl : (List.ofFn (w i)).length = L i := List.length_ofFn
    exact (Fin.heq_ext_iff hl).1 hq
  refine heq_of_eq ?_
  rw [Fin.getElem_fin, List.getElem_ofFn]
  exact congrArg (w i) (Fin.ext hq')

/-- **The key of the twin.** -/
theorem key_y : keyOf c P' m' y = k' := by
  obtain ⟨h2, h3⟩ := coords_y S E D
  unfold keyOf rawChartKey
  refine Prod.ext (funext fun b => ?_) (Prod.ext (funext fun j => ?_) (Prod.ext h2 (funext fun i => ?_)))
  · unfold actualBlockAtom
    refine Prod.ext (Prod.ext (raw_y S E D b) ?_) (funext fun i => disk_y S E D b i)
    dsimp only
    rw [h2, h3]
    exact S.sound.rows b
  · dsimp only
    split_ifs with h
    · exact (S.sound.chunk j h).symm
    · rw [h3]
      unfold keyDiscrepancy
      rw [Finset.sum_eq_zero fun b _ => P1298.localDiscrepancy_off c b (k'.1 b) j fun hj => h ⟨b, (P1117.mem_chunks b j).2 hj⟩, add_zero]
  · dsimp only
    split_ifs with h
    · exact (S.sound.sweep i h).symm
    · rw [word_y S E D i.isLt, P1298.keyWord_free c k' i h, dite_eq_left i.isLt]

end CriticalFK.P2016.T2095
