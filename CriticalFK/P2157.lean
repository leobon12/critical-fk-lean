import CriticalFK.P2157Same
import CriticalFK.P1984Key

/-! P2157: `P2119.Gap4`. Two charts with the same steps, places and lists, and the same fillings but one nuisance filling, have the same raw key. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2157
open I01 P1302 P1598 S03 P873 P872 P865

variable {c : FiniteChartCode} {x y : PalmSample} {P : ℝ} {m : MosaicMarks} {N : ℕ}

/-- The birth of a caller which reads its target reads its own. -/
theorem birth_reads (hx : P2119.Good c P m x) : ∀ (n : ℕ) (a : S12.Address), a.length = n → readsTarget c a → readsTarget c (poolBirth x a) := by
  intro n
  induction n with
  | zero =>
    intro a hl h
    cases hf : P1920.freshAt x a with
    | true => rwa [(P2119.birth_iff hx (P1920.reads_mem h)).1 hf]
    | false => exact absurd (List.eq_nil_of_length_eq_zero hl) (P2119.birth_up hx (P1920.reads_mem h) hf).1
  | succ n ih =>
    intro a hl h
    have ha := P1920.reads_mem h
    cases hf : P1920.freshAt x a with
    | true => rwa [(P2119.birth_iff hx ha).1 hf]
    | false =>
      obtain ⟨h1, h2, h3⟩ := P2119.birth_up hx ha hf
      rw [h3]
      exact ih _ (by rw [List.length_dropLast]; omega) (P2119.child_reads hx ha h1 h2)

namespace Two
variable (F : Two c P m N x y)
include F

theorem ring (j : Fin c.key.schema.chunks) : ringRuns (sl c y P m j) = ringRuns (sl c x P m j) := by
  rcases chunk_cases (c_spec j).2.1 with ⟨t, u, hr⟩ | hj
  · rw [ring_central ⟨t, u, by rw [sl_request, hr]⟩, ring_central ⟨t, u, by rw [sl_request, hr]⟩, F.pair.runs]
  · obtain ⟨e, s, runs, g1, g2, g3, g4, -⟩ := chunk_face F.left.real.1 (c_spec j).1 (c_spec j).2.1 hj
    obtain ⟨e', s', runs', g1', g2', g3', g4', -⟩ := chunk_face F.right.real.1 (c_spec j).1 (c_spec j).2.1 hj
    obtain ⟨-, -, -, h3, h4, ha⟩ := F.left.jump_data (c_spec j).1 hj
    rw [(F.ends (c_spec j).1).1] at g3'
    have h := F.step ha (by omega) g3 g3'
    rw [g2, g2'] at h
    cases h
    exact g4'.trans g4.symm

theorem runs (j : Fin c.key.schema.chunks) : actualChunkRuns y P c.key.requests m j = actualChunkRuns x P c.key.requests m j := by
  obtain ⟨-, -, h1, h2⟩ := F.pair.place _ _ (c_spec j).1
  change (sl c y P m j).outerStart = (sl c x P m j).outerStart at h1
  change (sl c y P m j).outerStop = (sl c x P m j).outerStop at h2
  rw [(slice_runs F.left.real.1 j).1, (slice_runs F.right.real.1 j).1, F.ring, h1, h2]

/-- **The marks of the births.** -/
theorem mark {b : BirthMark} (hb : b ∈ c.key.marks) : birthMarkValue y b = birthMarkValue x b := by
  obtain ⟨a, ha, hr, h1, h2⟩ := mark_source F.left.real hb
  have K := F.pair.kin
  obtain ⟨d, hd⟩ := F.left.caller ha
  obtain ⟨d', hd'⟩ := F.right.caller ha
  have hbirth := K.birth ha
  obtain ⟨b, n⟩ := b
  dsimp only at h1 h2
  rcases h2 with rfl | ⟨j, h2, rfl⟩
  · obtain ⟨-, D, e, g2, -⟩ := birth_data F.left.real ha hd
    obtain ⟨-, D', e', g2', -⟩ := birth_data F.right.real ha hd'
    have h := K.src _ (birth_reads F.good _ a rfl hr) _ _ g2 (hbirth ▸ g2') rfl rfl
    rw [hbirth, ← h1] at g2'
    rw [← h1] at g2
    simp only [birthMarkValue, g2, g2', h]
  · obtain ⟨φ, hφ⟩ := K.perm
    have I := K.img hφ ha hd hd'
    have hu : P1984.Uses c x a := .inl hr
    have e1 := target_value F.left.real ha hd j
    have e2 := target_value F.right.real ha hd' j
    rw [hbirth, ← h1] at e2
    rw [← h1] at e1
    rw [← e1, ← e2, I.target_at hu (P2119.index_lt hr h2), I.org hu, Option.map_map]
    congr 3
    exact funext fun v => P1984.idxOf_map φ _ v

/-- What `P1984.Game.key` uses. -/
theorem same : P1984.Same c P m x y where
  moves := F.moves
  sweep := F.kept_sweep
  count := fun j => by rw [F.runs]
  sum := fun j => by rw [F.runs]
  runs := fun j _ => F.runs j
  disk := fun b q hq => F.disk ⟨b, hq⟩
  mark := fun b hb => F.mark hb

theorem counts (j : Fin c.key.schema.chunks) : ((pieceWithChunk (finiteMosaicPieces y P c.key.requests m) j).map (·.outerCount)).getD 0 =
    ((pieceWithChunk (finiteMosaicPieces x P c.key.requests m) j).map (·.outerCount)).getD 0 := by
  rw [← chunk_count, ← chunk_count, F.runs]

theorem first (q : S12.CoordinateKey) (hq : q ∈ c.key.schema.first) (hn : ∀ a j, q ≠ .freshMark a j) :
    mosaicFirstValue y P c.key.requests m q = mosaicFirstValue x P c.key.requests m q := by
  have hq' : q ∈ (mosaicSchema (mosaicRequests c.key.requests)).first := by
    rcases List.mem_append.1 hq with h | h
    · exact (List.mem_filter.1 h).1
    · obtain ⟨b, -, rfl⟩ := List.mem_map.1 h; exact absurd rfl (hn _ _)
  obtain ⟨⟨r, i⟩, hi, hq'⟩ := List.mem_flatMap.1 hq'
  have hi : (rq c)[i]? = some r := List.mem_zipIdx_iff_getElem?.1 hi
  have hside : ∀ s, r.isSweep = true → s = sweepRank (rq c) i →
      ((pieceWithSweep (finiteMosaicPieces y P c.key.requests m) s).map (·.sideChange)) =
      (pieceWithSweep (finiteMosaicPieces x P c.key.requests m) s).map (·.sideChange) := by
    rintro s hs rfl
    have e1 := P865.sweep_value (x := y) (P := P) (m := m) hi hs
    have e2 := P865.sweep_value (x := x) (P := P) (m := m) hi hs
    have f1 := P1117.sweep_endpoint F.right.real e1
    have f2 := P1117.sweep_endpoint F.left.real e2
    rw [F.same.moves, f2] at f1
    exact (congrArg (Option.map _) e1).trans ((congrArg some f1.symm).trans (congrArg (Option.map _) e2).symm)
  have hout : r.isChunk = true → ((pieceWithChunk (finiteMosaicPieces y P c.key.requests m) (chunkRank (rq c) i)).map (·.outerCount)) =
      (pieceWithChunk (finiteMosaicPieces x P c.key.requests m) (chunkRank (rq c) i)).map (·.outerCount) := by
    intro hc
    have hj : chunkRank (rq c) i < c.key.schema.chunks := by
      have h4 := (List.getElem?_eq_some_iff.1 (P865.outer_value (x := x) (P := P) (m := m) hi hc)).1
      have e := congrArg (fun l => (l.filter MosaicRequest.isChunk).length) (P562.finiteMosaicPieces_requests x P c.key.requests m)
      simp only [List.filter_map, List.length_map, Function.comp_def] at e
      rw [e] at h4
      exact h4
    have h1 := F.counts ⟨_, hj⟩
    have e1 := sl_get (x := y) (P := P) (m := m) ⟨_, hj⟩
    have e2 := sl_get (x := x) (P := P) (m := m) ⟨_, hj⟩
    rw [e1, e2] at h1
    simp only [] at e1 e2
    rw [e1, e2]
    exact congrArg some h1
  cases r with
  | terminal a t => simp [requestCoordinates] at hq'
  | fresh a =>
    simp only [requestCoordinates, List.mem_singleton] at hq'
    exact absurd hq' (hn _ _)
  | central t u | face a ε | chunk a ε t u =>
    simp only [requestCoordinates, List.mem_singleton] at hq'
    subst hq'
    simp only [mosaicFirstValue]
    have h1 := congrArg (Option.map fun n : ℕ => (n : ℤ)) (hout rfl)
    rw [Option.map_map, Option.map_map] at h1
    exact congrArg (fun o => o.getD 0) h1
  | sweep a t u =>
    have h := hside _ rfl rfl
    simp only [requestCoordinates, List.mem_cons, List.not_mem_nil, or_false] at hq'
    rcases hq' with rfl | rfl
    · have := congrArg (Option.map Prod.fst) h
      rw [Option.map_map, Option.map_map] at this
      exact congrArg (fun o => o.getD 0) this
    · have := congrArg (Option.map Prod.snd) h
      rw [Option.map_map, Option.map_map] at this
      exact congrArg (fun o => o.getD 0) this
  | bridge a ε =>
    simp only [requestCoordinates, List.mem_singleton] at hq'
    subst hq'
    obtain ⟨e, h1, h2, h3, h4, ha⟩ := F.left.jump_data hi rfl
    obtain ⟨e', h1', h2', -⟩ := F.right.jump_data hi rfl
    rw [(F.ends hi).1] at h2'
    have h := F.step ha (by omega) h2 h2'
    simp only [mosaicFirstValue]
    rw [pc_get hi, pc_get hi]
    simp [h1, h1', h]

theorem coords : (chartCoordinates c.key y P m).Y = (chartCoordinates c.key x P m).Y ∧
    (chartCoordinates c.key y P m).e = (chartCoordinates c.key x P m).e := by
  constructor
  · funext i
    have hmem : c.key.schema.first[i] ∈ c.key.schema.first := List.getElem_mem _
    simp only [chartCoordinates]
    split
    · rename_i a j h
      rw [h] at hmem
      rcases List.mem_append.1 hmem with h1 | h1
      · have := (List.mem_filter.1 h1).2; simp at this
      · obtain ⟨b, hb, h2⟩ := List.mem_map.1 h1
        cases h2
        rw [Encodable.encodek, Option.getD_some]
        exact F.same.mark _ hb
    · rename_i h
      exact F.first _ hmem h
  · funext j
    rw [← P1117.chunk_discrepancy F.right.real, ← P1117.chunk_discrepancy F.left.real, F.same.sum, F.counts]

theorem key : rawChartKey c y P m = rawChartKey c x P m := by
  obtain ⟨h2, h3⟩ := F.coords
  unfold rawChartKey
  refine Prod.ext (funext fun b => ?_) ?_
  · unfold actualBlockAtom
    refine Prod.ext (Prod.ext ?_ ?_) (funext fun i => ?_)
    · have h4 : ∀ z : PalmSample, actualReferenceRaw c b z P m = P1984.rawG (fun i => actualSweep z P c.key.requests m (compiledLayout c b).sweeps[i])
          (fun i => ((pieceWithChunk (finiteMosaicPieces z P c.key.requests m) (compiledLayout c b).chunks[i].val).map (·.outerCount)).getD 0)
          (fun i => actualChunkRuns z P c.key.requests m (compiledLayout c b).chunks[i].val) := fun _ => rfl
      change actualReferenceRaw c b y P m = actualReferenceRaw c b x P m
      rw [h4, h4]
      congr 1
      · exact funext fun i => F.same.sweep _ ⟨b, List.getElem_mem _⟩
      · exact funext fun i => F.counts _
      · exact funext fun i => F.same.runs _ ⟨b, List.getElem_mem _⟩
    · rw [h2, h3]
    · exact F.same.disk b _ (List.getElem_mem _)
  · rw [h2, h3]
    simp only [F.same.moves]

end Two

/-- **The key does not see a nuisance filling.** -/
theorem Gap4_of : CriticalFK.P2119.Gap4 := fun _ _ hs _ _ _ _ _ _ hx hy p hn =>
  Two.key ⟨P2119.good_iff.2 ⟨hx.1, hs⟩, P2119.good_iff.2 ⟨hy.1, hs⟩, p, hn⟩

end CriticalFK.P2157
#print axioms CriticalFK.P2157.Gap4_of
