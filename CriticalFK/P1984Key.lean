import CriticalFK.P1984Good
import CriticalFK.P1921Back

/-! P1984: the raw key of y is the key of x, if the retained data are the same, and the nuisance data have the same raw moves, numbers and sums. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1984
open I01 S08 S03 P799 P873 P872 P865 P1893
open P1302 (callers childStep readsTarget entered stopStep)
open P1598 (rq pc Item sl sw sR cR c_spec s_spec termDisk sl_get sw_get)
open P1921 (ent)

variable {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {x y : PalmSample} {a a' b : S12.Address} {R : List ℕ} {I : S12.Address → ℕ → Item}
  {Z : S12.Address → Filling}

/-- The pieces of the key which do not follow from the order of the chart. -/
structure Same (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x y : PalmSample) : Prop where
  moves : ∀ i, (actualSweep y P c.key.requests m i).map Prod.fst = (actualSweep x P c.key.requests m i).map Prod.fst
  sweep : ∀ i, c.sweepRetained i → actualSweep y P c.key.requests m i = actualSweep x P c.key.requests m i
  count : ∀ j : Fin c.key.schema.chunks, (actualChunkRuns y P c.key.requests m j).length = (actualChunkRuns x P c.key.requests m j).length
  sum : ∀ j : Fin c.key.schema.chunks, (actualChunkRuns y P c.key.requests m j).sum = (actualChunkRuns x P c.key.requests m j).sum
  runs : ∀ j : Fin c.key.schema.chunks, c.chunkRetained j → actualChunkRuns y P c.key.requests m j = actualChunkRuns x P c.key.requests m j
  disk : ∀ (b : Fin c.blocks), ∀ q ∈ (compiledLayout c b).terminals, termDisk c y P m q = termDisk c x P m q
  mark : ∀ b ∈ c.key.marks, birthMarkValue y b = birthMarkValue x b

/-- The raw data of a block as a function of its own lists. -/
def rawG {n k : ℕ} (A : Fin n → List (S08.RawMove × StepDecoration)) (B : Fin k → ℕ) (C : Fin k → List ℕ) : ReferenceRaw n k :=
  (⟨fun i => (A i).length, fun i q => (A i)[q]⟩, ⟨B, C⟩)

namespace Game
variable (G : Game c P m x y R I Z) (K : Keep c P m x R I) (Sy : P1921.St c P m y) (H : Same c P m x y)
include G K Sy H

omit G K Sy in
theorem counts (j : Fin c.key.schema.chunks) : ((pieceWithChunk (finiteMosaicPieces y P c.key.requests m) j).map (·.outerCount)).getD 0 =
    ((pieceWithChunk (finiteMosaicPieces x P c.key.requests m) j).map (·.outerCount)).getD 0 := by
  rw [← P1598.chunk_count, ← P1598.chunk_count, H.count]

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
    have f1 := P1117.sweep_endpoint Sy.real e1
    have f2 := P1117.sweep_endpoint G.st.real e2
    rw [H.moves, f2] at f1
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
    have h1 := counts H ⟨_, hj⟩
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
    obtain ⟨e, h1, h2, h3, h4, ha⟩ := G.st.jump_data hi rfl
    obtain ⟨e', h1', h2', -⟩ := Sy.jump_data hi rfl
    rw [(G.ends K hi).1] at h2'
    obtain ⟨e₁, e₂, j1, j2, -, j3, -⟩ := G.step ha (t := (pc c x P m i (.bridge a ε)).first) (by omega)
    cases h2.symm.trans j1
    cases h2'.symm.trans j2
    simp only [mosaicFirstValue]
    rw [P1598.pc_get hi, P1598.pc_get hi]
    rcases j3 with ⟨σ, j, g1, g2⟩ | ⟨σ, u, u', g1, g2, -⟩ <;> simp [h1, h1', g1, g2]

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
        exact H.mark _ hb
    · rename_i h
      exact G.first K Sy H _ hmem h
  · funext j
    rw [← P1117.chunk_discrepancy Sy.real, ← P1117.chunk_discrepancy G.st.real, H.sum, counts H]

theorem key : rawChartKey c y P m = rawChartKey c x P m := by
  obtain ⟨h2, h3⟩ := G.coords K Sy H
  unfold rawChartKey
  refine Prod.ext (funext fun b => ?_) ?_
  · unfold actualBlockAtom
    refine Prod.ext (Prod.ext ?_ ?_) (funext fun i => ?_)
    · have h4 : ∀ z : PalmSample, actualReferenceRaw c b z P m = rawG (fun i => actualSweep z P c.key.requests m (compiledLayout c b).sweeps[i])
          (fun i => ((pieceWithChunk (finiteMosaicPieces z P c.key.requests m) (compiledLayout c b).chunks[i].val).map (·.outerCount)).getD 0)
          (fun i => actualChunkRuns z P c.key.requests m (compiledLayout c b).chunks[i].val) := fun _ => rfl
      change actualReferenceRaw c b y P m = actualReferenceRaw c b x P m
      rw [h4, h4]
      congr 1
      · exact funext fun i => H.sweep _ ⟨b, List.getElem_mem _⟩
      · exact funext fun i => counts H _
      · exact funext fun i => H.runs _ ⟨b, List.getElem_mem _⟩
    · rw [h2, h3]
    · exact H.disk b _ (List.getElem_mem _)
  · rw [h2, h3]
    simp only [H.moves]

end Game
end CriticalFK.P1984
