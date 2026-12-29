import CriticalFK.P1598Same

/-! P1598: what two charts with the same key and the same places share. Part 2. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1598
open I01 P1302

variable {c : FiniteChartCode} {x y : PalmSample} {P : ℝ} {m : MosaicMarks}

theorem actual_length {i : ℕ} (h : i < c.key.schema.sweeps) : (sweepItems c x P m i).length = (sw c x P m ⟨i,h⟩).events.length := by
  have := sw_get (x := x) (P := P) (m := m) ⟨i,h⟩
  simp only [sweepItems, List.length_map]
  rw [show pieceWithSweep (finiteMosaicPieces x P c.key.requests m) i = some _ from this]; rfl

section
variable (hk : rawChartKey c x P m = rawChartKey c y P m)
include hk

/-- Retained sweeps have the same steps and fillings, free sweeps the same moves. -/
theorem share_sweep (i : Fin c.key.schema.sweeps) :
    (c.sweepRetained i.val → sweepItems c x P m i = sweepItems c y P m i) ∧
    (sweepItems c x P m i).map (fun z => S08.forgetStep z.1) = (sweepItems c y P m i).map (fun z => S08.forgetStep z.1) := by
  have h1 : c.sweepRetained i.val → sweepItems c x P m i = sweepItems c y P m i := by
    rintro ⟨b, hb⟩
    obtain ⟨n, hn, hin⟩ := List.getElem_of_mem hb
    have h2 := congrArg (fun k : RawChartKey c => (List.ofFn fun q => (k.1 b).1.1.1.2 ⟨n,hn⟩ q)) hk
    have h3 : ∀ w : PalmSample, (List.ofFn fun q => ((rawChartKey c w P m).1 b).1.1.1.2 ⟨n,hn⟩ q) =
        actualSweep w P c.key.requests m i := by
      intro w
      have e : actualSweep w P c.key.requests m i = actualSweep w P c.key.requests m (compiledLayout c b).sweeps[n] := by rw [hin]
      rw [e]
      exact List.ofFn_getElem
    simp only [h3, actual_items] at h2
    have h4 := congrArg (List.map Prod.snd) h2
    simpa only [List.map_map, Function.comp_def, List.map_id'] using h4
  refine ⟨h1, ?_⟩
  by_cases h : c.sweepRetained i.val
  · rw [h1 h]
  · have h2 := congrArg (fun k : RawChartKey c => k.2.2.2 i) hk
    simp only [rawChartKey, h, ite_false, actual_items, List.map_map] at h2
    exact h2

theorem share_discrepancy (hx : c.Realized x P m) (hy : c.Realized y P m) (j : Fin c.key.schema.chunks) :
    (chartCoordinates c.key x P m).e j = (chartCoordinates c.key y P m).e j ∧
    (sl c x P m j).outerCount = (sl c y P m j).outerCount ∧
    (c.chunkRetained j → actualChunkRuns x P c.key.requests m j = actualChunkRuns y P c.key.requests m j) := by
  have h1 : (sl c x P m j).outerCount = (sl c y P m j).outerCount := by
    have h2 := keyOuter_eq j (sl_get (x := x) (P := P) (m := m) j)
    have h3 := keyOuter_eq j (sl_get (x := y) (P := P) (m := m) j)
    rw [hk] at h2
    exact h2.symm.trans h3
  have h4 : c.chunkRetained j → actualChunkRuns x P c.key.requests m j = actualChunkRuns y P c.key.requests m j := by
    rintro ⟨b, hb⟩
    obtain ⟨n, hn, hin⟩ := List.getElem_of_mem hb
    have h2 := congrArg (fun k : RawChartKey c => (k.1 b).1.1.2.2 ⟨n,hn⟩) hk
    have h3 : ∀ w : PalmSample, ((rawChartKey c w P m).1 b).1.1.2.2 ⟨n,hn⟩ = actualChunkRuns w P c.key.requests m j := by
      intro w
      rw [← hin]; rfl
    simpa only [h3] using h2
  refine ⟨?_, h1, h4⟩
  by_cases h : c.chunkRetained j
  · rw [← P1117.chunk_discrepancy hx, ← P1117.chunk_discrepancy hy, h4 h, sl_get, sl_get]
    simp only [Option.map_some, Option.getD_some, h1]
  · have h2 := congrArg (fun k : RawChartKey c => k.2.1 j) hk
    simpa only [rawChartKey, h, ite_false] using h2

theorem share_sum (hx : c.Realized x P m) (hy : c.Realized y P m) (j : Fin c.key.schema.chunks) :
    (actualChunkRuns x P c.key.requests m j).sum = (actualChunkRuns y P c.key.requests m j).sum := by
  have h1 := P1117.chunk_discrepancy hx j
  have h2 := P1117.chunk_discrepancy hy j
  obtain ⟨h3, h4, -⟩ := share_discrepancy hk hx hy j
  rw [sl_get] at h1 h2
  simp only [Option.map_some, Option.getD_some] at h1 h2
  rw [h3, h4] at h1
  omega

theorem share_bridge {i : ℕ} {a ε} (hi : (rq c)[i]? = some (.bridge a ε)) :
    mosaicFirstValue x P c.key.requests m (.bridge i) = mosaicFirstValue y P c.key.requests m (.bridge i) := by
  have hq : S12.CoordinateKey.bridge i ∈ c.key.schema.first := by
    refine List.mem_append_left _ (List.mem_filter.2 ⟨?_, rfl⟩)
    exact List.mem_flatMap.2 ⟨(.bridge a ε, i), List.mem_zipIdx_iff_getElem?.2 hi, by simp [requestCoordinates]⟩
  have h2 := congrArg (fun k : RawChartKey c => firstValue c k.2.2.1 (.bridge i)) hk
  change firstValue c (chartCoordinates c.key x P m).Y _ = firstValue c (chartCoordinates c.key y P m).Y _ at h2
  rwa [P1117.first_value _ hq (by simp), P1117.first_value _ hq (by simp)] at h2

theorem share_term {i : ℕ} (h : termKept c i) : termDisk c x P m i = termDisk c y P m i := by
  obtain ⟨b, hb⟩ := h
  obtain ⟨n, hn, hin⟩ := List.getElem_of_mem hb
  have h2 := congrArg (fun k : RawChartKey c => (k.1 b).2 ⟨n,hn⟩) hk
  have h3 : ∀ w : PalmSample, ((rawChartKey c w P m).1 b).2 ⟨n,hn⟩ = termDisk c w P m i := by
    intro w; rw [← hin]; rfl
  simpa only [h3] using h2

theorem share_mark {b : BirthMark} (h : b ∈ c.key.marks) : birthMarkValue x b = birthMarkValue y b := by
  have hq : S12.CoordinateKey.freshMark (Encodable.encode b.1) b.2 ∈ c.key.schema.first :=
    List.mem_append_right _ (List.mem_map.2 ⟨b, h, rfl⟩)
  obtain ⟨n, hn, hin⟩ := List.getElem_of_mem hq
  have h2 := congrArg (fun k : RawChartKey c => k.2.2.1 ⟨n,hn⟩) hk
  have h3 : ∀ w : PalmSample, (rawChartKey c w P m).2.2.1 ⟨n,hn⟩ = birthMarkValue w b := by
    intro w
    simp only [rawChartKey, chartCoordinates, Fin.getElem_fin, hin, Encodable.encodek, Option.getD_some]
  simpa only [h3] using h2
end

/-- Length of the ring of a slice. -/
def ringSize (p : MosaicPiece x) : ℕ := (ringRuns p).length

theorem share_ring (hk : rawChartKey c x P m = rawChartKey c y P m) (hs : places c x P m = places c y P m)
    (hx : c.Realized x P m) (hy : c.Realized y P m) (j : Fin c.key.schema.chunks) :
    (sl c x P m j).outerStart = (sl c y P m j).outerStart ∧ (sl c x P m j).outerStop = (sl c y P m j).outerStop ∧
      (ringRuns (sl c x P m j)).length = (ringRuns (sl c y P m j)).length := by
  have hc := (share_discrepancy hk hx hy j).2.1
  have hx1 := (slice_runs hx.1 j).2.1
  have hy1 := (slice_runs hy.1 j).2.1
  have hp : place (sl c x P m j) = place (sl c y P m j) := by
    have h1 := congrArg (fun l : List (ℕ × ℕ) => l[cI c j]?) hs
    simp only [places, List.getElem?_map, pc_get (c_spec j).1, Option.map_some, Option.some.injEq] at h1
    exact h1
  unfold MosaicPiece.outerCount at hc
  rcases chunk_cases (c_spec j).2.1 with ⟨t, u, hr⟩ | hj
  · have h1 : ∀ w : PalmSample, (sl c w P m j).request = .central t u := fun w => by rw [sl_request, hr]
    simp only [place, h1, Prod.mk.injEq] at hp
    rw [ring_central ⟨t, u, h1 x⟩, ring_central ⟨t, u, h1 y⟩, central_length, central_length]
    exact ⟨by omega, hp.1, hp.2⟩
  · obtain ⟨e, s, runs, h1, h2, -, h4, h5⟩ := chunk_face hx.1 (c_spec j).1 (c_spec j).2.1 hj
    obtain ⟨e', s', runs', h1', h2', -, h4', h5'⟩ := chunk_face hy.1 (c_spec j).1 (c_spec j).2.1 hj
    change (sl c x P m j).events = [e] at h1
    change (sl c y P m j).events = [e'] at h1'
    change ringRuns (sl c x P m j) = runs at h4
    change ringRuns (sl c y P m j) = runs' at h4'
    change _ → (sl c x P m j).outerStart = 0 ∧ (sl c x P m j).outerStop = runs.length at h5
    change _ → (sl c y P m j).outerStart = 0 ∧ (sl c y P m j).outerStop = runs'.length at h5'
    rw [h4, h4']
    cases hr : cR c j with
    | fresh | sweep | central | terminal | bridge =>
      have := (c_spec j).2.1
      rw [hr] at hj this; simp [MosaicRequest.isJump, MosaicRequest.isChunk] at hj this
    | face a ε =>
      have h6 := h5 ⟨a, ε, hr⟩
      have h7 := h5' ⟨a, ε, hr⟩
      omega
    | chunk a ε t u =>
      have h6 : ∀ w : PalmSample, (sl c w P m j).request = .chunk a ε t u := fun w => by rw [sl_request, hr]
      simp only [place, h6, h1, h1', Prod.mk.injEq, List.head?_cons, Option.map_some, h2, h2'] at hp
      exact ⟨by omega, hp.1, hp.2⟩

end CriticalFK.P1598
