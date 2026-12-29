import CriticalFK.P2243Law
import CriticalFK.P2243Scene
import CriticalFK.P266Sphere

/-! P2243, Way B: `OneBlock`. One slice begins at the marked link, and it belongs to one block (`P1117.chunk_owner`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2243
open I01 P1856 P2051

/-- The request behind the slot. -/
theorem slot_request {c : FiniteChartCode} {b : Fin c.blocks} {n : ℕ} (h : headSlot c b = some n) : ∃ (j : Fin c.key.schema.chunks) (i : ℕ) (u : MosaicTime),
    j ∈ (compiledLayout c b).chunks ∧ (mosaicRequests c.key.requests)[i]? = some (.central .start u) ∧ chunkRank (mosaicRequests c.key.requests) i = j.val := by
  unfold headSlot at h
  rw [find_val] at h
  have h' := List.find?_some h
  rw [decide_eq_true_eq] at h'
  obtain ⟨hn, h1⟩ := h'
  simp only [Fin.getElem_fin, decide_eq_true_eq] at h1
  obtain ⟨i, u, hi, hr⟩ := of_decide_eq_true (List.mem_filter.1 h1).2
  exact ⟨_, i, u, List.getElem_mem hn, hi, hr⟩

theorem oneBlock_of : OneBlock := by
  intro c hc x P m hb hR b n h
  obtain ⟨φ⟩ := P266.flagSphere_sphere (ST1.representative x.2.1.1.1).1
  have hF : Scene.Fit ⟨c,b,⟨x,P,m,φ⟩⟩ := ⟨⟨hc, hb⟩, hR⟩
  obtain ⟨k, p, hp, ⟨t, u, ht⟩, h0, h1, h2, h3⟩ := slot_some hF h
  have hk : 0 < palmBlue x := by have : p.outerStop ≤ palmBlue x := h2; omega
  refine ⟨fun b' n' h' => ?_, ?_, hk⟩
  · obtain ⟨j, i, u, g1, g2, g3⟩ := slot_request h
    obtain ⟨j', i', u', g1', g2', g3'⟩ := slot_request h'
    have hi : i = i' := by
      by_contra hne
      have hval : ∀ {i u}, (mosaicRequests c.key.requests)[i]? = some (.central .start u) →
          (readMosaicPiece x P (mosaicRequests c.key.requests) m i (.central .start u)).outerStart <
            (readMosaicPiece x P (mosaicRequests c.key.requests) m i (.central .start u)).outerStop := by
        intro i u h
        have hv := (hR.1.2.1 _ (List.mem_of_getElem? (P1159.piece_at h))).2.2.2
        rw [P562.readMosaicPiece_request] at hv
        exact hv.2.2.2.2.2.2.1
      have h5 := hval g2
      have h6 := hval g2'
      have hs := hR.1.2.2.1
      rw [List.pairwise_iff_getElem] at hs
      have key : ∀ {a a' v v'}, (mosaicRequests c.key.requests)[a]? = some (.central .start v) → (mosaicRequests c.key.requests)[a']? = some (.central .start v') → a < a' →
          MosaicPiece.Separate (readMosaicPiece x P (mosaicRequests c.key.requests) m a (.central .start v)) (readMosaicPiece x P (mosaicRequests c.key.requests) m a' (.central .start v')) := by
        intro a a' v v' e e' hlt
        obtain ⟨l1, l2⟩ := List.getElem?_eq_some_iff.1 (P1159.piece_at (x := x) (P := P) (m := m) e)
        obtain ⟨l3, l4⟩ := List.getElem?_eq_some_iff.1 (P1159.piece_at (x := x) (P := P) (m := m) e')
        have := hs a a' l1 l3 hlt
        rwa [l2, l4] at this
      have z : ∀ a v, (readMosaicPiece x P (mosaicRequests c.key.requests) m a (.central .start v)).outerStart = 0 := fun a v => by simp [readMosaicPiece, mosaicTime]
      have z1 := z i u; have z2 := z i' u'
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have := key g2 g2' hlt
        simp only [MosaicPiece.Separate, P562.readMosaicPiece_request] at this
        omega
      · have := key g2' g2 hlt
        simp only [MosaicPiece.Separate, P562.readMosaicPiece_request] at this
        omega
    subst hi
    obtain rfl : j = j' := Fin.ext (g3.symm.trans g3')
    exact P1117.chunk_owner hc ((P1117.mem_chunks b' j).1 g1') ((P1117.mem_chunks b j).1 g1)
  · have e4 := run_eq (actualBlockAtom c b x P m) (P1856.localNumber ⟨c,b⟩) n
    have hpan : p.panel = centralPanel x := by unfold MosaicPiece.panel; rw [ht]
    obtain ⟨q, hq⟩ : ∃ q, p.outerCount = q + 1 := ⟨p.outerStop - p.outerStart - 1, by unfold MosaicPiece.outerCount; omega⟩
    have h3 : ((P1856.localNumber ⟨c,b⟩, flat (actualBlockAtom c b x P m)) : Data).2.2.1[n]? = some (p.outerCount,P2128.runsOf p) := h3
    rw [e4]
    unfold runOf ringRun
    rw [h3, ← (P1596.central_runs P505.ring_law x hb).1]
    simp only [Option.map_some, Option.getD_some, P2128.runsOf]
    obtain ⟨n', hn'⟩ : ∃ n', palmBlue x = n' + 1 := ⟨palmBlue x - 1, by omega⟩
    unfold P1302.centralRuns
    rw [hq, hn', List.range_succ_eq_map, List.range_succ_eq_map, h0, hpan]
    rfl

end CriticalFK.P2243
