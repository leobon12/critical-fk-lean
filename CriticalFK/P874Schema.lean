import CriticalFK.I01DefsMosaics

/-! P874: the purely syntactic clauses of admissibility hold for every schedule
without `fresh` requests: distinct coordinate keys, and earlier predecessors. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P874
open I01

theorem finiteMosaic_ordered (x : PalmSample) (P : ℝ) (h : ℕ) (m : MosaicMarks) :
    (finiteMosaic x P h m).Ordered := by
  intro i j hij
  have hm := List.mem_of_getLast? (show _ = some j from hij)
  obtain ⟨h1, h2⟩ := List.mem_filter.mp hm
  refine ⟨List.mem_range.mp h1, ?_⟩
  by_contra hi
  have hn : (finiteMosaicPieces x P h m)[i]? = none := by
    refine List.getElem?_eq_none ?_
    simpa [finiteMosaic] using hi
  rw [hn] at h2
  cases h3 : (finiteMosaicPieces x P h m)[j]? <;> simp [h3] at h2

theorem rank_lt (f : MosaicRequest → Bool) (q : MosaicRequests) {i j : ℕ} (hij : i < j)
    {a : MosaicRequest} (ha : q[i]? = some a) (hf : f a = true) :
    ((q.take i).filter f).length < ((q.take j).filter f).length := by
  have h1 : (q.take (i + 1)) = q.take i ++ [a] := by
    rw [List.take_add_one, ha]; rfl
  have h2 : ((q.take (i + 1)).filter f).length = ((q.take i).filter f).length + 1 := by
    rw [h1, List.filter_append]; simp [hf]
  have h3 : ((q.take (i + 1)).filter f).Sublist ((q.take j).filter f) :=
    (List.take_sublist_take_left (by omega)).filter f
  have := h3.length_le
  omega

theorem schema_nodup (q : MosaicRequests) (hq : ∀ a ∈ q, ∀ b, a ≠ .fresh b) :
    (mosaicSchema q).first.Nodup := by
  have key : ∀ i j a b, i < j → q[i]? = some a → q[j]? = some b →
      ∀ k ∈ requestCoordinates q i a, k ∉ requestCoordinates q j b := by
    intro i j a b hij ha hb k hk hk'
    cases a <;> cases b <;> simp [requestCoordinates] at hk hk' <;>
      first
      | (exact hq _ (List.mem_of_getElem? ha) _ rfl)
      | (exact hq _ (List.mem_of_getElem? hb) _ rfl)
      | (subst hk
         have h1 := rank_lt MosaicRequest.isChunk q hij ha rfl
         simp only [chunkRank, S12.CoordinateKey.outer.injEq] at hk'
         omega)
      | (have h1 := rank_lt MosaicRequest.isSweep q hij ha rfl
         rcases hk with rfl | rfl <;> simp [sweepRank] at hk' <;> omega)
      | (subst hk; simp at hk'; omega)
      | (rcases hk with rfl | rfl <;> simp at hk')
      | (subst hk; simp at hk')
  change (q.zipIdx.flatMap fun (a, i) => requestCoordinates q i a).Nodup
  rw [List.nodup_flatMap]
  constructor
  · rintro ⟨a, i⟩ hm
    have := hq a (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hm))
    cases a <;> simp [requestCoordinates]
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij k hk hk'
    simp only [List.length_zipIdx] at hi hj
    simp only [List.getElem_zipIdx, Nat.zero_add] at hk hk'
    exact key i j _ _ hij (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hj) k hk hk'

end CriticalFK.P874
