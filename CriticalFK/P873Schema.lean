import CriticalFK.P873Rename

/-! P873: without fresh requests every schedule has pairwise different first coordinates. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P873
open I01

theorem rank_lt {A : Type*} (f : A → Bool) (q : List A) {i j : ℕ} (hij : i < j) {a : A}
    (hi : q[i]? = some a) (ha : f a = true) :
    ((q.take i).filter f).length < ((q.take j).filter f).length := by
  have h1 : ((q.take (i + 1)).filter f).length = ((q.take i).filter f).length + 1 := by
    rw [List.take_add_one, hi]
    simp [List.filter_append, ha]
  have h2 : ((q.take (i + 1)).filter f).length ≤ ((q.take j).filter f).length := by
    refine List.Sublist.length_le (List.Sublist.filter f ?_)
    have : q.take (i + 1) = (q.take j).take (i + 1) := by
      rw [List.take_take, min_eq_left (Nat.succ_le_of_lt hij)]
    rw [this]
    exact List.take_sublist _ _
  omega

theorem coordinates_nodup (q : MosaicRequests) (i : ℕ) (a : MosaicRequest) :
    (requestCoordinates q i a).Nodup := by
  cases a <;> simp [requestCoordinates]

theorem schema_nodup (q : MosaicRequests) (hq : ∀ r ∈ q, ∀ a, r ≠ .fresh a) :
    (mosaicSchema q).first.Nodup := by
  change (q.zipIdx.flatMap fun (a, i) => requestCoordinates q i a).Nodup
  refine List.nodup_flatMap.mpr ⟨fun e _ => coordinates_nodup q e.2 e.1, ?_⟩
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  have hi' : i < q.length := by simpa using hi
  have hj' : j < q.length := by simpa using hj
  simp only [Function.onFun, List.getElem_zipIdx, zero_add]
  have hqi : q[i]? = some q[i] := List.getElem?_eq_getElem hi'
  have hfi := hq _ (List.getElem_mem hi')
  have hfj := hq _ (List.getElem_mem hj')
  have hc := rank_lt MosaicRequest.isChunk q hij hqi
  have hs := rank_lt MosaicRequest.isSweep q hij hqi
  rw [List.disjoint_left]
  intro k hk hk'
  revert hk hk' hc hs hfi hfj
  rcases q[i] <;> rcases q[j] <;>
    simp only [requestCoordinates, List.mem_cons, List.not_mem_nil, or_false, chunkRank, sweepRank,
      MosaicRequest.isChunk, MosaicRequest.isSweep] <;>
    intro hfi hfj hc hs hk hk' <;>
    first
      | exact hfi _ rfl
      | exact hfj _ rfl
      | exact hk
      | exact hk'
      | (subst hk; simp_all)
      | (rcases hk with rfl | rfl <;> rcases hk' with hk' | hk' <;>
          simp only [S12.CoordinateKey.sweepLeft.injEq, S12.CoordinateKey.sweepRight.injEq,
            reduceCtorEq] at hk' <;> omega)
      | (rcases hk with rfl | rfl <;> simp_all)

end CriticalFK.P873
