import CriticalFK.P2112Adm
import CriticalFK.P1548Plan

/-! P2151, part (a): **admissible from the layout.** If the pieces of one map lie without gaps and overlaps (`P1983.Lay`) and the list has the clauses `free` and `late`, then the map is cut by the list: `finiteMosaicAdmissible`. So the clauses of `P1548.Tiles` about the list alone are complete. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal NNReal BigOperators
namespace CriticalFK.P2151
open I01 S03 P873 P865 P1995
open P1302 (callers)
open P1548 (Late)
open P1598 (rq pc pc_mem mem_pc)

variable {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {y : PalmSample}

/-- Two terminals have different callers. -/
theorem terminals_apart (hs : ∀ i r j s, (rq c)[i]? = some r → (rq c)[j]? = some s → i ≠ j → (pc c y P m i r).Separate (pc c y P m j s)) {i j : ℕ} {a b : S12.Address} {t u : MosaicTime}
    (hi : (rq c)[i]? = some (.terminal a t)) (hj : (rq c)[j]? = some (.terminal b u)) (hij : i ≠ j) : a ≠ b := by
  have := hs i _ j _ hi hj hij
  unfold MosaicPiece.Separate at this
  rwa [P1598.pc_request, P1598.pc_request] at this

theorem reuse_of (hs : ∀ i r j s, (rq c)[i]? = some r → (rq c)[j]? = some s → i ≠ j → (pc c y P m i r).Separate (pc c y P m j s)) (hf : ∀ r ∈ rq c, ∀ a, r ≠ .fresh a ∧ ∀ κ, r ≠ .face a κ) (hF : P2112.Free (rq c)) (hL : Late (rq c)) :
    (finiteMosaic y P c.key.requests m).NoTerminalReuse := by
  refine P2112.reuse_tag.2 fun i j r s hi hj hij ht => ?_
  have hi : (rq c)[i]? = some r := hi
  have hj : (rq c)[j]? = some s := hj
  cases r with
  | terminal a t =>
    have key : s.address = a → s.isChunk = false → False := fun h h' => absurd (hL i j a t s hi hj h h') (not_le.2 hij)
    cases s with
    | terminal b u => exact fun h => terminals_apart hs hi hj hij.ne (Encodable.encode_injective h)
    | chunk b κ t u => exact hF i j a _ _ hi hj rfl hij
    | central t u => exact hF i j a _ _ hi hj rfl hij
    | face b κ => exact absurd rfl ((hf _ (List.mem_of_getElem? hj) b).2 κ)
    | _ => exact fun h => key (Encodable.encode_injective h).symm rfl
  | _ => cases ht

/-- Without requests of fresh sources all coordinates are different. -/
theorem coordinates_of {q : MosaicRequests} (hf : ∀ r ∈ q, ∀ a, r ≠ .fresh a) : (mosaicSchema q).first.Nodup := by
  change (q.zipIdx.flatMap fun e => requestCoordinates q e.2 e.1).Nodup
  refine List.nodup_flatMap.2 ⟨fun e _ => P873.coordinates_nodup q e.2 e.1, ?_⟩
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  have hi1 : i < q.length := by simpa using hi
  have hj1 : j < q.length := by simpa using hj
  simp only [Function.onFun, List.getElem_zipIdx, zero_add]
  have gi := List.getElem?_eq_getElem hi1
  have hc := P873.rank_lt MosaicRequest.isChunk q hij gi
  have hs := P873.rank_lt MosaicRequest.isSweep q hij gi
  have f1 := hf _ (List.getElem_mem hi1)
  generalize q[i] = r' at *
  generalize q[j] = s' at *
  rw [List.disjoint_left]
  intro k hk hk'
  cases r' <;> cases s' <;> simp only [requestCoordinates, List.mem_cons, List.not_mem_nil, or_false] at hk hk' <;> first
    | exact hk
    | exact hk'
    | (subst hk; cases hk'; done)
    | (rcases hk with rfl | rfl <;> cases hk'; done)
    | (rcases hk with rfl | rfl <;> rcases hk' with h | h <;> cases h)
    | (rcases hk' with rfl | rfl <;> cases hk; done)
    | (subst hk; simp only [S12.CoordinateKey.outer.injEq, chunkRank] at hk'; exact absurd hk' (hc rfl).ne)
    | (subst hk; simp only [S12.CoordinateKey.bridge.injEq] at hk'; omega)
    | (rcases hk with rfl | rfl <;> rcases hk' with h | h <;> simp only [S12.CoordinateKey.sweepLeft.injEq, S12.CoordinateKey.sweepRight.injEq, reduceCtorEq, sweepRank] at h <;> exact absurd h (hs rfl).ne)
    | exact absurd rfl (f1 _)

/-- **Admissible from the layout.** -/
theorem admissible_of (L : P1983.Lay c P m y) (hP : 1 < P) (hs : marksHaveShape (rq c) m) (hf : ∀ r ∈ rq c, ∀ a, r ≠ .fresh a ∧ ∀ κ, r ≠ .face a κ) (hF : P2112.Free (rq c)) (hL : Late (rq c)) :
    finiteMosaicAdmissible y P c.key.requests m := by
  refine ⟨hs, fun p hp => ?_, P1983.pairwise_pc L.sep, ?_, P1983.interior_y hP L.valid, mosaic_ordered _ _ _ _, reuse_of L.sep hf hF hL, coordinates_of fun r hr a => (hf r hr a).1, ⟨?_, ?_, ?_⟩, ?_⟩
  · obtain ⟨i, r, hi, rfl, -⟩ := mem_pc hp
    exact L.valid i r hi
  · refine eq_univ_of_forall fun q => ?_
    have hq : q ∈ P1983.Region c P m y := L.cover ▸ mem_univ q
    obtain ⟨i, r, hi, hq⟩ := hq
    exact mem_iUnion₂.2 ⟨_, pc_mem hi, hq⟩
  · exact P1983.pairwise_pc fun i r j s hi hj hij => (apart_of_stuff (L.apart hi hj hij)).1
  · intro p hp a t hr
    obtain ⟨i, r, hi, rfl, h⟩ := mem_pc hp
    obtain rfl := h.symm.trans hr
    exact L.alive hi
  · exact P1983.pairwise_pc fun i r j s hi hj hij => (apart_of_stuff (L.apart hi hj hij)).2
  · intro r hr s hs i _ j _ d e hd he hk
    by_contra hne
    exact L.keys (P1983.prefix_mem L.nil hr i) (P1983.prefix_mem L.nil hs j) hne d e hd he hk

end CriticalFK.P2151
#print axioms CriticalFK.P2151.admissible_of
