import CriticalFK.P1684Port
import CriticalFK.P1684Wide
import CriticalFK.P1338Inner
import CriticalFK.P1338Outer

/-! P1684: every working piece sees the labels of every creating port as long runs or not at all; the final theorem `Gap3_of`.
`sweep_early` and the list of the creating ports follow `P1345Sees`. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1684
open P1338
open I01 S08 P799 P965 P1645 P1647 P1514
open P873 (IsCentral)
open P865 (isRing firstAt_eq adm_of request_eq pieceAt pieces_get)
open P1648 (Eater jump_vl outer_mem inner_mem blue_rim red_rim)

section seen
variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n : S12.Address} {h : ℕ} {i' : ℕ} {r' : MosaicRequest} {t' : MosaicTime}

/-- A piece which works at the caller of a sweep and begins before its end, begins before the sweep. -/
theorem sweep_early (E : Env p ω h m) {i0 : ℕ} {t u : MosaicTime} (hi : (mosaicRequests h)[i0]? = some (.sweep n t u))
    (W : Eater p ω h m i' r' t') (e1 : r'.address = n)
    (k : ∀ᶠ j in atTop, vl p ω h m n (.first i') j < vl p ω h m n (.last i0) j) :
    ∀ᶠ j in atTop, stp p ω h m n t' j ≤ stp p ω h m n t j := by
  have T := typ_of E.set
  filter_upwards [k, W.first, sit_ev T, E.adm] with j h6 h7 S hA
  rw [e1] at h7
  have lab : vl p ω h m n (.last i0) j = stp p ω h m n u j := by rw [vl, P1514.val, lastAt_eq hi]; rfl
  rw [h7]
  rw [lab, vl, P1514.val, firstAt_eq W.get] at h6
  by_cases hii : i' = i0
  · subst hii
    obtain rfl := Option.some.inj (hi.symm.trans W.get)
    exact le_rfl
  · have hs := (adm_of hA).separate i0 _ i' r' hi W.get (Ne.symm hii)
    have hle : (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i' r').first ≤
        (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i' r').last := by
      have hv := S.valid i' r' W.get
      rcases W.work.2.2 with k | k | ⟨t1, k⟩
      · cases r' <;> simp [MosaicRequest.isSweep] at k
        exact hv.2.2.2.2.2.1.le
      · rw [(jump_first k W.get hv).2]; omega
      · cases r' <;> first | exact le_rfl | cases k
    have h8 : (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i0 (.sweep n t u)).first = stp p ω h m n t j := rfl
    have h9 : (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i0 (.sweep n t u)).last = stp p ω h m n u j := rfl
    unfold MosaicPiece.Separate at hs
    rw [request_eq, request_eq] at hs
    cases r' with
    | central a b => exact (W.cen ⟨a, b, rfl⟩).elim
    | fresh a => exact (W.fre a rfl).elim
    | terminal a b => have := hs e1.symm; omega
    | sweep a b d => rcases hs e1.symm with k | k | ⟨k, -⟩ <;> first | omega | cases k
    | bridge a b => rcases hs e1.symm with k | k | ⟨k, -⟩ <;> first | omega | cases k
    | face a b => rcases hs e1.symm with k | k | ⟨k, -⟩ <;> first | omega | cases k
    | chunk a b d e => rcases hs e1.symm with k | k | ⟨k, -⟩ <;> first | omega | cases k

/-- The labels of a sweep. -/
theorem sweep_seenT (G : P1338.Good p ω h m) {i0 : ℕ} {t u : MosaicTime} (hi : (mosaicRequests h)[i0]? = some (.sweep n t u)) (s0 : F14.Side)
    (W : Eater p ω h m i' r' t') : SeenT p ω h m (fun j => newLabels (p.finite j ω) (p.scale j) h m n t u s0) r'.address t' := by
  have E := G.env
  have hn : Named (mosaicRequests h) n := named_of_occurs (occurs_of hi (by rintro ⟨_, _, h⟩; cases h))
  refine own_seenT G W hn (u := .last i0) (l := fun j => stp p ω h m n t j) ⟨_, hi, rfl, .inl rfl⟩ (sweep_fat G hi s0)
    (.of_forall fun j => by rw [vl, P1514.val, lastAt_eq hi]; rfl) ?_ fun e1 k => sweep_early E hi W e1 k
  filter_upwards [sweep_states E hi] with j ⟨d, x, w, h1, h2, h3, h4, h5⟩
  refine ⟨d, x, w, h1, h3, h4, h5, fun v hv => ?_⟩
  rw [newLabels_eq h3 h4] at hv
  obtain ⟨⟨v, d⟩, h6, rfl⟩ := List.mem_map.1 hv
  obtain ⟨h7, h8⟩ := List.mem_filter.1 h6
  refine ⟨(mem_boundary (valid_state h1 h2 h4)).2 ?_, by simpa using h8⟩
  rcases mem_sideLabels.1 h7 with ⟨-, h9⟩ | ⟨k, -, h9⟩
  · exact .inl h9
  · exact .inr (.inr ⟨s0, k, h9⟩)

/-- The outer labels of a slice of a designated ring. -/
theorem outer_seenT (G : P1338.Good p ω h m) {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests h)[i]? = some r) (hr : isRing r = true)
    (W : Eater p ω h m i' r' t') : SeenT p ω h m (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, true, 0)) r'.address t' := by
  have E := G.env
  have hj := (P865.ring_jump hr).1
  have V := jump_vl E hi hj
  refine own_seenT G W (P1648.jump_named E hi hj) (u := .last i) (l := fun j => stp p ω h m r.address (.beforeJump i) j)
    ⟨r, hi, rfl, .inr (.inl hj)⟩ (outer_fat G hi hr) (V.mono fun j hj => by omega) ?_ fun e1 k => ?_
  · filter_upwards [outer_mem E hi hr] with j ⟨d, x, w, h1, h2, h3, h4, h5⟩
    exact ⟨d, x, w, h1, h2, h3, by omega, h5⟩
  · filter_upwards [k, W.first, V] with j h1 h2 h3
    rw [e1] at h2
    rw [vl, P1514.val, firstAt_eq W.get, ← h2] at h1
    omega

/-- **All creating ports.** -/
theorem source_seenT (G : P1338.Good p ω h m) {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests h)[i]? = some r) (k : ℕ)
    (W : Eater p ω h m i' r' t') : SeenT p ω h m (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, true, k)) r'.address t' := by
  have E := G.env
  have hv := E.set.legal.at hi
  have none : (∀ᶠ j in atTop, chartInterface (p.finite j ω) (p.scale j) h m (i, true, k) = []) →
      SeenT p ω h m (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, true, k)) r'.address t' := fun h =>
    .inl (h.mono fun j hj x _ v hv => by dsimp only at hv; rw [hj] at hv; exact (List.not_mem_nil hv).elim)
  have ring : isRing r = true → SeenT p ω h m (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, true, k)) r'.address t' := by
    intro hr
    rcases k with - | - | k
    · exact outer_seenT G hi hr W
    · exact inner_seenT G hi (P865.ring_jump hr).1 W (fun n' hn' hb => .fresh (inner_fat G hi hr hn' hb)) (inner_mem E hi hr)
    · refine none ?_
      filter_upwards [hv] with j hv
      obtain ⟨_, _, _, _, -, -, -, -, -, -, -, h1⟩ := P1648.face_read hi hr hv
      exact h1 k
  cases r with
  | face a ε => exact ring rfl
  | chunk a ε t u => exact ring rfl
  | sweep a t u =>
    rcases source_eq hi k with ⟨s0, h0⟩ | h
    · have e : (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, true, k)) = fun j => newLabels (p.finite j ω) (p.scale j) h m a t u s0 :=
        funext fun j => h0 _ _
      rw [e]
      exact sweep_seenT G hi s0 W
    · exact none (.of_forall fun j => h _ _)
  | central a b =>
    rcases k with - | - | k
    · exact root_seenT G W (.inl rfl) (.fresh (central_fat G hi).1) (blue_rim E hi).2
    · exact root_seenT G W (.inr rfl) (.fresh (central_fat G hi).2) (red_rim E hi).2
    · refine none ?_
      filter_upwards [P1648.central_ev E hi, hv] with j ⟨pair, _, _, hp, _⟩ hv
      exact (P1648.central_read hi hv hp).2.2.2.2 k
  | bridge a ε =>
    refine none (.of_forall fun j => ?_)
    rw [P1648.port_read hi]; simp only [ite_true, MosaicPiece.outputs, request_eq]; rfl
  | fresh a =>
    refine none (.of_forall fun j => ?_)
    rw [P1648.port_read hi]; rfl
  | terminal a t =>
    refine none (.of_forall fun j => ?_)
    rw [P1648.port_read hi]; rfl

/-- **The common slots of any two interfaces** are many, or all at the consumer position 0. -/
theorem spread_of (G : P1338.Good p ω h m) : Spread p ω h m := by
  intro K i k i' k'
  cases hi : (mosaicRequests h)[i]? with
  | none =>
    refine .of_forall fun j => .inr fun b hb => ?_
    obtain ⟨v, a, h1, -⟩ := mem_common.1 hb
    simp only [chartInterface, pieces_get, pieceAt, hi, Option.map_none] at h1
    exact (List.not_mem_nil h1).elim
  | some r => exact consumers_broad G (fun _ _ _ W => source_seenT G hi k W) i' k' K
end seen

/-- **`P1630.Gap3`**: transport and threshold rows are given by finitely many formulas. -/
theorem Gap3_of (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) : CriticalFK.P1630.Gap3 :=
  Gap3_from hT hF fun _ _ _ hp h => (good_ae hT hF (extraction_of hp) hp.limits h).mono fun _ h1 h2 => spread_of (h1 h2)

end CriticalFK.P1684
