import CriticalFK.P2228Make

/-! P2228: **every working piece sees the labels of every creating port through one family of constants, or not at all.** The list of the ports follows `P1684Final`. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2228
open P1338
open I01 S08 P799 P965 P1645 P1647 P1514
open P873 (IsCentral)
open P865 (isRing firstAt_eq adm_of request_eq pieceAt pieces_get)
open P1648 (Eater jump_vl outer_mem inner_mem blue_rim red_rim)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n : S12.Address} {h : ℕ} {i' : ℕ} {r' : MosaicRequest} {t' : MosaicTime}

/-- The labels of a sweep. -/
theorem sweep_seenD (G : P1338.Good p ω h m) {i0 : ℕ} {t u : MosaicTime} (hi : (mosaicRequests h)[i0]? = some (.sweep n t u)) (s0 : F14.Side)
    (W : Eater p ω h m i' r' t') : SeenD p ω h m (fun j => newLabels (p.finite j ω) (p.scale j) h m n t u s0) r'.address t' := by
  have E := G.env
  have hn : Named (mosaicRequests h) n := named_of_occurs (occurs_of hi (by rintro ⟨_, _, h⟩; cases h))
  refine own_seenD G W hn (u := .last i0) (l := fun j => stp p ω h m n t j) ⟨_, hi, rfl, .inl rfl⟩ (sweep_sideD G hi s0)
    (.of_forall fun j => by rw [vl, P1514.val, lastAt_eq hi]; rfl) ?_ fun e1 k => P1684.sweep_early E hi W e1 k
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
theorem outer_seenD (G : P1338.Good p ω h m) {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests h)[i]? = some r) (hr : isRing r = true)
    (W : Eater p ω h m i' r' t') : SeenD p ω h m (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, true, 0)) r'.address t' := by
  have E := G.env
  have hj := (P865.ring_jump hr).1
  have V := jump_vl E hi hj
  refine own_seenD G W (P1648.jump_named E hi hj) (u := .last i) (l := fun j => stp p ω h m r.address (.beforeJump i) j)
    ⟨r, hi, rfl, .inr (.inl hj)⟩ (outer_sideD G hi hr) (V.mono fun j hj => by omega) ?_ fun e1 k => ?_
  · filter_upwards [outer_mem E hi hr] with j ⟨d, x, w, h1, h2, h3, h4, h5⟩
    exact ⟨d, x, w, h1, h2, h3, by omega, h5⟩
  · filter_upwards [k, W.first, V] with j h1 h2 h3
    rw [e1] at h2
    rw [vl, P1514.val, firstAt_eq W.get, ← h2] at h1
    omega

/-- **All creating ports.** -/
theorem source_seenD (G : P1338.Good p ω h m) {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests h)[i]? = some r) (k : ℕ)
    (W : Eater p ω h m i' r' t') : SeenD p ω h m (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, true, k)) r'.address t' := by
  have E := G.env
  have hv := E.set.legal.at hi
  have none : (∀ᶠ j in atTop, chartInterface (p.finite j ω) (p.scale j) h m (i, true, k) = []) →
      SeenD p ω h m (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, true, k)) r'.address t' := fun h =>
    .inl (h.mono fun j hj x _ v hv => by dsimp only at hv; rw [hj] at hv; exact (List.not_mem_nil hv).elim)
  have ring : isRing r = true → SeenD p ω h m (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, true, k)) r'.address t' := by
    intro hr
    rcases k with - | - | k
    · exact outer_seenD G hi hr W
    · exact inner_seenD G hi (P865.ring_jump hr).1 W (fun n' hn' hb => inner_rimD G hi hr hn' hb) (inner_mem E hi hr)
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
      exact sweep_seenD G hi s0 W
    · exact none (.of_forall fun j => h _ _)
  | central a b =>
    rcases k with - | - | k
    · exact root_seenD G W (.inl rfl) (blue_rimD G hi) (blue_rim E hi).2
    · exact root_seenD G W (.inr rfl) (red_rimD G hi) (red_rim E hi).2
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

end CriticalFK.P2228
