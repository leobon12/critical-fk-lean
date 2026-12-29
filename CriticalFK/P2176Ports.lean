import CriticalFK.P1649Sweep
import CriticalFK.P1649Jump
import CriticalFK.P1312Pieces
import CriticalFK.P1686Few
import CriticalFK.P1648Outer
import CriticalFK.P2019Shape

/-! P2176, part 6 (one finite map): interfaces which a piece consumes. Those of passages and terminals are numbered from 0 on without gaps, and every label is the number of an edge (`sweep_full`, `stop_full`). Those of jumps have at most three slots (`jump_few`), and a slice of the central ring consumes nothing. -/
set_option autoImplicit false
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2176
open I01 S08 S03 P1649 P872

variable {x : PalmSample} {P : ℝ} {h i : ℕ} {m : MosaicMarks} {n : S12.Address}

/-- Numbered from 0 on without gaps, by numbers of edges. -/
def Gapless (x : PalmSample) (L : List (ℕ × ℕ)) : Prop := ∀ k < L.length, ∃ v, (v, k) ∈ L ∧ ∃ s : TutteSide (ST1.representative x.2.1.1.1), sideNumber s = v

theorem boundary_side {N : ℕ+} {M : ST1.Decorated N} {D : EmbeddedDisk M} {v : ℕ} (hv : v ∈ D.boundary) : ∃ s : TutteSide M, sideNumber s = v := by
  unfold EmbeddedDisk.boundary at hv
  obtain ⟨j, -, hj⟩ := List.mem_filterMap.1 hv
  obtain ⟨a, -, ha⟩ := Option.map_eq_some_iff.1 hj
  exact ⟨_, ha⟩

theorem gapless_zip {L : List ℕ} (hL : ∀ v ∈ L, ∃ s : TutteSide (ST1.representative x.2.1.1.1), sideNumber s = v) : Gapless x L.zipIdx := fun k hk => by
  rw [List.length_zipIdx] at hk
  exact ⟨L[k], List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hk), hL _ (List.getElem_mem hk)⟩

theorem gapless_nil : Gapless x [] := fun k hk => absurd hk (Nat.not_lt_zero k)

theorem gapless_get {ls : List (List (ℕ × ℕ))} (hl : ∀ l ∈ ls, Gapless x l) (k : ℕ) : Gapless x ((ls[k]?).getD []) := by
  cases hk : ls[k]? with
  | none => exact gapless_nil
  | some l => exact hl l (List.mem_of_getElem? hk)

theorem side_edges (hc : ∃ c, mosaicCaller x n = some c) {l : ℕ} {z} (hz : mosaicState x n l = some z) (hp : 0 < z.disk.filling.1) (s : F14.Side) :
    ∀ v ∈ z.frame.active :: (z.frame.sideList s).reverse, ∃ s : TutteSide (ST1.representative x.2.1.1.1), sideNumber s = v := fun v hv => by
  obtain ⟨c, hc⟩ := hc
  refine boundary_side (P1312.frame_boundary hc hz hp ?_)
  rcases List.mem_cons.1 hv with h | h
  · exact .inl h
  · exact .inr (.inr ⟨s, List.mem_reverse.1 h⟩)

/-- **What a passage consumes.** -/
theorem sweep_full {t u : MosaicTime} (hi : (mosaicRequests h)[i]? = some (.sweep n t u)) (hv : (readMosaicPiece x P (mosaicRequests h) m i (.sweep n t u)).Valid P (mosaicRequests h) m) (k : ℕ) :
    Gapless x (chartInterface x P h m (i, false, k)) := by
  obtain ⟨-, h1, h2, -, -, h3, h4⟩ := hv
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 h1
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 h2
  change mosaicState x n (requestStep x P (mosaicRequests h) m n t) = some z at hz
  change mosaicState x n (requestStep x P (mosaicRequests h) m n u) = some w at hw
  change requestStep x P (mosaicRequests h) m n t < requestStep x P (mosaicRequests h) m n u at h3
  change (((mosaicTrace x n).drop _).take _).length = requestStep x P (mosaicRequests h) m n u - requestStep x P (mosaicRequests h) m n t at h4
  have hA : Alive x n := by
    refine ⟨P1118.caller_of_state hz, ?_⟩
    rw [List.length_take, List.length_drop] at h4; omega
  rw [sweep_ports hi false k x P hz hw]
  refine gapless_get (fun l hl => ?_) k
  obtain ⟨s, -, rfl⟩ := List.mem_map.1 hl
  have r1 := lost_reads hA h3 s hz hw rfl
  have r2 := side_reads s hz
  set F := z.frame.active :: (z.frame.sideList s).reverse with hF
  have e : ((sideLabels z.frame s).filter fun a => decide (a.1 ∉ w.disk.boundary)).map Prod.fst = F.filter fun a => decide (a ∉ w.disk.boundary) := by
    unfold sideLabels
    rw [← hF]
    conv_rhs => rw [← List.zipIdx_map_fst 0 F, List.filter_map]
    rfl
  intro q hq
  rw [← List.length_map (f := Prod.fst), e] at hq
  have g1 := List.getElem?_eq_getElem hq
  have hle : (F.filter fun a => decide (a ∉ w.disk.boundary)).length ≤ F.length := List.length_filter_le _ _
  have g2 := List.getElem?_eq_getElem (hq.trans_le hle)
  have g3 : F[q]'(hq.trans_le hle) = (F.filter fun a => decide (a ∉ w.disk.boundary))[q] := by
    refine (r2.2 q _ g2 _).1 ?_
    have := (r1.2 q _ g1 _).2 rfl
    simpa using this
  have g4 : F[q]'(hq.trans_le hle) ∉ w.disk.boundary := by
    have := (List.mem_filter.1 (List.getElem_mem hq)).2
    rw [g3]; simpa using this
  refine ⟨F[q]'(hq.trans_le hle), List.mem_filter.2 ⟨List.mem_zipIdx_iff_getElem?.2 g2, by simpa using g4⟩, ?_⟩
  exact side_edges hA.1 hz (P874.valid_pos (hA.valid hz)) s _ (List.getElem_mem _)

/-- **What a terminal consumes.** -/
theorem stop_full {t : MosaicTime} (hi : (mosaicRequests h)[i]? = some (.terminal n t))
    (hp : ∃ z, (readMosaicPiece x P (mosaicRequests h) m i (.terminal n t)).after = some z ∧ 0 < z.disk.filling.1) (k : ℕ) : Gapless x (chartInterface x P h m (i, false, k)) := by
  obtain ⟨z, hz, hp⟩ := hp
  change mosaicState x n (requestStep x P (mosaicRequests h) m n t) = some z at hz
  have hc := P1118.caller_of_state hz
  rw [stop_ports hi k x P hz]
  refine gapless_get (fun l hl => ?_) k
  split_ifs at hl
  · obtain rfl := List.mem_singleton.1 hl
    exact gapless_zip fun v hv => boundary_side hv
  · rcases List.mem_cons.1 hl with rfl | hl
    · refine gapless_zip fun v hv => ?_
      rcases List.mem_append.1 hv with hv | hv
      · exact side_edges hc hz hp .left v hv
      · obtain ⟨c, hc⟩ := hc
        exact boundary_side (P1312.frame_boundary hc hz hp (.inr (.inl (List.mem_singleton.1 hv))))
    · obtain rfl := List.mem_singleton.1 hl
      exact gapless_zip (side_edges hc hz hp .right)

/-- **Jumps consume at most three slots.** -/
theorem jump_few {r : MosaicRequest} (hi : (mosaicRequests h)[i]? = some r) (hj : r.isJump = true) (hv : (readMosaicPiece x P (mosaicRequests h) m i r).Valid P (mosaicRequests h) m) (k : ℕ) :
    (chartInterface x P h m (i, false, k)).length ≤ 3 := by
  obtain ⟨L, h1, h2⟩ := P1686.glued_piece hi hv hj
  obtain ⟨z, e, hz, he, hb, hev⟩ := P865.jump_before hi hj hv
  obtain ⟨c, hc⟩ := P1118.caller_of_state hz
  have hA : Alive x r.address := ⟨⟨c, hc⟩, by have := (List.getElem?_eq_some_iff.1 he).1; omega⟩
  have vz := hA.valid hz
  have hp := P874.valid_pos vz
  have key : ∀ l ∈ z.freshSides (e.after.disk.boundary ++ e.child.boundary), l.length ≤ 3 := fun l hl => by
    obtain ⟨s, -, rfl⟩ := List.mem_map.1 hl
    refine le_trans ?_ h1
    rw [← List.length_map (f := Prod.fst)]
    refine (List.Nodup.subperm ?_ fun v hv => ?_).length_le
    · refine (P2019.side_nodup vz.2.1 s).sublist ?_
      have := (List.filter_sublist (p := fun a : ℕ × ℕ => decide (a.1 ∉ e.after.disk.boundary ++ e.child.boundary)) (l := sideLabels z.frame s)).map Prod.fst
      unfold sideLabels at this ⊢
      rwa [List.zipIdx_map_fst] at this
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hv
      obtain ⟨a1, a2⟩ := List.mem_filter.1 ha
      have a2 : a.1 ∉ e.after.disk.boundary ++ e.child.boundary := by simpa using a2
      refine h2 z e a.1 hb (by rw [hev]; exact List.mem_singleton_self _) (List.mem_append_left _ (P1312.frame_boundary hc hz hp ?_)) (fun h => a2 (List.mem_append_left _ h)) fun h => a2 (List.mem_append_right _ h)
      rcases P1312.side_mem a1 with h | h
      · exact .inl h
      · exact .inr (.inr ⟨s, h⟩)
  have get : ∀ {ls : List (List (ℕ × ℕ))}, (∀ l ∈ ls, l.length ≤ 3) → ((ls[k]?).getD []).length ≤ 3 := fun {ls} hl => by
    cases hk : ls[k]? with
    | none => exact Nat.zero_le _
    | some l => exact hl l (List.mem_of_getElem? hk)
  rw [P1648.port_read hi]
  refine get fun l hl => ?_
  rw [ite_eq_right Bool.false_ne_true] at hl
  unfold MosaicPiece.inputs at hl
  rw [P865.request_eq, hb, hev] at hl
  cases r with
  | bridge n ε =>
    obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
    rw [List.length_map]; exact key l' hl'
  | face n ε =>
    dsimp only [List.head?] at hl
    split_ifs at hl
    · exact key l hl
    · exact absurd hl List.not_mem_nil
  | chunk n ε t u =>
    dsimp only [List.head?] at hl
    split_ifs at hl
    · exact key l hl
    · exact absurd hl List.not_mem_nil
  | _ => cases hj

theorem central_none {t u : MosaicTime} (hi : (mosaicRequests h)[i]? = some (.central t u)) (k : ℕ) : chartInterface x P h m (i, false, k) = [] := by
  rw [P1648.port_read hi]; rfl

end CriticalFK.P2176
