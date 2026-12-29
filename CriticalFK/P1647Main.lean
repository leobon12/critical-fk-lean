import CriticalFK.P1647Read

/-! P1647: the transports out of sweeps settle (`P965.Gap6`, with the tame readings and the settled tops as hypotheses). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1647
open I01 S08 P799 P961 P965 P1645 P872 P865 P1514
open P873 (IsCentral)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n : S12.Address} {h : ℕ} {S : ℕ → List (ℕ × ℕ)}

theorem interface_eq (x : PalmSample) (P : ℝ) {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests h)[i]? = some r) (b : Bool) (k : ℕ) :
    chartInterface x P h m (i, b, k) = ((if b then (readMosaicPiece x P (mosaicRequests h) m i r).outputs
      else (readMosaicPiece x P (mosaicRequests h) m i r).inputs)[k]?).getD [] := by
  unfold chartInterface
  rw [pieces_get, pieceAt, hi]; rfl

theorem source_eq {i : ℕ} {t u : MosaicTime} (hi : (mosaicRequests h)[i]? = some (.sweep n t u)) (k : ℕ) :
    (∃ s0, ∀ x P, chartInterface x P h m (i, true, k) = newLabels x P h m n t u s0) ∨ ∀ x P, chartInterface x P h m (i, true, k) = [] := by
  have e : ∀ x P, chartInterface x P h m (i, true, k) = ((match mosaicState x n (requestStep x P (mosaicRequests h) m n t),
      mosaicState x n (requestStep x P (mosaicRequests h) m n u) with
      | some z, some w => w.freshSides z.disk.boundary
      | _, _ => [])[k]?).getD [] := fun x P => by rw [interface_eq x P hi]; rfl
  rcases k with - | - | k
  · refine .inl ⟨.left, fun x P => ?_⟩
    rw [e, newLabels]; cases mosaicState x n (requestStep x P (mosaicRequests h) m n t) <;> cases mosaicState x n (requestStep x P (mosaicRequests h) m n u) <;> rfl
  · refine .inl ⟨.right, fun x P => ?_⟩
    rw [e, newLabels]; cases mosaicState x n (requestStep x P (mosaicRequests h) m n t) <;> cases mosaicState x n (requestStep x P (mosaicRequests h) m n u) <;> rfl
  · refine .inr fun x P => ?_
    rw [e]; cases mosaicState x n (requestStep x P (mosaicRequests h) m n t) <;> cases mosaicState x n (requestStep x P (mosaicRequests h) m n u) <;> rfl

theorem source_sorted (x : PalmSample) (P : ℝ) (t u : MosaicTime) (s0 : F14.Side) : (newLabels x P h m n t u s0).Pairwise fun a b => a.2 < b.2 := by
  unfold newLabels
  split
  · exact labels_sorted _ _ _
  · exact List.Pairwise.nil

theorem live_of (E : Env p ω h m) {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests h)[i]? = some r) (h0 : ¬ IsCentral r) {t : MosaicTime}
    (hs : ∀ᶠ j in atTop, (mosaicState (p.finite j ω) r.address (stp p ω h m r.address t j)).isSome) : Live p ω h m r.address t := by
  filter_upwards [trace_pos E (named_of_occurs (occurs_of hi h0)), hs] with j ⟨c, h1, h2⟩ h3
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 h3
  exact ⟨c, z, h1, h2, hz⟩

/-- Freshness settles. -/
theorem fresh_fixed (E : Env p ω h m) (hn : Named (mosaicRequests h) n) : ∃ g : Prop, ∀ᶠ j in atTop,
    (((mosaicCaller (p.finite j ω) n).map (·.fresh)).getD false = true ↔ g) := by
  obtain ⟨a, v, -, hf⟩ := node_of (typ_of E.set) hn
  have hc := caller_ev (typ_of E.set) hn
  by_cases h : ∃ᶠ j in atTop, ∃ c, finiteCaller (p.finite j ω) a = some c ∧ c.fresh = true
  · refine ⟨True, ?_⟩
    filter_upwards [P1513.fresh_persist E.set.ready a h, hf, hc] with j h1 h2 ⟨c, h3⟩
    simp [h3, h1 c (h2 ▸ h3)]
  · refine ⟨False, ?_⟩
    filter_upwards [not_frequently.1 h, hf, hc] with j h1 h2 ⟨c, h3⟩
    simp only [h3, Option.map_some, Option.getD_some, iff_false]
    exact fun h4 => h1 ⟨c, h2 ▸ h3, h4⟩

theorem use_all_sweep (E : Env p ω h m) {i : ℕ} {t u : MosaicTime} (hi : (mosaicRequests h)[i]? = some (.sweep n t u)) (k : ℕ)
    (hA : Apart p ω h m S n t ∨ Anch p ω h m S n t) (hS : ∀ᶠ j in atTop, (S j).Pairwise fun a b => a.2 < b.2) :
    Settled S fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, false, k) := by
  have e : ∀ (x : PalmSample) (P : ℝ) z w, mosaicState x n (requestStep x P (mosaicRequests h) m n t) = some z → mosaicState x n (requestStep x P (mosaicRequests h) m n u) = some w →
      chartInterface x P h m (i, false, k) = ((z.freshSides w.disk.boundary)[k]?).getD [] := fun x P z w hz hw => by
    rw [interface_eq x P hi]
    change ((match mosaicState x n (requestStep x P (mosaicRequests h) m n t), mosaicState x n (requestStep x P (mosaicRequests h) m n u) with
      | some z, some w => z.freshSides w.disk.boundary
      | _, _ => [])[k]?).getD [] = _
    rw [hz, hw]
  by_cases hk : k < 2
  · obtain ⟨s, hs⟩ : ∃ s : F14.Side, ∀ {y : PalmSample} (z : PeelState (ST1.representative y.2.1.1.1)) L,
        ((z.freshSides L)[k]?).getD [] = (sideLabels z.frame s).filter fun a => a.1 ∉ L := by
      interval_cases k
      · exact ⟨.left, fun z L => rfl⟩
      · exact ⟨.right, fun z L => rfl⟩
    exact use_sweep E hi s hA hS (.of_forall fun j z w hz hw => by rw [e _ _ z w hz hw, hs])
  · refine empty_fixed ?_
    filter_upwards [sweep_states E hi] with j ⟨c, z, w, h1, h2, h3, h4, h5⟩
    rw [e _ _ z w h3 h4]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hk)
    rw [Nat.add_comm]; rfl

theorem use_all_terminal (E : Env p ω h m) {i : ℕ} {t : MosaicTime} (hi : (mosaicRequests h)[i]? = some (.terminal n t)) (k : ℕ)
    (hl : Live p ω h m n t)
    (hA : Apart p ω h m S n t ∨ (Anch p ω h m S n t ∧ ((∀ᶠ j in atTop, 0 < stp p ω h m n t j) ∨ RimOK p ω h m S n)))
    (hS : ∀ᶠ j in atTop, (S j).Pairwise fun a b => a.2 < b.2) :
    Settled S fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, false, k) := by
  have hc : IsCut h n t := .stop (List.mem_of_getElem? hi)
  have e : ∀ (x : PalmSample) (P : ℝ) z, mosaicState x n (requestStep x P (mosaicRequests h) m n t) = some z → chartInterface x P h m (i, false, k) =
      ((if requestStep x P (mosaicRequests h) m n t = 0 ∧ ((mosaicCaller x n).map fun c : FanCaller (ST1.representative x.2.1.1.1) => c.fresh).getD false = true then [z.disk.boundary.zipIdx] else
        [(z.frame.active :: z.frame.left.reverse ++ [z.frame.target]).zipIdx, sideLabels z.frame .right])[k]?).getD [] := fun x P z hz => by
    rw [interface_eq x P hi]
    change ((match mosaicState x n (requestStep x P (mosaicRequests h) m n t) with
      | some w => if requestStep x P (mosaicRequests h) m n t = 0 ∧ ((mosaicCaller x n).map fun c : FanCaller (ST1.representative x.2.1.1.1) => c.fresh).getD false = true then [w.disk.boundary.zipIdx] else
        [(w.frame.active :: w.frame.left.reverse ++ [w.frame.target]).zipIdx, sideLabels w.frame .right]
      | none => [])[k]?).getD [] = _
    rw [hz]
  obtain ⟨g, hg⟩ := fresh_fixed E (named_of_occurs (occurs_of hi (by rintro ⟨_, _, h⟩; cases h)))
  have hv := E.set.legal.at hi
  by_cases h0 : t = .start ∧ g
  · obtain ⟨rfl, h0⟩ := h0
    have e1 : ∀ᶠ j in atTop, ∃ c z, mosaicCaller (p.finite j ω) n = some c ∧ 0 < (mosaicTrace (p.finite j ω) n).length ∧
        mosaicState (p.finite j ω) n 0 = some z ∧ chartInterface (p.finite j ω) (p.scale j) h m (i, false, k) = ([z.disk.boundary.zipIdx][k]?).getD [] := by
      filter_upwards [hl, hg] with j ⟨c, z, h1, h2, h3⟩ h4
      refine ⟨c, z, h1, h2, h3, ?_⟩
      rw [e _ _ z h3, ite_eq_left ⟨rfl, h4.2 h0⟩]
    rcases k with - | k
    · refine rim_fixed E.set (hA.imp id fun h => h.2.resolve_left fun h1 => ?_) hS (e1.mono fun j ⟨c, z, h1, h2, h3, h4⟩ => ⟨c, z, h1, h2, h3, h4⟩)
      obtain ⟨j, hj⟩ := h1.exists; exact Nat.lt_irrefl _ hj
    · exact empty_fixed (e1.mono fun j ⟨c, z, h1, h2, h3, h4⟩ => h4)
  · have e1 : ∀ᶠ j in atTop, ∀ z, mosaicState (p.finite j ω) n (stp p ω h m n t j) = some z → chartInterface (p.finite j ω) (p.scale j) h m (i, false, k) =
        ([(z.frame.active :: z.frame.left.reverse ++ [z.frame.target]).zipIdx, sideLabels z.frame .right][k]?).getD [] := by
      filter_upwards [hv, hg] with j h1 h2 z h3
      rw [e _ _ z h3, ite_eq_right]
      rintro ⟨h4, h5⟩
      refine h0 ⟨?_, h2.1 h5⟩
      by_contra h6
      have h7 : 0 < stp p ω h m n t j := h1.2.2.2.2 h6
      exact h7.ne' h4
    have hA' := hA.imp id And.left
    rcases k with - | - | k
    · refine use_terminal E hc hl .left True hA' hS ?_
      filter_upwards [e1, hl] with j h1 ⟨c, y, h2, h3, h4⟩ z hz
      have vz := valid_state h2 h3 hz
      rw [h1 z hz]
      constructor
      · intro v b b' h5 h6
        refine zipIdx_unique ?_ h5 h6
        have h7 := vz.2.1
        rw [SlotFrame.Valid] at h7
        have h8 := List.nodup_cons.1 h7
        have h9 := (List.nodup_append.1 h8.2).1
        rw [List.cons_append, List.nodup_cons, List.mem_append, List.nodup_append]
        rw [List.nodup_append] at h9
        refine ⟨?_, List.nodup_reverse.2 h9.1, List.nodup_singleton _, fun a ha b hb => ?_⟩
        · rintro (h | h)
          · exact h9.2.2 _ (List.mem_reverse.1 h) _ (List.mem_singleton_self _) rfl
          · exact target_active vz.2.1 (List.mem_singleton.1 h).symm
        · rintro rfl
          rw [List.mem_singleton.1 hb] at ha
          exact h8.1 (List.mem_append_left _ (List.mem_append_left _ (List.mem_reverse.1 ha)))
      · intro v b
        have : (z.frame.active :: z.frame.left.reverse ++ [z.frame.target]).zipIdx =
            sideLabels z.frame .left ++ [(z.frame.target, z.frame.left.length + 1)] := by
          rw [List.zipIdx_append]
          simp [sideLabels, SlotFrame.sideList]
        change (v, b) ∈ (z.frame.active :: z.frame.left.reverse ++ [z.frame.target]).zipIdx ↔ _
        rw [this, List.mem_append, List.mem_singleton]
        simp [SlotFrame.sideList]
    · refine use_terminal E hc hl .right False hA' hS ?_
      filter_upwards [e1, hl] with j h1 ⟨c, y, h2, h3, h4⟩ z hz
      rw [h1 z hz]
      refine ⟨one_side (valid_state h2 h3 hz).2.1 _, fun v b => ?_⟩
      simp
    · refine empty_fixed ?_
      filter_upwards [e1, hl] with j h1 ⟨c, y, h2, h3, h4⟩
      rw [h1 y h4]; rfl

end CriticalFK.P1647
