import CriticalFK.P1647Use

/-! P1647: the consuming interfaces of sweeps, bridges, rings and terminals as `Items`. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1647
open I01 S08 P799 P961 P965 P1645 P872 P865 P1514
open P873 (IsCentral)

section finite
variable {x : PalmSample} {P : ℝ} {q : MosaicRequests} {m : MosaicMarks} {n : S12.Address} {c : FanCaller (ST1.representative x.2.1.1.1)}

/-- A slot of a side which is still on the boundary at a later state: below the minimum, or it is the active slot there. -/
theorem kept (hc : mosaicCaller x n = some c) (h0 : 0 < (mosaicTrace x n).length) {l l' : ℕ} (hl : l < l') {z w} (hz : mosaicState x n l = some z)
    (hw : mosaicState x n l' = some w) {s : F14.Side} {k v : ℕ} (hv : (z.frame.sideList s)[k]? = some v) : v ∈ w.disk.boundary ↔
      k < low x n l l' s ∨ ((z.frame.sideList s)[(w.frame.sideList s).length]? = some w.frame.active ∧ k = (w.frame.sideList s).length) := by
  have vz := valid_state hc h0 hz
  have vw := valid_state hc h0 hw
  have hvz : v ∈ z.disk.boundary := (mem_boundary vz).2 (.inr (.inr ⟨s, k, hv⟩))
  constructor
  · intro h
    rcases (mem_boundary vw).1 h with h1 | h1 | ⟨s', k', h1⟩
    · subst h1
      obtain ⟨s', h2⟩ := top_old hc h0 hl hz hw hvz
      obtain ⟨rfl, rfl⟩ := side_unique vz.2.1 hv h2
      exact .inr ⟨h2, rfl⟩
    · rw [target_later hc hz hw] at h1
      exact (target_side vz.2.1 hv h1).elim
    · have h2 := side_old hc h0 hl.le hz hw h1
      have h3 := h2.1.1 hvz
      obtain ⟨rfl, rfl⟩ := side_unique vz.2.1 (h2.2 h3) hv
      exact .inl h3
  · rintro (h | ⟨h, rfl⟩)
    · exact (mem_boundary vw).2 (.inr (.inr ⟨s, k, side_new hc h0 hl.le hz hw hv h⟩))
    · exact (mem_boundary vw).2 (.inl (Option.some.inj (hv.symm.trans h)))

/-- What a jump piece reads. -/
theorem jump_read {i r} (hi : q[i]? = some r) (hr : r.isJump = true) (hv : (readMosaicPiece x P q m i r).Valid P q m) :
    ∃ (z : _) (e : PeelEvent (ST1.representative x.2.1.1.1)), designatedStep x P q m r.address i = some (readMosaicPiece x P q m i r).first ∧
      mosaicState x r.address (readMosaicPiece x P q m i r).first = some z ∧ (mosaicTrace x r.address)[(readMosaicPiece x P q m i r).first]? = some e ∧
      (readMosaicPiece x P q m i r).before = some z ∧ (readMosaicPiece x P q m i r).events = [e] := by
  obtain ⟨h1, e, h2, h3⟩ := jump_step hi hr hv
  rw [firstAt_eq hi] at h1 h3
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 hv.2.1
  refine ⟨z, e, h1, ?_, h3, hz, h2⟩
  rw [← hz]
  have hv' := hv.2.1
  cases r with
  | bridge a ε =>
    cases hj : mosaicJump x a P ε false (m.2[i]?.getD 0) with
    | none => simp [readMosaicPiece, MosaicRequest.address, hj] at hv'
    | some je => simp only [readMosaicPiece, MosaicRequest.address, hj]
  | face a ε =>
    cases hj : mosaicJump x a P ε true (m.2[i]?.getD 0) with
    | none => simp [readMosaicPiece, MosaicRequest.address, hj] at hv'
    | some je => simp only [readMosaicPiece, MosaicRequest.address, hj]
  | chunk a ε t u =>
    cases hj : mosaicJump x a P ε true (m.2[i]?.getD 0) with
    | none => simp [readMosaicPiece, MosaicRequest.address, hj] at hv'
    | some je => simp only [readMosaicPiece, MosaicRequest.address, hj]
  | _ => cases hr

theorem fresh_get (x : PalmSample) (k : ℕ) : (∃ s, ∀ (z : PeelState (ST1.representative x.2.1.1.1)) E,
    ((z.freshSides E)[k]?).getD [] = (sideLabels z.frame s).filter fun a => a.1 ∉ E) ∨
    ∀ (z : PeelState (ST1.representative x.2.1.1.1)) E, ((z.freshSides E)[k]?).getD [] = [] := by
  rcases k with - | - | k
  · exact .inl ⟨.left, fun z E => rfl⟩
  · exact .inl ⟨.right, fun z E => rfl⟩
  · exact .inr fun z E => rfl
end finite

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n : S12.Address} {h : ℕ} {S T : ℕ → List (ℕ × ℕ)}

theorem empty_fixed (hT : ∀ᶠ j in atTop, T j = []) : Settled S T := by
  refine ⟨(false, []), hT.mono fun j hj => ?_⟩
  have h : ∀ (l : List (ℕ × ℕ)) b, transportValues l [] b = [] := fun l b => by
    unfold transportValues
    rw [List.dedup_eq_nil, List.flatMap_eq_nil_iff]
    intro a _; rfl
  simp [hj, transportReversed, transportSignature, h]

/-- **A later sweep** as consumer. -/
theorem use_sweep (E : Env p ω h m) {i : ℕ} {t u : MosaicTime} (hi : (mosaicRequests h)[i]? = some (.sweep n t u)) (s : F14.Side)
    (hA : Apart p ω h m S n t ∨ Anch p ω h m S n t) (hS : ∀ᶠ j in atTop, (S j).Pairwise fun a b => a.2 < b.2)
    (hT : ∀ᶠ j in atTop, ∀ z w, mosaicState (p.finite j ω) n (stp p ω h m n t j) = some z → mosaicState (p.finite j ω) n (stp p ω h m n u j) = some w →
      T j = (sideLabels z.frame s).filter fun a => a.1 ∉ w.disk.boundary) : Settled S T := by
  have C := cls E.set n
  have hm := List.mem_of_getElem? hi
  have ct : IsCut h n t := .sweep_first hm
  have cu : IsCut h n u := .sweep_last hm
  have G := sweep_states E hi
  have kl : KK p ω h m n (lowAt (fun j => p.finite j ω) p.scale h m n t u s) := .low ct cu
  have kH := seen_len (p := p) (ω := ω) (m := m) ct s
  have kW := seen_len (p := p) (ω := ω) (m := m) cu s
  obtain ⟨g, hg⟩ := E.tops n t u s ct cu
  refine items_fixed E.set (G.mono fun j ⟨c, z, w, h1, h2, h3, h4, h5⟩ => ⟨c, z, h1, h2, h3⟩) hA
    ⟨True, lowAt (fun j => p.finite j ω) p.scale h m n t u s, fun j => if g then sideLen (p.finite j ω) n (stp p ω h m n u j) s else sideLen (p.finite j ω) n (stp p ω h m n t j) s,
      fun j => max (lowAt (fun j => p.finite j ω) p.scale h m n t u s j) (sideLen (p.finite j ω) n (stp p ω h m n u j) s + 1),
      fun j => if g then sideLen (p.finite j ω) n (stp p ω h m n t j) s else 0, fun j => sideLen (p.finite j ω) n (stp p ω h m n t j) s, False, fun _ => 0, False⟩
    s hS ?_ kl ?_ (C.max kl (C.addc kW 1)) ?_ kH (C.const 0) ?_
  · filter_upwards [G, hT] with j ⟨c, z, w, h1, h2, h3, h4, h5⟩ h6
    rw [h6 z w h3 h4]
    exact (one_side (valid_state h1 h2 h3).2.1 s).filter _
  · by_cases h0 : g <;> simp only [h0, ite_true, ite_false]
    · exact kW
    · exact kH
  · by_cases h0 : g <;> simp only [h0, ite_true, ite_false]
    · exact kH
    · exact C.const 0
  · filter_upwards [G, hT, hg] with j ⟨c, z, w, h1, h2, h3, h4, h5⟩ h6 h7 z' h8
    cases h3.symm.trans h8
    have h9 : ((z.frame.sideList s)[(w.frame.sideList s).length]? = some w.frame.active) ↔ g := by
      rw [← h7]
      constructor
      · exact fun h => ⟨z, w, h3, h4, h⟩
      · rintro ⟨z', w', k1, k2, k3⟩
        cases h3.symm.trans k1; cases h4.symm.trans k2; exact k3
    have hlow : lowAt (fun j => p.finite j ω) p.scale h m n t u s j = (low (p.finite j ω) n (stp p ω h m n t j) (stp p ω h m n u j) s : ℤ) := rfl
    refine ⟨by dsimp only; rw [sideLen_eq h3], fun v b => ?_⟩
    rw [h6 z w h3 h4, List.mem_filter, mem_sideLabels, decide_eq_true_iff]
    simp only [true_and, false_and, or_false, hlow, sideLen_eq h3, sideLen_eq h4]
    constructor
    · rintro ⟨⟨rfl, h10⟩ | ⟨k, h10, h11⟩, h12⟩
      · exact .inl ⟨h10, rfl⟩
      · refine .inr ⟨k, h11, ?_, by omega⟩
        rw [kept h1 h2 h5 h3 h4 h11, h9, not_or] at h12
        have := h12.1
        by_cases h0 : g
        · have h13 : k ≠ (w.frame.sideList s).length := fun h => h12.2 ⟨h0, h⟩
          have := (List.getElem?_eq_some_iff.1 h11).1
          simp only [h0, ite_true]
          rcases lt_or_gt_of_ne h13 with h14 | h14
          · exact .inl ⟨by omega, by omega⟩
          · exact .inr ⟨max_le (by omega) (by omega), by omega⟩
        · have := (List.getElem?_eq_some_iff.1 h11).1
          simp only [h0, ite_false]
          exact .inl ⟨by omega, by omega⟩
    · rintro (⟨rfl, rfl⟩ | ⟨k, h10, h11, h12⟩)
      · exact ⟨.inl ⟨rfl, rfl⟩, active_gone h1 h5 h3 h4⟩
      · refine ⟨.inr ⟨k, by omega, h10⟩, ?_⟩
        rw [kept h1 h2 h5 h3 h4 h10, h9]
        rintro (h13 | ⟨h13, h14⟩)
        · rcases h11 with ⟨k1, -⟩ | ⟨k1, -⟩
          · omega
          · have := (le_max_left _ _).trans k1; omega
        · simp only [h13, ite_true] at h11
          rcases h11 with ⟨-, k1⟩ | ⟨k1, -⟩
          · omega
          · have := (le_max_right _ _).trans k1; omega

/-- **A terminal** which does not read its rim: the left side with the target, or the right side. -/
theorem use_terminal (E : Env p ω h m) {t : MosaicTime} (hc : IsCut h n t) (hl : Live p ω h m n t) (s : F14.Side) (g : Prop)
    (hA : Apart p ω h m S n t ∨ Anch p ω h m S n t) (hS : ∀ᶠ j in atTop, (S j).Pairwise fun a b => a.2 < b.2)
    (hT : ∀ᶠ j in atTop, ∀ z, mosaicState (p.finite j ω) n (stp p ω h m n t j) = some z → One (T j) ∧ ∀ v b, (v, b) ∈ T j ↔
      (v, b) ∈ sideLabels z.frame s ∨ (g ∧ v = z.frame.target ∧ b = (z.frame.sideList s).length + 1)) : Settled S T := by
  have C := cls E.set n
  have kH := seen_len (p := p) (ω := ω) (m := m) hc s
  refine items_fixed E.set hl hA ⟨True, fun _ => 0, fun j => sideLen (p.finite j ω) n (stp p ω h m n t j) s, fun _ => 0, fun _ => 0,
    fun j => sideLen (p.finite j ω) n (stp p ω h m n t j) s, False, fun _ => 0, g⟩ s hS ?_ (C.const 0) kH (C.const 0) (C.const 0) kH (C.const 0) ?_
  · filter_upwards [hl, hT] with j ⟨c, z, h1, h2, h3⟩ h4
    exact (h4 z h3).1
  · filter_upwards [hT] with j h4 z h3
    refine ⟨by dsimp only; rw [sideLen_eq h3], fun v b => ?_⟩
    rw [(h4 z h3).2, mem_sideLabels]
    simp only [true_and, false_and, false_or, sideLen_eq h3, or_assoc]
    refine or_congr ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩ (or_congr ?_ ?_)
    · refine exists_congr fun k => ?_
      constructor
      · rintro ⟨h5, h6⟩
        have := (List.getElem?_eq_some_iff.1 h6).1
        exact ⟨h6, .inl ⟨by omega, by omega⟩, by omega⟩
      · rintro ⟨h6, -, h7⟩; exact ⟨by omega, h6⟩
    · refine and_congr_right fun _ => and_congr_right fun _ => ?_
      omega

/-- **A jump** as consumer: the active slot, and for a bridge the paired slot. -/
theorem use_jump (E : Env p ω h m) {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests h)[i]? = some r) (ha : r.address = n) (hj : r.isJump = true)
    (hl : Live p ω h m n (.beforeJump i)) (s : F14.Side) (g g' : Prop)
    (hA : Apart p ω h m S n (.beforeJump i) ∨ Anch p ω h m S n (.beforeJump i)) (hS : ∀ᶠ j in atTop, (S j).Pairwise fun a b => a.2 < b.2)
    (hT : ∀ᶠ j in atTop, ∀ z, mosaicState (p.finite j ω) n (stp p ω h m n (.beforeJump i) j) = some z → ∀ v b, (v, b) ∈ T j ↔
      b = 0 ∧ ((g ∧ v = z.frame.active) ∨ (g' ∧ (z.frame.sideList s)[sideLen (p.finite j ω) n (stp p ω h m n (.afterJump i) j) s + 1]? = some v))) :
    Settled S T := by
  have C := cls E.set n
  have cb : IsCut h n (.beforeJump i) := .before hi ha hj
  have ca : IsCut h n (.afterJump i) := .after hi ha hj
  have kH := seen_len (p := p) (ω := ω) (m := m) cb s
  refine items_fixed E.set hl hA ⟨g, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0,
    fun j => sideLen (p.finite j ω) n (stp p ω h m n (.beforeJump i) j) s, g', fun j => sideLen (p.finite j ω) n (stp p ω h m n (.afterJump i) j) s + 1, False⟩
    s hS ?_ (C.const 0) (C.const 0) (C.const 0) (C.const 0) kH (C.addc (seen_len ca s) 1) ?_
  · filter_upwards [hl, hT] with j ⟨c, z, h1, h2, h3⟩ h4 v b b' h5 h6
    rw [((h4 z h3 _ _).1 h5).1, ((h4 z h3 _ _).1 h6).1]
  · filter_upwards [hT] with j h4 z h3
    refine ⟨by dsimp only; rw [sideLen_eq h3], fun v b => ?_⟩
    rw [h4 z h3]
    constructor
    · rintro ⟨rfl, ⟨h5, h6⟩ | ⟨h5, h6⟩⟩
      · exact .inl ⟨h5, h6, rfl⟩
      · exact .inr (.inr (.inl ⟨h5, ⟨_, h6, by push_cast; rfl⟩, rfl⟩))
    · rintro (⟨h5, h6, h7⟩ | ⟨k, -, (⟨h5, h6⟩ | ⟨h5, h6⟩), -⟩ | ⟨h5, ⟨k, h6, h7⟩, h8⟩ | ⟨h5, -⟩)
      · exact ⟨h7, .inl ⟨h5, h6⟩⟩
      · exact absurd h6 (not_lt.2 h5)
      · exact absurd h6 (not_lt.2 h5)
      · refine ⟨h8, .inr ⟨h5, ?_⟩⟩
        rw [← h6]; congr 1; dsimp only at h7; omega
      · exact h5.elim

end CriticalFK.P1647
