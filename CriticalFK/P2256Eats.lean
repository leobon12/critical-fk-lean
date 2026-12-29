import CriticalFK.P2256Tops
import CriticalFK.P2256Lead

/-! P2256, part 10: the two lists of a later passage (`sweep_eats`) and of a later terminal (`terminal_two`) are read from the two prolonged sides of its caller; only a fresh terminal at the start reads the rim. After the proofs of `P2254.sweep_long`, `P2254.terminal_long`, with the number 0. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2256
open I01 S08 S03 P799 P961 P965 P1645 P872 P865 P1514 P1647 P2254
open P873 (IsCentral)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n : S12.Address} {h : ℕ}


variable (E : Gem p ω h m)
include E

/-- **A later passage.** -/
theorem sweep_eats {i : ℕ} {t u : MosaicTime} (hi : (mosaicRequests h)[i]? = some (.sweep n t u)) (ht : Early t) {k : ℕ} (hk : k < 2) :
    Eats p ω h m n (sd k) t fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, false, k) := by
  have e : ∀ (x : PalmSample) (P : ℝ) z w, mosaicState x n (requestStep x P (mosaicRequests h) m n t) = some z → mosaicState x n (requestStep x P (mosaicRequests h) m n u) = some w →
      chartInterface x P h m (i, false, k) = ((z.freshSides w.disk.boundary)[k]?).getD [] := fun x P z w hz hw => by
    rw [interface_eq x P hi]
    change ((match mosaicState x n (requestStep x P (mosaicRequests h) m n t), mosaicState x n (requestStep x P (mosaicRequests h) m n u) with
      | some z, some w => z.freshSides w.disk.boundary
      | _, _ => [])[k]?).getD [] = _
    rw [hz, hw]
  have hs : ∀ {y : PalmSample} (z : PeelState (ST1.representative y.2.1.1.1)) L, ((z.freshSides L)[k]?).getD [] = (sideLabels z.frame (sd k)).filter fun a => a.1 ∉ L := by
    interval_cases k
    · exact fun z L => rfl
    · exact fun z L => rfl
  generalize sd k = s at hs ⊢
  have hm := List.mem_of_getElem? hi
  have G := sweep_states E.gen.env hi
  have hlt : ∀ᶠ j in atTop, stp p ω h m n t j < stp p ω h m n u j := G.mono fun j ⟨_, _, _, _, _, _, _, h⟩ => h
  have ct : IsCut h n t := .sweep_first hm
  have W : Wn p ω h m n t u := ⟨ct, .sweep_last hm, hlt.mono fun j h => h.le⟩
  have hn : Here p ω n := G.mono fun j ⟨c, _, _, h, _⟩ => ⟨c, h⟩
  obtain ⟨g, hg⟩ := E.gen.env.tops n t u s ct W.lst
  have hc : (0 : ℤ) ≤ if g then 1 else 0 := by split_ifs <;> omega
  refine ⟨fun j => lw p ω h m n s t u j + 1 + if g then 1 else 0, ?_, fun lo hi q => ((q.below _ W hlt).subc E.gen.scale hc).congr (.of_forall fun j => by ring), ?_⟩
  · filter_upwards [first_ne E hn ct W.lst ht hlt s, W.le] with j h1 h2
    have : lw p ω h m n s t u j ≤ lw p ω h m n s t t j := by rw [lw_len]; exact Int.ofNat_le.2 (low_le (x := p.finite j ω) (n := n) le_rfl h2 s)
    split_ifs <;> omega
  · filter_upwards [G, hg] with j ⟨c, z, w, h1, h2, h3, h4, h5⟩ h7 z' h8 v b
    cases h3.symm.trans h8
    have h9 : ((z.frame.sideList s)[(w.frame.sideList s).length]? = some w.frame.active) ↔ g := by
      rw [← h7]
      constructor
      · exact fun h => ⟨z, w, h3, h4, h⟩
      · rintro ⟨z', w', k1, k2, k3⟩
        cases h3.symm.trans k1; cases h4.symm.trans k2; exact k3
    have hlow : lw p ω h m n s t u j = (low (p.finite j ω) n (stp p ω h m n t j) (stp p ω h m n u j) s : ℤ) := rfl
    have hge : g → (w.frame.sideList s).length ≤ low (p.finite j ω) n (stp p ω h m n t j) (stp p ω h m n u j) s := fun hg' => by
      obtain ⟨r, hr⟩ : ∃ r, stp p ω h m n u j = r + 1 := ⟨stp p ω h m n u j - 1, by omega⟩
      have k1 := top_low h1 h2 (k := r) (by omega) h3 (hr ▸ h4) (h9.2 hg')
      rw [hr, low_succ (by omega), sideLen_eq (hr ▸ h4)]
      exact le_min k1.le le_rfl
    have hle : low (p.finite j ω) n (stp p ω h m n t j) (stp p ω h m n u j) s ≤ (w.frame.sideList s).length := by
      rw [← sideLen_eq h4]; exact low_le h5.le le_rfl s
    rw [e _ _ z w h3 h4, hs, List.mem_filter, mem_sideLabels, decide_eq_true_iff, hlow]
    have keep : ∀ q : ℕ, (z.frame.sideList s)[q]? = some v → (v ∉ w.disk.boundary ↔ (low (p.finite j ω) n (stp p ω h m n t j) (stp p ω h m n u j) s : ℤ) + 1 + (if g then 1 else 0) ≤ q + 1) := fun q hq => by
      rw [kept h1 h2 h5 h3 h4 hq, h9]
      by_cases h0 : g
      · have := hge h0
        simp only [h0, true_and, ite_true]; omega
      · simp only [h0, false_and, or_false, ite_false]; omega
    constructor
    · rintro ⟨⟨h10, h11⟩ | ⟨q, h10, h11⟩, h12⟩
      · exact .inl ⟨h10, h11⟩
      · have := (keep q h11).1 h12
        have h13 := (List.getElem?_eq_some_iff.1 h11).1
        exact .inr ⟨by omega, by omega, .inr ⟨q, h10, h11⟩⟩
    · rintro (⟨h10, h11⟩ | ⟨h13, h10, ⟨h11, -⟩ | ⟨q, h11, h12⟩⟩)
      · refine ⟨.inl ⟨h10, h11⟩, h11 ▸ active_gone h1 h5 h3 h4⟩
      · split_ifs at h10 <;> omega
      · exact ⟨.inr ⟨q, h11, h12⟩, (keep q h12).2 (by omega)⟩

/-- **A later terminal**: fresh at the start, or read from the sides. -/
theorem terminal_two {i : ℕ} {t : MosaicTime} (hi : (mosaicRequests h)[i]? = some (.terminal n t)) (hl : Live p ω h m n t) :
    (t = .start ∧ (∀ᶠ j in atTop, ((mosaicCaller (p.finite j ω) n).map fun c : FanCaller (ST1.representative (p.finite j ω).2.1.1.1) => c.fresh).getD false = true) ∧
      (∀ᶠ j in atTop, ∀ c, mosaicCaller (p.finite j ω) n = some c → chartInterface (p.finite j ω) (p.scale j) h m (i, false, 0) = c.disk.boundary.zipIdx) ∧
      ∀ᶠ j in atTop, chartInterface (p.finite j ω) (p.scale j) h m (i, false, 1) = []) ∨
    (¬ (t = .start ∧ ∃ᶠ j in atTop, ((mosaicCaller (p.finite j ω) n).map fun c : FanCaller (ST1.representative (p.finite j ω).2.1.1.1) => c.fresh).getD false = true) ∧
      ∀ k < 2, Eats p ω h m n (sd k) t fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, false, k)) := by
  have e : ∀ (k : ℕ) (x : PalmSample) (P : ℝ) z, mosaicState x n (requestStep x P (mosaicRequests h) m n t) = some z → chartInterface x P h m (i, false, k) =
      ((if requestStep x P (mosaicRequests h) m n t = 0 ∧ ((mosaicCaller x n).map fun c : FanCaller (ST1.representative x.2.1.1.1) => c.fresh).getD false = true then [z.disk.boundary.zipIdx] else
        [(z.frame.active :: z.frame.left.reverse ++ [z.frame.target]).zipIdx, sideLabels z.frame .right])[k]?).getD [] := fun k x P z hz => by
    rw [interface_eq x P hi]
    change ((match mosaicState x n (requestStep x P (mosaicRequests h) m n t) with
      | some w => if requestStep x P (mosaicRequests h) m n t = 0 ∧ ((mosaicCaller x n).map fun c : FanCaller (ST1.representative x.2.1.1.1) => c.fresh).getD false = true then [w.disk.boundary.zipIdx] else
        [(w.frame.active :: w.frame.left.reverse ++ [w.frame.target]).zipIdx, sideLabels w.frame .right]
      | none => [])[k]?).getD [] = _
    rw [hz]
  obtain ⟨g, hg⟩ := fresh_fixed E.gen.env (named_of_occurs (occurs_of hi (by rintro ⟨_, _, h⟩; cases h)))
  have hv := E.gen.env.set.legal.at hi
  by_cases h0 : t = .start ∧ g
  · obtain ⟨rfl, h0⟩ := h0
    refine .inl ⟨rfl, hg.mono fun j hj => hj.2 h0, ?_, ?_⟩
    · filter_upwards [hl, hg] with j ⟨c, z, h1, h2, h3⟩ h4 c' h5
      cases h1.symm.trans h5
      obtain ⟨z', R, hd⟩ := rim_of h1 h2
      cases h3.symm.trans R.state
      rw [e 0 _ _ z h3, ite_eq_left ⟨rfl, h4.2 h0⟩, hd]; rfl
    · filter_upwards [hl, hg] with j ⟨c, z, h1, h2, h3⟩ h4
      rw [e 1 _ _ z h3, ite_eq_left ⟨rfl, h4.2 h0⟩]; rfl
  · refine .inr ⟨fun ⟨h1, h2⟩ => h0 ⟨h1, ?_⟩, fun k hk => ?_⟩
    · obtain ⟨j, h3, h4⟩ := (h2.and_eventually hg).exists; exact h4.1 h3
    have e1 : ∀ᶠ j in atTop, ∀ z, mosaicState (p.finite j ω) n (stp p ω h m n t j) = some z → chartInterface (p.finite j ω) (p.scale j) h m (i, false, k) =
        ([(z.frame.active :: z.frame.left.reverse ++ [z.frame.target]).zipIdx, sideLabels z.frame .right][k]?).getD [] := by
      filter_upwards [hv, hg] with j h1 h2 z h3
      rw [e k _ _ z h3, ite_eq_right]
      rintro ⟨h4, h5⟩
      refine h0 ⟨?_, h2.1 h5⟩
      by_contra h6
      have h7 : 0 < stp p ω h m n t j := h1.2.2.2.2 h6
      exact h7.ne' h4
    have nn : ∀ s j, 0 ≤ lw p ω h m n s t t j := fun s j => by rw [lw_len]; exact Int.natCast_nonneg _
    rcases k with - | - | k
    · refine ⟨fun _ => 0, .of_forall fun j => by have := nn (sd 0) j; dsimp only; omega, fun lo hi q => q.top.congr (.of_forall fun j => by ring), ?_⟩
      filter_upwards [e1] with j h1 z hz v b
      have : (z.frame.active :: z.frame.left.reverse ++ [z.frame.target]).zipIdx =
          sideLabels z.frame .left ++ [(z.frame.target, z.frame.left.length + 1)] := by
        rw [List.zipIdx_append]
        simp [sideLabels, SlotFrame.sideList]
      rw [h1 z hz]
      change (v, b) ∈ (z.frame.active :: z.frame.left.reverse ++ [z.frame.target]).zipIdx ↔ _
      rw [this, List.mem_append, List.mem_singleton, mem_sideLabels, Prod.mk.injEq]
      change _ ∨ (v = _ ∧ b = (z.frame.sideList .left).length + 1) ↔ _
      change _ ↔ _ ∨ (_ ∧ _ ≤ ((z.frame.sideList .left).length : ℤ) + 1 - b ∧ ((((z.frame.sideList .left).length : ℤ) + 1 - b = 0 ∧ _) ∨ ∃ k : ℕ, k + b = (z.frame.sideList .left).length ∧ (z.frame.sideList .left)[k]? = some v))
      constructor
      · rintro ((h2 | ⟨q, h2, h3⟩) | ⟨h2, h3⟩)
        · exact .inl (by tauto)
        · have := (List.getElem?_eq_some_iff.1 h3).1
          exact .inr ⟨by omega, by omega, .inr ⟨q, h2, h3⟩⟩
        · exact .inr ⟨by omega, by omega, .inl ⟨by omega, h2⟩⟩
      · rintro (h2 | ⟨-, -, ⟨h2, h3⟩ | h2⟩)
        · exact .inl (.inl (by tauto))
        · exact .inr ⟨h3, by omega⟩
        · exact .inl (.inr h2)
    · refine ⟨fun _ => 1, .of_forall fun j => by have := nn (sd (0+1)) j; dsimp only; omega, fun lo hi q => q.top.subc E.gen.scale (a := 1) (by omega), ?_⟩
      filter_upwards [e1] with j h1 z hz v b
      rw [h1 z hz]
      change (v, b) ∈ sideLabels z.frame .right ↔ _ ∨ (_ ∧ _ ≤ ((z.frame.sideList .right).length : ℤ) + 1 - b ∧ ((((z.frame.sideList .right).length : ℤ) + 1 - b = 0 ∧ _) ∨ ∃ k : ℕ, k + b = (z.frame.sideList .right).length ∧ (z.frame.sideList .right)[k]? = some v))
      rw [mem_sideLabels]
      constructor
      · rintro (h2 | ⟨q, h2, h3⟩)
        · exact .inl (by tauto)
        · have := (List.getElem?_eq_some_iff.1 h3).1
          exact .inr ⟨by omega, by omega, .inr ⟨q, h2, h3⟩⟩
      · rintro (h2 | ⟨-, h2, ⟨h3, -⟩ | h3⟩)
        · exact .inl (by tauto)
        · omega
        · exact .inr h3
    · omega

end CriticalFK.P2256
