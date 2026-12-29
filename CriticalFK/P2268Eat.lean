import CriticalFK.P2264Start
import CriticalFK.P2256Cuts
import CriticalFK.P1647Main

/-! P2268, part 2, the consumer. Near the slot 0 the two lists of a passage or of a terminal are the two sides of the first state (`sweep_alike`, `term_alike`): a passage eats a piece of each side, of the order of the scale (`eats`).
Both lists contain the active slot, with the number 0 (`sweep_zero`, `term_zero`). An untouched fresh terminal has one list, its rim (`term_lists`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2268
open I01 S08 S03 P799 P961 P965 P1645 P872 P865 P1514 P1647 P2181
open P2254 (Clear Wn lw lows_clear)
open P2264 (Tap Sl Alike SlotAt)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n : S12.Address} {h : ℕ} {S : ℕ → List (ℕ × ℕ)}

/-- The side which the list number k reads. -/
def sideOf (k : ℕ) : F14.Side := if k = 0 then .left else .right

theorem has_iff {S : List (ℕ × ℕ)} {v : ℕ} {d : ℕ} : Has S v d ↔ (v, d) ∈ S := by
  constructor
  · rintro ⟨e, h, h1⟩; obtain rfl : e = d := by omega
    exact h1
  · exact fun h => ⟨d, rfl, h⟩

/-- Common slots of S with a list which is a side near the active slot. -/
theorem slot_sl {j : ℕ} {T : List (ℕ × ℕ)} {t : MosaicTime} {s : F14.Side} {z} (hz : mosaicState (p.finite j ω) n (stp p ω h m n t j) = some z) {c : ℕ} (d : ℤ)
    (hT : ∀ v, (v, c) ∈ T ↔ (v, c) ∈ sideLabels z.frame s) :
    SlotAt p ω h m S n t s j c d ↔ ∃ a b : ℕ, (a : ℤ) = d ∧ (b : ℤ) = c ∧ Hit (S j) T a b := by
  unfold SlotAt
  rw [AtS.iff hz]
  constructor
  · rintro (⟨h0, e, he, h1⟩ | ⟨h0, q, v, e, h1, h2, h3, h4⟩)
    · have h0 : c = 0 := by omega
      subst h0
      exact ⟨e, 0, he, rfl, _, h1, (hT _).2 (mem_sideLabels.2 (.inl ⟨rfl, rfl⟩))⟩
    · exact ⟨e, c, h2, rfl, v, h4, (hT _).2 (mem_sideLabels.2 (.inr ⟨q, by omega, h3⟩))⟩
  · rintro ⟨a, b, rfl, h1, v, h2, h3⟩
    obtain rfl : b = c := by omega
    rcases mem_sideLabels.1 ((hT _).1 h3) with ⟨rfl, rfl⟩ | ⟨q, h4, h5⟩
    · exact .inl ⟨rfl, a, rfl, h2⟩
    · have : q < (z.frame.sideList s).length := (List.getElem?_eq_some_iff.1 h5).1
      rcases Nat.eq_zero_or_pos b with rfl | hb
      · omega
      · exact .inr ⟨by exact_mod_cast hb, q, v, a, by omega, rfl, h5, h2⟩

/-- **A passage eats a piece of each side.** -/
theorem eats (E : P2256.Gem p ω h m) (hn : Here p ω n) {t u : MosaicTime} (ht : IsCut h n t) (hu : IsCut h n u) (h0 : P2256.Early t) (hlt : ∀ᶠ j in atTop, stp p ω h m n t j < stp p ω h m n u j) (s : F14.Side) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in atTop, δ * p.scale j ≤ ((lw p ω h m n s t t j - lw p ω h m n s t u j : ℤ) : ℝ) := by
  have W : Wn p ω h m n t u := ⟨ht, hu, hlt.mono fun j h => h.le⟩
  refine ((lows_clear (s := s) E.gen hn (.one ht) W).len E.gen.scale).resolve_left fun h1 => ?_
  obtain ⟨j, a, b, c⟩ := (h1.and ((P2256.first_ne E hn ht hu h0 hlt s).and hlt)).exists
  have : low (p.finite j ω) n (stp p ω h m n t j) (stp p ω h m n u j) s ≤ sideLen (p.finite j ω) n (stp p ω h m n t j) s := low_le le_rfl c.le s
  have k1 : lw p ω h m n s t u j ≤ lw p ω h m n s t t j := by rw [P2264.lw_len, P2264.lw_low]; exact_mod_cast this
  omega

/-- The lists of a passage. -/
theorem sweep_lists (E : Env p ω h m) {i : ℕ} {t u : MosaicTime} (hi : (mosaicRequests h)[i]? = some (.sweep n t u)) {k : ℕ} (hk : k < 2) :
    ∀ᶠ j in atTop, ∃ c z w, mosaicCaller (p.finite j ω) n = some c ∧ 0 < (mosaicTrace (p.finite j ω) n).length ∧
      mosaicState (p.finite j ω) n (stp p ω h m n t j) = some z ∧ mosaicState (p.finite j ω) n (stp p ω h m n u j) = some w ∧ stp p ω h m n t j < stp p ω h m n u j ∧
      chartInterface (p.finite j ω) (p.scale j) h m (i, false, k) = (sideLabels z.frame (sideOf k)).filter fun a => a.1 ∉ w.disk.boundary := by
  have e : ∀ (x : PalmSample) (P : ℝ) z w, mosaicState x n (requestStep x P (mosaicRequests h) m n t) = some z → mosaicState x n (requestStep x P (mosaicRequests h) m n u) = some w →
      chartInterface x P h m (i, false, k) = ((z.freshSides w.disk.boundary)[k]?).getD [] := fun x P z w hz hw => by
    rw [interface_eq x P hi]
    change ((match mosaicState x n (requestStep x P (mosaicRequests h) m n t), mosaicState x n (requestStep x P (mosaicRequests h) m n u) with
      | some z, some w => z.freshSides w.disk.boundary
      | _, _ => [])[k]?).getD [] = _
    rw [hz, hw]
  filter_upwards [sweep_states E hi] with j ⟨c, z, w, h1, h2, h3, h4, h5⟩
  refine ⟨c, z, w, h1, h2, h3, h4, h5, ?_⟩
  rw [e _ _ z w h3 h4]
  interval_cases k <;> rfl

theorem sweep_alike (E : P2256.Gem p ω h m) {i : ℕ} {t u : MosaicTime} (hi : (mosaicRequests h)[i]? = some (.sweep n t u)) (h0 : P2256.Early t) {k : ℕ} (hk : k < 2) :
    Alike p.scale (SlotAt p ω h m S n t (sideOf k)) (Sl S fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, false, k)) := by
  have hm := List.mem_of_getElem? hi
  have G := sweep_lists E.gen.env hi hk
  obtain ⟨δ, h1, h2⟩ := eats E (G.mono fun j ⟨c, _, _, h, _⟩ => ⟨c, h⟩) (.sweep_first hm) (.sweep_last hm) h0 (G.mono fun j ⟨_, _, _, _, _, _, _, h, _⟩ => h) (sideOf k)
  refine ⟨δ / 2, half_pos h1, ?_⟩
  filter_upwards [G, h2, E.gen.scale.eventually_gt_atTop 0] with j ⟨c, z, w, k1, k2, k3, k4, k5, k6⟩ k7 k8 b d hb hb'
  obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le hb
  refine slot_sl k3 d fun v => ?_
  dsimp only
  rw [k6, List.mem_filter, decide_eq_true_iff, and_iff_left_iff_imp]
  intro hv
  rcases mem_sideLabels.1 hv with ⟨-, rfl⟩ | ⟨q, h4, h5⟩
  · exact active_gone k1 k5 k3 k4
  · rw [kept k1 k2 k5 k3 k4 h5]
    have k9 : ((b : ℤ) : ℝ) < ((lw p ω h m n (sideOf k) t t j - lw p ω h m n (sideOf k) t u j : ℤ) : ℝ) := by
      have : 0 < δ * p.scale j := mul_pos h1 k8
      linarith
    have k9 : (b : ℤ) < lw p ω h m n (sideOf k) t t j - lw p ω h m n (sideOf k) t u j := by exact_mod_cast k9
    rw [P2264.lw_len, sideLen_eq k3, P2264.lw_low] at k9
    have hle : low (p.finite j ω) n (stp p ω h m n t j) (stp p ω h m n u j) (sideOf k) < q := by omega
    rintro (h7 | ⟨h7, rfl⟩)
    · omega
    · obtain ⟨r, hr⟩ : ∃ r, stp p ω h m n u j = r + 1 := ⟨stp p ω h m n u j - 1, by omega⟩
      have e1 := top_low k1 k2 (k := r) (by omega) k3 (hr ▸ k4) h7
      rw [hr, low_succ (by omega), sideLen_eq (hr ▸ k4)] at hle
      omega

/-- The number 0 in a list of a passage is the active slot. -/
theorem sweep_zero (E : Env p ω h m) {i : ℕ} {t u : MosaicTime} (hi : (mosaicRequests h)[i]? = some (.sweep n t u)) {k k' : ℕ} (hk : k < 2) (hk' : k' < 2) :
    ∀ᶠ j in atTop, ∀ d, Hit (S j) (chartInterface (p.finite j ω) (p.scale j) h m (i, false, k)) d 0 → Hit (S j) (chartInterface (p.finite j ω) (p.scale j) h m (i, false, k')) d 0 := by
  filter_upwards [sweep_lists E hi hk, sweep_lists E hi hk'] with j ⟨c, z, w, _, _, h3, h4, _, h6⟩ ⟨c', z', w', _, _, h3', h4', _, h6'⟩ d ⟨v, h7, h8⟩
  cases h3.symm.trans h3'; cases h4.symm.trans h4'
  refine ⟨v, h7, ?_⟩
  rw [h6, List.mem_filter, mem_sideLabels] at h8
  rw [h6', List.mem_filter, mem_sideLabels]
  refine ⟨.inl ?_, h8.2⟩
  rcases h8.1 with h | ⟨q, h9, h10⟩
  · exact h
  · have := (List.getElem?_eq_some_iff.1 h10).1; omega

/-- The lists of a terminal which is not an untouched fresh one; and of such a one. -/
theorem term_lists (E : Env p ω h m) {i : ℕ} {t : MosaicTime} (hi : (mosaicRequests h)[i]? = some (.terminal n t)) (hl : Live p ω h m n t) :
    (∀ᶠ j in atTop, ∃ c z, mosaicCaller (p.finite j ω) n = some c ∧ 0 < (mosaicTrace (p.finite j ω) n).length ∧ mosaicState (p.finite j ω) n (stp p ω h m n t j) = some z ∧ ∀ k < 2,
      chartInterface (p.finite j ω) (p.scale j) h m (i, false, k) = sideLabels z.frame (sideOf k) ++ if k = 0 then [(z.frame.target, z.frame.left.length + 1)] else []) ∨
    (t = .start ∧ (∀ᶠ j in atTop, ∃ c, mosaicCaller (p.finite j ω) n = some c ∧ c.fresh = true) ∧
      ∀ᶠ j in atTop, chartInterface (p.finite j ω) (p.scale j) h m (i, false, 0) = (P1648.rimB (p.finite j ω) n).zipIdx ∧ chartInterface (p.finite j ω) (p.scale j) h m (i, false, 1) = []) := by
  have e : ∀ (x : PalmSample) (P : ℝ) z k, mosaicState x n (requestStep x P (mosaicRequests h) m n t) = some z → chartInterface x P h m (i, false, k) =
      ((if requestStep x P (mosaicRequests h) m n t = 0 ∧ ((mosaicCaller x n).map fun c : FanCaller (ST1.representative x.2.1.1.1) => c.fresh).getD false = true then [z.disk.boundary.zipIdx] else
        [(z.frame.active :: z.frame.left.reverse ++ [z.frame.target]).zipIdx, sideLabels z.frame .right])[k]?).getD [] := fun x P z k hz => by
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
    refine .inr ⟨rfl, ?_, ?_⟩
    · filter_upwards [hl, hg] with j ⟨c, z, h1, h2, h3⟩ h4
      have h5 := h4.2 h0
      change ((mosaicCaller (p.finite j ω) n).map (·.fresh)).getD false = true at h5
      rw [h1] at h5
      exact ⟨c, h1, h5⟩
    · filter_upwards [hl, hg] with j ⟨c, z, h1, h2, h3⟩ h4
      obtain ⟨z', R, k6⟩ := rim_of h1 h2
      cases h3.symm.trans R.state
      rw [e _ _ z 0 h3, e _ _ z 1 h3, ite_eq_left ⟨rfl, h4.2 h0⟩, P1648.rimB_eq h1, ← k6]
      exact ⟨rfl, rfl⟩
  · left
    filter_upwards [hv, hg, hl] with j h1 h2 ⟨c, z, h3, h4, h5⟩
    refine ⟨c, z, h3, h4, h5, fun k hk => ?_⟩
    rw [e _ _ z k h5, ite_eq_right]
    · interval_cases k
      · change (z.frame.active :: z.frame.left.reverse ++ [z.frame.target]).zipIdx = _
        rw [List.zipIdx_append]
        simp [sideLabels, SlotFrame.sideList, sideOf]
      · simp [sideOf]
    · rintro ⟨h6, h7⟩
      refine h0 ⟨?_, h2.1 h7⟩
      by_contra h8
      have h9 : 0 < stp p ω h m n t j := h1.2.2.2.2 h8
      exact h9.ne' h6

theorem term_alike (Z : P2254.Gen p ω h m) {i : ℕ} {t : MosaicTime} (hi : (mosaicRequests h)[i]? = some (.terminal n t)) 
    (H : ∀ᶠ j in atTop, ∃ c z, mosaicCaller (p.finite j ω) n = some c ∧ 0 < (mosaicTrace (p.finite j ω) n).length ∧ mosaicState (p.finite j ω) n (stp p ω h m n t j) = some z ∧ ∀ k < 2,
      chartInterface (p.finite j ω) (p.scale j) h m (i, false, k) = sideLabels z.frame (sideOf k) ++ if k = 0 then [(z.frame.target, z.frame.left.length + 1)] else []) {k : ℕ} (hk : k < 2) :
    Alike p.scale (SlotAt p ω h m S n t (sideOf k)) (Sl S fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, false, k)) := by
  have hn : Here p ω n := H.mono fun j ⟨c, _, h, _⟩ => ⟨c, h⟩
  obtain ⟨l, hl, hlim⟩ := Z.pos n .left _ _ hn (.one (.stop (List.mem_of_getElem? hi)))
  refine ⟨l / 4, by positivity, ?_⟩
  filter_upwards [H, P2264.above Z.scale hl hlim 0] with j ⟨c, z, k1, k2, k3, k4⟩ k5 b d hb hb'
  obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le hb
  have k6 := k5 b hb'
  rw [P2264.lw_len, sideLen_eq k3] at k6
  change (b : ℤ) + 0 < (z.frame.left.length : ℤ) at k6
  refine slot_sl k3 d fun v => ?_
  dsimp only
  rw [k4 k hk, List.mem_append, or_iff_left]
  split_ifs
  · rw [List.mem_singleton, Prod.mk.injEq]; omega
  · simp

theorem term_zero {i : ℕ} {t : MosaicTime}
    (H : ∀ᶠ j in atTop, ∃ c z, mosaicCaller (p.finite j ω) n = some c ∧ 0 < (mosaicTrace (p.finite j ω) n).length ∧ mosaicState (p.finite j ω) n (stp p ω h m n t j) = some z ∧ ∀ k < 2,
      chartInterface (p.finite j ω) (p.scale j) h m (i, false, k) = sideLabels z.frame (sideOf k) ++ if k = 0 then [(z.frame.target, z.frame.left.length + 1)] else []) {k k' : ℕ} (hk : k < 2) (hk' : k' < 2) :
    ∀ᶠ j in atTop, ∀ d, Hit (S j) (chartInterface (p.finite j ω) (p.scale j) h m (i, false, k)) d 0 → Hit (S j) (chartInterface (p.finite j ω) (p.scale j) h m (i, false, k')) d 0 := by
  filter_upwards [H] with j ⟨c, z, k1, k2, k3, k4⟩ d ⟨v, h7, h8⟩
  refine ⟨v, h7, ?_⟩
  rw [k4 k hk, List.mem_append, mem_sideLabels] at h8
  rw [k4 k' hk', List.mem_append, mem_sideLabels]
  refine .inl (.inl ?_)
  rcases h8 with (h | ⟨q, h9, h10⟩) | h
  · exact h
  · have := (List.getElem?_eq_some_iff.1 h10).1; omega
  · split_ifs at h <;> simp at h

end CriticalFK.P2268
#print axioms CriticalFK.P2268.term_lists
