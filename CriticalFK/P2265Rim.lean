import CriticalFK.P2265Generic
import CriticalFK.P2265Lay
import CriticalFK.P1647Chain

/-! P2265, part 3, along the sequence of samples. `RL S n`: the numbers which S gives to the rim of the caller n are known up to the sign, one more turn, and finitely many offsets which were fixed before n began.
`Look S n t`: at the cut t each list of a side (with target and active slot) is `Nice`, with a bound w of the order of the scale. `Cuts S n t`: the slots of the sides at t, with offsets which pass to a child. Steps: `RL.look`, `RL.cuts`, `rim_child`; the same from labels which stand on one side only (`Side1`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2265
open I01 S08 P799 P961 P965 P1153 P1374 P1645 P872 P1647 P1680 P2254

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n n' : S12.Address} {h : ℕ} {S : ℕ → List (ℕ × ℕ)}

/-- The offsets at the size j. -/
def off (O : List (ℕ → ℤ)) (j : ℕ) (o : ℤ) : Prop := ∃ f ∈ O, o = f j

/-- Every number stands once. -/
def Once (S : ℕ → List (ℕ × ℕ)) : Prop := ∀ᶠ j in atTop, ∀ v d d', (v, d) ∈ S j → (v, d') ∈ S j → d = d'

structure RL (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (S : ℕ → List (ℕ × ℕ)) (n : S12.Address) : Prop where
  live : ∀ᶠ j in atTop, ∃ c, mosaicCaller (p.finite j ω) n = some c ∧ 0 < (mosaicTrace (p.finite j ω) n).length ∧ OldBoundary (Lb (S j)) c.disk
  lay : ∃ (O : List (ℕ → ℤ)) (w : ℕ → ℤ), Big p.scale w ∧ (∀ o ∈ O, Up p ω h m n o) ∧ (∀ o ∈ O, ∀ e : ℤ, (e = 1 ∨ e = -1) → ¬ Fixed fun j => o j + e * rimLen (p.finite j ω) n) ∧
    ∀ᶠ j in atTop, ∀ c z, mosaicCaller (p.finite j ω) n = some c → Rim (p.finite j ω) n c.disk.boundary z → Turn (p.finite j ω) n (off O j) (w j) (At0 z.frame (S j))

def Look (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (S : ℕ → List (ℕ × ℕ)) (n : S12.Address) (t : MosaicTime) : Prop :=
  ∃ w, Big p.scale w ∧ ∀ᶠ j in atTop, ∀ z, mosaicState (p.finite j ω) n (stp p ω h m n t j) = some z → ∀ s, Nice (fun _ => True) (w j) (Lst z.frame s (S j))

structure Cuts (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (S : ℕ → List (ℕ × ℕ)) (n : S12.Address) (t : MosaicTime) : Prop where
  old : ∀ᶠ j in atTop, AtS p ω h m n t j fun z => OldBoundary (Lb (S j)) z.disk
  lay : ∃ (O : List (ℕ → ℤ)) (w : ℕ → ℤ), Big p.scale w ∧ (∀ o ∈ O, K0 p ω h m n o) ∧
    (∀ o ∈ O, ∀ n', Parent p ω h m n n' → ∀ e : ℤ, (e = 1 ∨ e = -1) → ¬ Fixed fun j => o j + e * rimLen (p.finite j ω) n') ∧
    ∀ᶠ j in atTop, ∀ z, mosaicState (p.finite j ω) n (stp p ω h m n t j) = some z → ∀ s, Nice (off O j) (w j) (Slot z.frame s (S j))

theorem RL.here (A : RL p ω h m S n) : Here p ω n := A.live.mono fun _ ⟨c, h, _⟩ => ⟨c, h⟩

variable (E : Gen p ω h m)
include E

/-- The length of a rim alone. -/
theorem rim_far (hn : Here p ω n) {e : ℤ} (he : e = 1 ∨ e = -1) : ¬ Fixed fun j => (0 : ℤ) + e * rimLen (p.finite j ω) n := by
  intro h0
  obtain ⟨l, hl, hlim⟩ := rim_limit E.site.ready hn
  have h1 := tendsto_nhds_unique ((hlim.const_mul (e : ℝ)).congr fun j => by push_cast; ring) (fixed_limit E.scale h0)
  rcases he with rfl | rfl <;> push_cast at h1 <;> linarith

/-- **No label at all.** -/
theorem RL.none (hl : ∀ᶠ j in atTop, ∃ c, mosaicCaller (p.finite j ω) n = some c ∧ 0 < (mosaicTrace (p.finite j ω) n).length ∧
    ∀ d ∈ range c.disk.dart, sideNumber d ∉ Lb (S j)) : RL p ω h m S n := by
  obtain ⟨w, hw⟩ := Big.one (P := p.scale)
  have hn : Here p ω n := hl.mono fun j ⟨c, h1, _⟩ => ⟨c, h1⟩
  refine ⟨hl.mono fun j ⟨c, h1, h2, h3⟩ => ⟨c, h1, h2, fun a ha => (h3 _ ⟨a, rfl⟩ ha).elim⟩, [fun _ => 0], w, hw, ?_, ?_, ?_⟩
  · simp only [List.mem_singleton, forall_eq]; exact .inl ⟨0, .of_forall fun _ => rfl⟩
  · simp only [List.mem_singleton, forall_eq]; exact fun e he => rim_far E hn he
  · filter_upwards [hl] with j ⟨c, h1, h2, h3⟩ c' z hc' R
    cases h1.symm.trans hc'
    refine ⟨1, .inl rfl, fun X d X' d' a => ?_⟩
    obtain ⟨q, i, ⟨p', v, e, -, -, h5, h6⟩, -⟩ := at0_rim R a
    obtain ⟨d', h7, h8⟩ := slot_of (List.mem_of_getElem? h5)
    exact (h3 d' h7 (h8 ▸ List.mem_map.2 ⟨_, h6, rfl⟩)).elim

/-- **At a jump.** -/
theorem RL.cuts (A : RL p ω h m S n) {t : MosaicTime} (hl : Live p ω h m n t) : Cuts p ω h m S n t := by
  have hn := A.here
  obtain ⟨O, w, hw, up, far, ev⟩ := A.lay
  have hP := E.scale
  -- the bounds
  obtain ⟨w₁, hw₁, b₁⟩ := Big.all hP [F14.Side.left, .right] (Y := fun s => lw p ω h m n s .start .start) fun s _ => low_big E hn (.one .start)
  obtain ⟨w₂, hw₂, b₂⟩ := Big.all hP (O.product [(1 : ℤ), -1]) (Y := fun q j => |q.1 j + q.2 * rimLen (p.finite j ω) n|) fun q hq => by
    obtain ⟨h1, h2⟩ := List.pair_mem_product.1 hq
    exact .of_tame hP (E.tame n _ (((up _ h1).here).add ((rim_here E hn).zsmul q.2))) (far _ h1 _ (by simpa using h2))
  refine ⟨?_, O.flatMap fun o => [(0 : ℤ), 1, -1].map fun e j => o j + e * rimLen (p.finite j ω) n, fun j => min (w j) (min (w₁ j) (w₂ j)), hw.min hP (hw₁.min hP hw₂), ?_, ?_, ?_⟩
  · filter_upwards [A.live, hl] with j ⟨c, h1, h2, h3⟩ ⟨c', z, h1', _, h4⟩
    exact ⟨z, h4, old_state h1 (Nat.zero_le _) (P874.requestState_zero h1) h4 h3⟩
  · intro o ho
    obtain ⟨o', h1, h2⟩ := List.mem_flatMap.1 ho
    obtain ⟨e, -, rfl⟩ := List.mem_map.1 h2
    exact ((up _ h1).here).add ((rim_here E hn).zsmul e)
  · intro o ho n' H e he
    obtain ⟨o', h1, h2⟩ := List.mem_flatMap.1 ho
    obtain ⟨e₁, -, rfl⟩ := List.mem_map.1 h2
    exact far_rim E H (up _ h1) e₁ (by rcases he with rfl | rfl <;> decide)
  · filter_upwards [A.live, ev, b₁, b₂] with j ⟨c, h1, h2, h3⟩ h4 k1 k2 z hz s
    obtain ⟨z₀, R, h5⟩ := rim_of h1 h2
    have T := h4 c z₀ h1 R
    have m1 : min (w j) (min (w₁ j) (w₂ j)) ≤ w j := min_le_left _ _
    have m2 : min (w j) (min (w₁ j) (w₂ j)) ≤ w₁ j := (min_le_right _ _).trans (min_le_left _ _)
    have m3 : min (w j) (min (w₁ j) (w₂ j)) ≤ w₂ j := (min_le_right _ _).trans (min_le_right _ _)
    have T' : Turn (p.finite j ω) n (off O j) (min (w j) (min (w₁ j) (w₂ j))) (At0 z₀.frame (S j)) := by
      obtain ⟨τ, t, T⟩ := T
      refine ⟨τ, t, fun X d X' d' a b hX => ?_⟩
      obtain ⟨o, e, k1, k2, k3, k4⟩ := T X d X' d' a b hX
      exact ⟨o, e, k1, k2, k3, k4.imp id fun h => ⟨m1.trans h.1, m1.trans h.2⟩⟩
    refine (side_nice h1 h2 R (by rw [h5]; exact h3) hz T' (fun s => m2.trans ?_) (fun o ⟨f, f1, f2⟩ e he => m3.trans ?_) s).mono ?_ le_rfl fun _ _ h => h
    · have := k1 s (by cases s <;> simp)
      simpa only [lw, start_side] using this
    · rw [f2]; exact k2 (f, e) (List.pair_mem_product.2 ⟨f1, by simpa using he⟩)
    · rintro o ⟨o', e, ⟨f, f1, rfl⟩, he, rfl⟩
      exact ⟨_, List.mem_flatMap.2 ⟨f, f1, List.mem_map.2 ⟨e, by simpa using he, rfl⟩⟩, rfl⟩

/-- **What a consumer reads.** -/
theorem RL.look (A : RL p ω h m S n) (one : Once S) {t : MosaicTime} (ht : IsCut h n t) : Look p ω h m S n t := by
  have hn := A.here
  obtain ⟨O, w, hw, up, far, ev⟩ := A.lay
  have hP := E.scale
  have Wt : Wn p ω h m n t t := .one ht
  obtain ⟨w₁, hw₁, b₁⟩ := Big.all hP [F14.Side.left, .right] (Y := fun s => lw p ω h m n s .start .start) fun s _ => low_big E hn (.one .start)
  obtain ⟨w₂, hw₂, b₂⟩ := Big.all hP (O.product [(1 : ℤ), -1]) (Y := fun q j => |q.1 j + q.2 * rimLen (p.finite j ω) n|) fun q hq => by
    obtain ⟨h1, h2⟩ := List.pair_mem_product.1 hq
    exact .of_tame hP (E.tame n _ (((up _ h1).here).add ((rim_here E hn).zsmul q.2))) (far _ h1 _ (by simpa using h2))
  -- a strict new minimum of the side s
  have side : ∀ s : F14.Side, ∃ w, Big p.scale w ∧ ∀ᶠ j in atTop, OldTop (p.finite j ω) (p.scale j) h m n .start t s → w j ≤ lw p ω h m n s t t j ∧ w j ≤ lw p ω h m n s .start .start j - lw p ω h m n s t t j ∧
      ∀ o ∈ O, ∀ e σ : ℤ, (e = 0 ∨ e = 1 ∨ e = -1) → (σ = 1 ∨ σ = -1) → w j ≤ |o j + e * rimLen (p.finite j ω) n + σ * (lw p ω h m n .left t t j + lw p ω h m n .right t t j + 2)| := by
    intro s
    obtain ⟨g, hg⟩ := E.env.tops n .start t s .start ht
    by_cases h0 : g
    · have hs : ∀ᶠ j in atTop, lw p ω h m n s t t j < lw p ω h m n s .start .start j := by
        filter_upwards [hg] with j hj
        obtain ⟨z, y, h1, h2, h3⟩ := hj.symm ▸ h0
        have h4 := (List.getElem?_eq_some_iff.1 h3).1
        simp only [lw, start_side]
        simp only [lowAt, low_self]
        rw [sideLen_eq h2, sideLen_eq (show mosaicState (p.finite j ω) n 0 = some z from h1)]
        exact_mod_cast h4
      obtain ⟨w₃, hw₃, b₃⟩ := Big.all hP (O.product ([(0 : ℤ), 1, -1].product [(1 : ℤ), -1]))
        (Y := fun q j => |q.1 j + q.2.1 * rimLen (p.finite j ω) n + q.2.2 * (lw p ω h m n .left t t j + lw p ω h m n .right t t j + 2)|) fun q hq => by
          obtain ⟨h1, h2⟩ := List.pair_mem_product.1 hq
          obtain ⟨h2, h3⟩ := List.pair_mem_product.1 h2
          have h3 : q.2.2 = 1 ∨ q.2.2 = -1 := by simpa using h3
          refine .of_tame hP (E.tame n _ ((((up _ h1).here).add ((rim_here E hn).zsmul q.2.1)).add ((((Seen.low ht ht).add (.low ht ht)).addc 2).zsmul q.2.2))) (far_act E hn (up _ h1) q.2.1 ?_ ht s hs)
          rcases h3 with h | h <;> rw [h] <;> decide
      refine ⟨_, (low_big E hn Wt (s := s)).min hP ((drop_big E hn ht s hs).min hP hw₃), ?_⟩
      filter_upwards [b₃] with j b₃ _
      refine ⟨min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _), fun o ho e σ he hσ => ((min_le_right _ _).trans (min_le_right _ _)).trans ?_⟩
      exact b₃ (o, e, σ) (List.pair_mem_product.2 ⟨ho, List.pair_mem_product.2 ⟨by simpa using he, by simpa using hσ⟩⟩)
    · obtain ⟨w, hw⟩ := Big.one (P := p.scale)
      exact ⟨w, hw, hg.mono fun j hj h => (h0 (hj ▸ h)).elim⟩
  obtain ⟨wl, hwl, bl⟩ := side .left
  obtain ⟨wr, hwr, br⟩ := side .right
  refine ⟨fun j => min (w j) (min (min (w₁ j) (w₂ j)) (min (wl j) (wr j))), hw.min hP ((hw₁.min hP hw₂).min hP (hwl.min hP hwr)), ?_⟩
  filter_upwards [A.live, ev, b₁, b₂, bl, br, one] with j ⟨c, h1, h2, h3⟩ h4 k1 k2 k3 k4 one z hz s
  obtain ⟨z₀, R, h5⟩ := rim_of h1 h2
  obtain ⟨W, hW⟩ : ∃ W, W = min (w j) (min (min (w₁ j) (w₂ j)) (min (wl j) (wr j))) := ⟨_, rfl⟩
  rw [← hW]
  have m1 : W ≤ w j ∧ W ≤ w₁ j ∧ W ≤ w₂ j ∧ W ≤ wl j ∧ W ≤ wr j := by omega
  have T' : Turn (p.finite j ω) n (off O j) W (At0 z₀.frame (S j)) := by
    obtain ⟨τ, t, T⟩ := h4 c z₀ h1 R
    refine ⟨τ, t, fun X d X' d' a b hX => ?_⟩
    obtain ⟨o, e, k1, k2, k3, k4⟩ := T X d X' d' a b hX
    exact ⟨o, e, k1, k2, k3, k4.imp id fun h => ⟨m1.1.trans h.1, m1.1.trans h.2⟩⟩
  refine lst_nice h1 h2 R (by rw [h5]; exact h3) hz T' one (fun s => m1.2.1.trans ?_) (fun o ⟨f, f1, f2⟩ e he => m1.2.2.1.trans ?_) (fun _ s hs => ?_) s
  · have := k1 s (by cases s <;> simp)
    simpa only [lw, start_side] using this
  · rw [f2]; exact k2 (f, e) (List.pair_mem_product.2 ⟨f1, by simpa using he⟩)
  · have top : OldTop (p.finite j ω) (p.scale j) h m n .start t s := ⟨z₀, z, R.state, hz, hs⟩
    simp only [start_side] at k3 k4
    simp only [lw, lowAt, low_self] at k3 k4
    cases s with
    | left =>
      obtain ⟨a1, a2, a3⟩ := k3 top
      exact ⟨m1.2.2.2.1.trans a1, m1.2.2.2.1.trans a2, fun o ⟨f, f1, f2⟩ e σ he hσ => m1.2.2.2.1.trans (by rw [f2]; exact a3 f f1 e σ he hσ)⟩
    | right =>
      obtain ⟨a1, a2, a3⟩ := k4 top
      exact ⟨m1.2.2.2.2.trans a1, m1.2.2.2.2.trans a2, fun o ⟨f, f1, f2⟩ e σ he hσ => m1.2.2.2.2.trans (by rw [f2]; exact a3 f f1 e σ he hσ)⟩

end CriticalFK.P2265
