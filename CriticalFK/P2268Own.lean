import CriticalFK.P2268Eat
import CriticalFK.P2264Start

/-! P2268, part 3, the labels S of a passage (n, t, u, s0) on its own caller n. `Front`: the active slot carries no label of S, or the labels of S near it on one side are none or a run which contains it.
It holds at every later cut (`own_front`); the rim of a child of n which is born at the end of the passage or later is `P2264.RimC` (`P2268Child.kid_of`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2268
open I01 S08 S03 P799 P961 P965 P1645 P872 P865 P1514 P1647 P1648 P1680 P2264
open P2254 (Clear Wn lw lows_clear)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n n' : S12.Address} {h : ℕ} {S : ℕ → List (ℕ × ℕ)}

/-- The active slot is new, or it lies in a run of labels of S on one side. -/
def Front (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (S : ℕ → List (ℕ × ℕ)) (n : S12.Address) (t : MosaicTime) : Prop :=
  (∀ᶠ j in atTop, ∀ d, ¬ AtS p ω h m n t j fun z => Has (S j) z.frame.active d) ∨ ∃ s, Tap p.scale (SlotAt p ω h m S n t s)

/-- `Front` depends on the time only. -/
theorem Front.congr {t t' : MosaicTime} (H : Front p ω h m S n t) (e : ∀ᶠ j in atTop, stp p ω h m n t j = stp p ω h m n t' j) (hP : Tendsto p.scale atTop atTop) : Front p ω h m S n t' := by
  rcases H with H | ⟨s, H⟩
  · exact .inl (by filter_upwards [H, e] with j a b d; unfold AtS; rw [← b]; exact a d)
  · exact .inr ⟨s, H.congr hP ⟨1, one_pos, e.mono fun j hj c d _ _ => by unfold SlotAt AtS; rw [hj]⟩⟩

section own
variable (Z : Sure p ω h m) {i0 : ℕ} {t u : MosaicTime} (hi : (mosaicRequests h)[i0]? = some (.sweep n t u)) (s0 : F14.Side)
include Z hi

/-- Labels of the passage on a side at a later cut, by heights. -/
theorem own_rel {b : MosaicTime} (hl : Live p ω h m n b) (hle : ∀ᶠ j in atTop, stp p ω h m n u j ≤ stp p ω h m n b j) (s : F14.Side) : ∀ᶠ j in atTop, ∀ k d : ℤ,
    AtS p ω h m n b j (fun z => Rel (z.frame.sideList s) (newLabels (p.finite j ω) (p.scale j) h m n t u s0) k d) ↔
      s = s0 ∧ lw p ω h m n s t u j ≤ k ∧ k < lw p ω h m n s u b j ∧ d = lw p ω h m n s u u j + -1 * k := by
  filter_upwards [sweep_states Z.gen.env hi, hl, hle] with j ⟨c, z, w, h1, h2, h3, h4, h5⟩ ⟨_, y, _, _, h6⟩ h7 k d
  obtain ⟨a1, a2, -⟩ := sweep_side h1 h2 h5.le h3 h4 s0 (S := newLabels (p.finite j ω) (p.scale j) h m n t u s0) (newLabels_eq h3 h4)
  rw [AtS.iff h6, side_later h1 h2 h7 h4 h6 a1, a2, lw_len, lw_low, lw_low]
  have h8 := low_le (x := p.finite j ω) (n := n) (le_refl (stp p ω h m n u j)) h7 s
  constructor
  · rintro ⟨⟨rfl, k1, k2, k3⟩, k4⟩; exact ⟨rfl, k1, k4, k3⟩
  · rintro ⟨rfl, k1, k4, k3⟩; exact ⟨⟨rfl, k1, by omega, k3⟩, k4⟩

theorem own_here : Here p ω n := (sweep_states Z.gen.env hi).mono fun _ ⟨c, _, _, h, _⟩ => ⟨c, h⟩

theorem own_wn : Wn p ω h m n t u := by
  have hm := List.mem_of_getElem? hi
  exact ⟨.sweep_first hm, .sweep_last hm, (sweep_states Z.gen.env hi).mono fun j ⟨_, _, _, _, _, _, _, h⟩ => h.le⟩

/-- **Near a landing**, on the side just before the jump. -/
theorem own_land {i : ℕ} {r : MosaicRequest} (hi' : (mosaicRequests h)[i]? = some r) (ha : r.address = n) (hj : r.isJump = true) (hle : ∀ᶠ j in atTop, stp p ω h m n u j ≤ stp p ω h m n (.beforeJump i) j) {s : F14.Side}
    (hs : ∀ᶠ j in atTop, lw p ω h m n s (.afterJump i) (.afterJump i) j < lw p ω h m n s (.beforeJump i) (.beforeJump i) j) (c : ℤ) {ρ : ℤ} (hρ : ρ = 1 ∨ ρ = -1) :
    Tap p.scale fun j k d => AtS p ω h m n (.beforeJump i) j fun z => Rel (z.frame.sideList s) (newLabels (p.finite j ω) (p.scale j) h m n t u s0) (lw p ω h m n s (.afterJump i) (.afterJump i) j + c + ρ * k) d := by
  have hP := Z.gen.scale
  have hb : IsCut h n (.beforeJump i) := .before hi' ha hj
  have hc : IsCut h n (.afterJump i) := .after hi' ha hj
  have hn := own_here Z hi
  have W := own_wn Z hi
  have W' : Wn p ω h m n u (.beforeJump i) := ⟨W.lst, hb, hle⟩
  have O := own_rel Z hi s0 (jump_live Z.gen.env hi' ha hj) hle s
  by_cases h0 : s = s0
  swap
  · exact ⟨1, one_pos, .inl (O.mono fun j a k d _ _ h1 => h0 ((a _ _).1 h1).1)⟩
  have kX : KK p ω h m n fun j => lw p ω h m n s (.afterJump i) (.afterJump i) j + c := (Seen.low hc hc).addc c
  have off : ∀ {t₁ u₁}, Wn p ω h m n t₁ u₁ → (∀ᶠ j in atTop, stp p ω h m n u₁ j ≤ stp p ω h m n (.beforeJump i) j) → ∃ e : ℝ, e ≠ 0 ∧
      Tendsto (fun j => ((lw p ω h m n s t₁ u₁ j - (lw p ω h m n s (.afterJump i) (.afterJump i) j + c) : ℤ) : ℝ) / p.scale j) atTop (𝓝 e) := fun W₁ hle₁ => by
    obtain ⟨a, h1, h2⟩ := Z.way.land n _ _ s i hn W₁ hb hle₁ (hs.mono fun j hj => hj.ne)
    refine ⟨-a, neg_ne_zero.2 h1, ?_⟩
    have h3 := h2.neg.sub ((tendsto_const_nhds (x := (c : ℝ))).div_atTop hP)
    rw [sub_zero] at h3
    exact h3.congr fun j => by push_cast; ring
  refine tap_arcs hP (τ := -1) (.inr rfl) hρ (lim Z kX) (L := [(lw p ω h m n s t u, lw p ω h m n s u (.beforeJump i), lw p ω h m n s u u)])
    (R := fun j k d => AtS p ω h m n (.beforeJump i) j fun z => Rel (z.frame.sideList s) (newLabels (p.finite j ω) (p.scale j) h m n t u s0) k d) ?_ ?_ ?_
  · intro a ha
    obtain rfl := List.mem_singleton.1 ha
    exact ⟨off W hle, off W' (.of_forall fun _ => le_rfl), lim Z (.low W.lst W.lst)⟩
  · filter_upwards [O] with j a k d
    rw [a]; simp [h0]
  · filter_upwards [O] with j a k d d' h1 h2
    rw [((a _ _).1 h1).2.2.2, ((a _ _).1 h2).2.2.2]

/-- **At the end of the passage**: the last piece of the side s0 is new. -/
theorem own_end (hu : Plain u) : Tap p.scale (SlotAt p ω h m (fun j => newLabels (p.finite j ω) (p.scale j) h m n t u s0) n u s0) := by
  have hP := Z.gen.scale
  have W := own_wn Z hi
  have G := sweep_states Z.gen.env hi
  have hlt : ∀ᶠ j in atTop, stp p ω h m n t j < stp p ω h m n u j := G.mono fun j ⟨_, _, _, _, _, _, _, h⟩ => h
  have ri := rise_plain Z (own_here Z hi) W.fst W.lst hu hlt
  obtain ⟨δ, h0, h1⟩ := ri s0
  have pos : ∀ s, ∀ᶠ j in atTop, lw p ω h m n s t u j < lw p ω h m n s u u j := fun s => by
    obtain ⟨δ, h0, h1⟩ := ri s
    filter_upwards [h1, hP.eventually_gt_atTop 0] with j a b
    have : (0 : ℝ) < ((lw p ω h m n s u u j - lw p ω h m n s t u j : ℤ) : ℝ) := (mul_pos h0 b).trans_le a
    have : 0 < lw p ω h m n s u u j - lw p ω h m n s t u j := by exact_mod_cast this
    omega
  refine ⟨δ, h0, .inr ⟨1, fun _ => 0, 0, .inl rfl, by simp, ?_⟩⟩
  filter_upwards [h1, G, pos .left, pos .right] with j a ⟨c, z, w, h1, h2, h3, h4, h5⟩ q1 q2 b d hb hb'
  obtain ⟨-, a2, a3, -⟩ := sweep_side h1 h2 h5.le h3 h4 s0 (S := newLabels (p.finite j ω) (p.scale j) h m n t u s0) (newLabels_eq h3 h4)
  have a4 : b ≤ lw p ω h m n s0 u u j - lw p ω h m n s0 t u j := by exact_mod_cast hb'.trans a
  have a5 : (0 : ℤ) ≤ lw p ω h m n s0 t u j := Int.natCast_nonneg _
  have new : w.frame.active ∉ z.disk.boundary := fun hm => by
    obtain ⟨s, hs⟩ := top_old h1 h2 h5 h3 h4 hm
    obtain ⟨r, hr⟩ : ∃ r, stp p ω h m n u j = r + 1 := ⟨stp p ω h m n u j - 1, by omega⟩
    have e1 := top_low h1 h2 (k := r) (by omega) h3 (hr ▸ h4) hs
    have q : lw p ω h m n s t u j < lw p ω h m n s u u j := by cases s <;> assumption
    rw [lw_low, lw_len, hr, low_succ (by omega)] at q
    rw [← sideLen_eq (hr ▸ h4)] at e1
    have q : min (low (p.finite j ω) n (stp p ω h m n t j) r s) (sideLen (p.finite j ω) n (r + 1) s) < sideLen (p.finite j ω) n (r + 1) s := by exact_mod_cast q
    omega
  unfold SlotAt
  rw [AtS.iff h4, a3, a2, ← sideLen_eq h4]
  rw [lw_len, lw_low] at a4
  constructor
  · rintro (⟨rfl, rfl, -⟩ | ⟨-, -, -, -, h6⟩)
    · simp
    · rw [h6]; ring
  · intro h6
    have h6 : d = b := by rw [h6]; ring
    rcases hb.eq_or_lt with h7 | h7
    · exact .inl ⟨h7.symm, by omega, new⟩
    · exact .inr ⟨by omega, rfl, by omega, by omega, by rw [h6]; ring⟩

/-- **At every later cut.** -/
theorem own_front {t' : MosaicTime} (hu : Plain u) (ht : IsCut h n t') (h0 : t' ≠ .start) (hl : Live p ω h m n t')
    (ho : (∀ᶠ j in atTop, stp p ω h m n u j < stp p ω h m n t' j) ∨ ∀ᶠ j in atTop, stp p ω h m n u j = stp p ω h m n t' j) :
    Front p ω h m (fun j => newLabels (p.finite j ω) (p.scale j) h m n t u s0) n t' := by
  have hP := Z.gen.scale
  have E := Z.gen.env
  rcases ho with hlt | he
  swap
  · exact Front.congr (.inr ⟨s0, own_end Z hi s0 hu⟩) he hP
  have hn := own_here Z hi
  have W := own_wn Z hi
  have A := sweep_anch E hi s0
  by_cases hp : Plain t'
  · exact .inl (Rise.new hP A hl hlt fun s => rise_plain Z hn W.lst ht hp hlt s)
  obtain ⟨i, rfl⟩ : ∃ i, t' = .afterJump i := by
    cases t' with
    | start => exact (h0 rfl).elim
    | afterJump i => exact ⟨i, rfl⟩
    | stop => obtain ⟨j, hv⟩ := (cut_valid E.set.legal ht).exists; exact (hv.2.1 rfl).elim
    | _ => exact (hp trivial).elim
  obtain ⟨r, hi', ha, hj⟩ := req_of Z (.inr ht)
  have hb : IsCut h n (.beforeJump i) := .before hi' ha hj
  have J := jump_ev E hi' ha hj
  have hle : ∀ᶠ j in atTop, stp p ω h m n u j ≤ stp p ω h m n (.beforeJump i) j := by
    filter_upwards [hlt, J] with j a ⟨_, _, _, _, _, _, _, b, _⟩; omega
  have old : ∀ᶠ j in atTop, AtS p ω h m n (.beforeJump i) j fun z => OldBoundary (Lb (newLabels (p.finite j ω) (p.scale j) h m n t u s0)) z.disk := by
    filter_upwards [A.live, A.old, J, hle] with j ⟨c, y, h1, h2, h3⟩ a ⟨_, z, _, _, _, h4, _⟩ b
    exact ⟨z, h4, old_state h1 b h3 h4 ((AtS.iff h3).1 a)⟩
  have C := cls E.set n
  have two : ∀ s, (∀ᶠ j in atTop, lw p ω h m n s (.beforeJump i) (.beforeJump i) j ≤ lw p ω h m n s (.afterJump i) (.afterJump i) j) ∨
      ∀ᶠ j in atTop, lw p ω h m n s (.afterJump i) (.afterJump i) j < lw p ω h m n s (.beforeJump i) (.beforeJump i) j := fun s => C.le (Seen.low hb hb) (Seen.low ht ht)
  by_cases H : ∀ s, ∀ᶠ j in atTop, lw p ω h m n s (.beforeJump i) (.beforeJump i) j ≤ lw p ω h m n s (.afterJump i) (.afterJump i) j
  · refine .inl ?_
    filter_upwards [H .left, H .right, J, old] with j a b ⟨c, z, w, h1, h2, h3, h4, h5, _⟩ q d hR
    rw [AtS.iff h4] at hR
    have hm : w.frame.active ∈ z.disk.boundary := old_mem ((AtS.iff h3).1 q) hR.lb (by
      obtain ⟨d', h7, h8⟩ := slot_of ((mem_boundary (valid_state h1 h2 h4)).2 (.inl rfl))
      exact ⟨d', (state_anti h1 (by omega : stp p ω h m n (.beforeJump i) j ≤ stp p ω h m n (.afterJump i) j) h3 h4).2 h7, h8⟩)
    obtain ⟨s, hs⟩ := top_old h1 h2 (by omega) h3 h4 hm
    have k1 := (List.getElem?_eq_some_iff.1 hs).1
    have k2 : lw p ω h m n s (.beforeJump i) (.beforeJump i) j ≤ lw p ω h m n s (.afterJump i) (.afterJump i) j := by cases s <;> assumption
    rw [lw_len, lw_len, sideLen_eq h3, sideLen_eq h4] at k2
    omega
  obtain ⟨s, hs⟩ := not_forall.1 H
  have hs := (two s).resolve_left hs
  refine .inr ⟨s, (own_land Z hi s0 hi' ha hj hle hs 0 (.inr rfl)).congr hP ⟨1, one_pos, ?_⟩⟩
  filter_upwards [J, old, hs] with j ⟨c, z, w, h1, h2, h3, h4, h5, h6⟩ h8 h7 k d hk _
  rw [lw_len, lw_len, sideLen_eq h3, sideLen_eq h4] at h7
  have h7 : (w.frame.sideList s).length < (z.frame.sideList s).length := by exact_mod_cast h7
  obtain ⟨h9, -⟩ := h6 s h7
  unfold SlotAt
  rw [AtS.iff h3, AtS.iff h4, lw_len, sideLen_eq h4]
  rcases hk.eq_or_lt with rfl | hk
  · rw [show ((w.frame.sideList s).length : ℤ) + 0 + -1 * 0 = ((w.frame.sideList s).length : ℕ) by ring, rel_at h9]
    simp
  · have k0 : ((w.frame.sideList s).length : ℤ) + 0 + -1 * k = (w.frame.sideList s).length - k := by ring
    rw [h5] at h4
    have := low_succ (x := p.finite j ω) (n := n) (le_refl (stp p ω h m n (.beforeJump i) j)) s
    rw [low_self, sideLen_eq h3, sideLen_eq h4, min_eq_right h7.le] at this
    rw [k0, side_later h1 h2 (Nat.le_succ _) h3 h4 ((AtS.iff h3).1 h8), this]
    constructor
    · exact fun h => .inr ⟨by omega, h, by omega⟩
    · rintro (⟨h, _⟩ | ⟨_, h, _⟩)
      · omega
      · exact h
end own

end CriticalFK.P2268
#print axioms CriticalFK.P2268.own_front
