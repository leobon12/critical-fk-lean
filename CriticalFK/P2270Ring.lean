import CriticalFK.P2270Side
import CriticalFK.P2263Outer

/-! P2270, part 4: the partner slot of a requested bridge among the outer labels of an earlier ring of the same caller (`ring_same`). The ends of the arc of labels are a mark, or the length of the
side before or after the jump of the ring. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2270
open I01 S08 P799 P961 P965 P1645 P872 P865 P1514 P1647
open P2254 (lw Wn Ext ext_later Runs)
open P2263 (Sure outer_ext seen_true)
open P1681 (Legit ringNum ringLen ringLen_chunk Reach)
open P1648 (ring_side ring_times ringTimes ring_state outer_one low0 act0)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n : S12.Address} {h : ℕ} {S : ℕ → List (ℕ × ℕ)}

section away
variable (E : Sure p ω h m) {i : ℕ} (ca : IsCut h n (.afterJump i)) {s : F14.Side} {Y Y' : ℕ → ℤ}
include E

include ca in
theorem Away.lim (H : Away p ω h m n i s Y) : ∃ c : ℝ, c ≠ 0 ∧ Tendsto (fun j => ((lw p ω h m n s (.afterJump i) (.afterJump i) j - Y j : ℤ) : ℝ) / p.scale j) atTop (𝓝 c) :=
  (E.tm ((E.kk n).sub (.low ca ca) H.1)).resolve_left H.2

theorem away_of (hY : KK p ω h m n Y) {c : ℝ} (hc : c ≠ 0) (H : Tendsto (fun j => ((lw p ω h m n s (.afterJump i) (.afterJump i) j - Y j : ℤ) : ℝ) / p.scale j) atTop (𝓝 c)) : Away p ω h m n i s Y :=
  ⟨hY, fun h0 => hc (tendsto_nhds_unique H (fixed_limit E.gen.scale h0))⟩

theorem Away.congr (H : Away p ω h m n i s Y) (e : ∀ᶠ j in atTop, Y j = Y' j) : Away p ω h m n i s Y' :=
  ⟨(E.kk n).congr H.1 e, fun ⟨c, hc⟩ => H.2 ⟨c, by filter_upwards [hc, e] with j a b; rw [b]; exact a⟩⟩

include ca in
theorem Away.min (H : Away p ω h m n i s Y) (H' : Away p ω h m n i s Y') : Away p ω h m n i s fun j => Min.min (Y j) (Y' j) := by
  obtain ⟨c, hc, l⟩ := H.lim E ca
  obtain ⟨c', hc', l'⟩ := H'.lim E ca
  refine away_of E ((E.kk n).min H.1 H'.1) (c := Max.max c c') (by rcases max_choice c c' with h | h <;> rw [h] <;> assumption) ((l.max l').congr' ?_)
  filter_upwards [E.gen.scale.eventually_gt_atTop 0] with j hj
  rw [max_div_div_right hj.le]
  congr 1
  rw [← Int.cast_max]; congr 1; omega

include ca in
theorem Away.max (H : Away p ω h m n i s Y) (H' : Away p ω h m n i s Y') : Away p ω h m n i s fun j => Max.max (Y j) (Y' j) := by
  obtain ⟨c, hc, l⟩ := H.lim E ca
  obtain ⟨c', hc', l'⟩ := H'.lim E ca
  refine away_of E ((E.kk n).max H.1 H'.1) (c := Min.min c c') (by rcases min_choice c c' with h | h <;> rw [h] <;> assumption) ((l.min l').congr' ?_)
  filter_upwards [E.gen.scale.eventually_gt_atTop 0] with j hj
  rw [min_div_div_right hj.le]
  congr 1
  rw [← Int.cast_min]; congr 1; omega
end away

/-- **The outer labels of a ring of the same caller.** -/
theorem ring_same (E : Sure p ω h m) (Z : P1644.Set3 p ω m) (hC : P2262.Clean (p.limit ω)) {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests h)[i]? = some r) (hj : r.isJump = true)
    {i0 : ℕ} {r0 : MosaicRequest} (h0 : (mosaicRequests h)[i0]? = some r0) (hr : isRing r0 = true) (ha : r.address = r0.address) {s : F14.Side} {v : ℕ → ℕ} (V : Pair p ω h m r0.address i s v) {d : ℕ → ℤ}
    (hd : ∀ᶠ j in atTop, Has (chartInterface (p.finite j ω) (p.scale j) h m (i0, true, 0)) (v j) (d j))
    (hle : ∀ᶠ j in atTop, stp p ω h m r0.address (.afterJump i0) j ≤ stp p ω h m r0.address (.beforeJump i) j) :
    Deep p.scale (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i0, true, 0)) d := by
  have hj0 := (ring_jump hr).1
  have T := E.gen.env.set
  have C := E.kk r0.address
  have O := P1648.outer_anch E.gen.env h0 hr
  have hn : Here p ω r0.address := P2263.live_here O.live
  obtain ⟨s0, hs⟩ := ring_side E.gen.env h0 hr
  obtain ⟨c1, c2, hcut⟩ := ring_times (m := m) h0 hr
  have ca : IsCut h r0.address (.afterJump i) := .after hi ha hj
  have ca0 : IsCut h r0.address (.afterJump i0) := .after h0 rfl hj0
  have cb0 : IsCut h r0.address (.beforeJump i0) := .before h0 rfl hj0
  set L : ℕ → ℤ := lw p ω h m r0.address s0 (.afterJump i0) (.afterJump i0) with hLdef
  set H : ℕ → ℤ := lw p ω h m r0.address s0 (.beforeJump i0) (.beforeJump i0) with hHdef
  have G : ∀ᶠ j in atTop, ∃ N : ℕ, ∃ z e runs, jumpAt (p.finite j ω) (p.scale j) h m r0.address i0 z e ∧ mosaicState (p.finite j ω) r0.address (stp p ω h m r0.address (.afterJump i0) j) = some e.after ∧
      e.step = .face s0 runs ∧ runs.length = N ∧ e.after.Valid ∧ L j = (e.after.frame.sideList s0).length ∧ L j + 2 = H j + N ∧ 0 ≤ H j ∧ 3 ≤ N ∧
      ⌊(N : ℝ) * mosaicTime m (ringTimes r0).1⌋₊ ≤ ⌊(N : ℝ) * mosaicTime m (ringTimes r0).2⌋₊ ∧ ⌊(N : ℝ) * mosaicTime m (ringTimes r0).2⌋₊ ≤ N ∧
      e.after.disk.boundary[act0 s0 N]? = some e.after.frame.active ∧
      stp p ω h m r0.address (.beforeJump i0) j ≤ stp p ω h m r0.address (.afterJump i0) j ∧
      ∀ k d, Rel e.after.disk.boundary (chartInterface (p.finite j ω) (p.scale j) h m (i0, true, 0)) k d ↔
        max (low0 s0 N ⌊(N : ℝ) * mosaicTime m (ringTimes r0).1⌋₊ ⌊(N : ℝ) * mosaicTime m (ringTimes r0).2⌋₊ : ℤ) 1 - 1 ≤ k ∧
        k < (low0 s0 N ⌊(N : ℝ) * mosaicTime m (ringTimes r0).1⌋₊ ⌊(N : ℝ) * mosaicTime m (ringTimes r0).2⌋₊ : ℤ) +
          (⌊(N : ℝ) * mosaicTime m (ringTimes r0).2⌋₊ - ⌊(N : ℝ) * mosaicTime m (ringTimes r0).1⌋₊ : ℕ) - 1 ∧
        d = 1 - (low0 s0 N ⌊(N : ℝ) * mosaicTime m (ringTimes r0).1⌋₊ ⌊(N : ℝ) * mosaicTime m (ringTimes r0).2⌋₊ : ℤ) + 1 * k := by
    filter_upwards [ring_state E.gen.env h0 hr, T.legal.at h0, hs] with j ⟨c, z, e, s', runs, h1, h2, h3, h4, h5, h6, h7, h8⟩ hv h9
    obtain ⟨runs', h10⟩ := h9 z e h3
    cases h7.symm.trans h10
    have hw := valid_state h1 h2 h5
    obtain ⟨-, f1, -⟩ := face_eats h1 h2 h3.1 h3.2 h7 (by omega)
    obtain ⟨k1, k2, k3, k4, k5, k6⟩ := outer_one h0 hr hv h1 h2 h3 h7 (by omega) hw h4
    rw [hcut] at k1 k2 k5
    have q1 : L j = (e.after.frame.sideList s0).length := by rw [hLdef, P2263.lw_len, sideLen_eq h5]
    have q2 : H j = (z.frame.sideList s0).length := by rw [hHdef, P2263.lw_len, sideLen_eq h3.1]
    exact ⟨runs.length, z, e, runs, h3, h5, h7, rfl, hw, q1, by omega, by omega, h8, k1, k2, k3, by omega, k5⟩
  obtain ⟨N, G⟩ := G.choice
  set u : ℕ → ℤ := fun j => (⌊(N j : ℝ) * mosaicTime m (ringTimes r0).1⌋₊ : ℤ) with hu
  set w : ℕ → ℤ := fun j => (⌊(N j : ℝ) * mosaicTime m (ringTimes r0).2⌋₊ : ℤ) with hwd
  have bas : ∀ᶠ j in atTop, L j + 2 = H j + N j ∧ 3 ≤ N j ∧ stp p ω h m r0.address (.beforeJump i0) j ≤ stp p ω h m r0.address (.afterJump i0) j := by
    filter_upwards [G] with j ⟨z, e, runs, _, _, _, _, _, _, h1, h2, h3, h4, h5, _, h6, _⟩
    exact ⟨h1, h3, h6⟩
  by_cases e0 : s = s0
  swap
  · refine side_deep E hi ha hj V hd O.old hle (.inl rfl) (.none ?_)
    filter_upwards [G] with j ⟨z, e, runs, _, h4, _, _, h7, h8, h9, h10, h11, h12, h13, h14, _, h15⟩ k d
    rw [AtS.iff h4]
    exact (outer_ext h7 (by omega) (by omega) h12 h13 h14 h15 k d).1 s e0
  subst e0
  have hNj : ∀ᶠ j in atTop, ∃ z e runs, jumpAt (p.finite j ω) (p.scale j) h m r0.address i0 z e ∧ e.step = .face s runs ∧ N j = runs.length := by
    filter_upwards [G] with j ⟨z, e, runs, h3, _, h5, h6, _⟩; exact ⟨z, e, runs, h3, h5, h6.symm⟩
  have kL : KK p ω h m r0.address L := .low ca0 ca0
  have kH : KK p ω h m r0.address H := .low cb0 cb0
  have kN : KK p ω h m r0.address fun j => (N j : ℤ) := C.congr (C.addc (C.sub kL kH) 2) (bas.mono fun j hj => by omega)
  have kt : ∀ t, RingCut h i0 r0.address t → KK p ω h m r0.address fun j => (⌊(N j : ℝ) * mosaicTime m t⌋₊ : ℤ) := fun t ht =>
    C.congr (C.sub (C.add kH kN) (seen_slice T ht hNj)) (.of_forall fun j => by simp only [hHdef, lw]; ring)
  have aL : ∀ c, Away p ω h m r0.address i s fun j => L j + c := away_low E Z hC hi ha hj V (.one ca0) hle
  have aH : ∀ c, Away p ω h m r0.address i s fun j => H j + c := away_low E Z hC hi ha hj V (.one cb0) (by filter_upwards [bas, hle] with j a b; exact a.2.2.trans b)
  -- the length of the side after a cut
  have cut : ∀ t, RingCut h i0 r0.address t → t = .start ∨ t = .stop ∨ ∀ c : ℤ, Away p ω h m r0.address i s fun j => L j + c - (⌊(N j : ℝ) * mosaicTime m t⌋₊ : ℤ) := by
    intro t ht
    rcases ring_ends E.marks.legal ht with h1 | h1 | ⟨ε, a, b, hr', ht', hneu⟩
    · exact .inl h1
    · exact .inr (.inl h1)
    · refine .inr (.inr fun c => ⟨C.sub (C.addc kL c) (kt t ht), fun ⟨b', hb⟩ => ?_⟩)
      have hleg : Legit p ω h r0.address (1, false, i0, t) := ⟨⟨_, hr', .inr ⟨_, ε, a, b, rfl⟩, by simpa [MosaicRequest.times] using ht'⟩, hneu, .outside E.marks.ready hr' hn⟩
      have num : ∀ᶠ j in atTop, (ringNum (p.finite j ω) (p.scale j) h m false i0 t : ℤ) = ⌊(N j : ℝ) * mosaicTime m t⌋₊ := by
        filter_upwards [hNj] with j ⟨z, e, runs, h1, h2, h3⟩
        simp only [ringNum, ringLen_chunk hr' h1 h2, h3, Bool.false_eq_true, ite_false]
      refine P2263.mark_far E.marks (y := fun j => lw p ω h m r0.address s (.afterJump i) (.afterJump i) j - L j - c) ((((Seen.low ca ca).sub (.low ca0 ca0))).subc c) hleg one_ne_zero ⟨b', ?_⟩
      filter_upwards [hb, num] with j h1 h2
      rw [h2, ← h1]; ring
  have hU : ∀ c, 2 ≤ c → Away p ω h m r0.address i s fun j => min (L j + 1) (L j + c - u j) := fun c hc => by
    rcases cut _ c1 with h1 | h1 | h1
    · refine (aL 1).congr E (.of_forall fun j => ?_)
      have : u j = 0 := by simp [hu, h1, mosaicTime]
      omega
    · refine (((aL 1).min E ca (aH (c - 2)))).congr E (bas.mono fun j hj => ?_)
      have : u j = N j := by simp [hu, h1, mosaicTime]
      omega
    · exact (aL 1).min E ca (h1 c)
  have hW : ∀ c, Away p ω h m r0.address i s fun j => L j + c - w j := fun c => by
    rcases cut _ c2 with h1 | h1 | h1
    · refine (aL c).congr E (.of_forall fun j => ?_)
      have : w j = 0 := by simp [hwd, h1, mosaicTime]
      omega
    · refine (aH (c - 2)).congr E (bas.mono fun j hj => ?_)
      have : w j = N j := by simp [hwd, h1, mosaicTime]
      omega
    · exact h1 c
  cases s with
  | left =>
    refine side_deep E hi ha hj V hd O.old hle (.inr rfl) (.one (lo := fun j => L j + 3 - w j) (hi := fun j => min (L j + 1) (L j + 3 - u j)) (c := fun j => L j + 2 - u j) ⟨hW 3, hU 3 (by omega)⟩ ?_)
    filter_upwards [G] with j ⟨z, e, runs, _, h4, _, _, h7, h8, h9, h10, h11, h12, h13, h14, _, h15⟩ k d
    rw [AtS.iff h4, (outer_ext h7 (by omega) (by omega) h12 h13 h14 h15 k d).2.1 rfl, ← h8]
    simp only [hu, hwd]
    refine and_congr_left fun _ => ?_
    constructor <;> intro h <;> omega
  | right =>
    refine side_deep E hi ha hj V hd O.old hle (.inl rfl) (.one (lo := fun j => max (L j + 2 - w j) (H j + 1)) (hi := fun j => min (L j + 1) (L j + 2 - u j)) (c := fun j => w j - L j - 2)
      ⟨(hW 2).max E ca (aH 1), hU 2 le_rfl⟩ ?_)
    filter_upwards [G] with j ⟨z, e, runs, _, h4, _, _, h7, h8, h9, h10, h11, h12, h13, h14, _, h15⟩ k d
    rw [AtS.iff h4, (outer_ext h7 (by omega) (by omega) h12 h13 h14 h15 k d).2.2 rfl, ← h8]
    simp only [hu, hwd]
    refine and_congr_left fun _ => ?_
    constructor <;> intro h <;> omega

end CriticalFK.P2270
