import CriticalFK.P2270Rim
import CriticalFK.P2270Land

/-! P2270, part 3: the partner slot of a requested bridge, when the labels S were created on a side of the same caller (`side_deep`), and the labels of a passage (`sweep_same`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2270
open I01 S08 P799 P961 P965 P1645 P872 P865 P1514 P1647
open P2254 (lw Wn Ext ext_later Runs ext_sweep)
open P2263 (Sure Mine Rimmed Ab QR)
open P2265 (Big)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n : S12.Address} {h : ℕ} {S : ℕ → List (ℕ × ℕ)}

/-- Two readings which are far from the length of the side s after the jump number i. -/
def Away (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (n : S12.Address) (i : ℕ) (s : F14.Side) (Y : ℕ → ℤ) : Prop :=
  KK p ω h m n Y ∧ ¬ Fixed fun j => lw p ω h m n s (.afterJump i) (.afterJump i) j - Y j

theorem Pair.ne {i : ℕ} {s : F14.Side} {v : ℕ → ℕ} (V : Pair p ω h m n i s v) :
    ∀ᶠ j in atTop, sideLen (p.finite j ω) n (stp p ω h m n (.beforeJump i) j + 1) s ≠ sideLen (p.finite j ω) n (stp p ω h m n (.beforeJump i) j) s := by
  filter_upwards [V] with j ⟨c, z, e, q, h1, h2, h3, h4, h5, h6, h7⟩
  have h8 := (bridge_eats h1 h2 h3.1 h3.2 h4).2.1
  have h9 := P2263.lw_len (p := p) (ω := ω) (h := h) (m := m) (n := n) (t := .afterJump i) s j
  rw [h6, h5] at h9
  rw [sideLen_eq h3.1]
  omega

/-- **The landing level is far from the least length in an earlier window.** -/
theorem away_low (E : Sure p ω h m) (Z : P1644.Set3 p ω m) (hC : P2262.Clean (p.limit ω)) {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests h)[i]? = some r) (ha : r.address = n)
    (hj : r.isJump = true) {s : F14.Side} {v : ℕ → ℕ} (V : Pair p ω h m n i s v) {t u : MosaicTime} (W : Wn p ω h m n t u)
    (hu : ∀ᶠ j in atTop, stp p ω h m n u j ≤ stp p ω h m n (.beforeJump i) j) (c : ℤ) : Away p ω h m n i s fun j => lw p ω h m n s t u j + c := by
  have C := E.kk n
  refine ⟨C.addc (.low W.fst W.lst) c, fun ⟨b, hb⟩ => ?_⟩
  have hn : Here p ω n := V.mono fun j ⟨c, _, _, _, h, _⟩ => ⟨c, h⟩
  obtain ⟨x, -, hx⟩ := E.gen.pos n s t u hn W
  refine land_far Z hC E.gen.env hi ha hj V.ne W hu hx ?_
  have h1 := hx.add ((tendsto_const_nhds (x := ((b + c : ℤ) : ℝ))).div_atTop E.gen.scale)
  rw [add_zero] at h1
  refine h1.congr' ?_
  filter_upwards [hb, V] with j h2 ⟨_, _, _, _, _, _, _, _, h5, _⟩
  have h9 := P2263.lw_len (p := p) (ω := ω) (h := h) (m := m) (n := n) (t := .afterJump i) s j
  rw [h5] at h9
  have h10 : ((sideLen (p.finite j ω) n (stp p ω h m n (.beforeJump i) j + 1) s : ℕ) : ℤ) = lw p ω h m n s t u j + (b + c) := by rw [← h9]; omega
  rw [← add_div]
  congr 1
  exact_mod_cast h10.symm

/-- **Labels which were on the side s of the same caller at the time t.** -/
theorem side_deep (E : Sure p ω h m) {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests h)[i]? = some r) (ha : r.address = n) (hj : r.isJump = true)
    {s : F14.Side} {v : ℕ → ℕ} (V : Pair p ω h m n i s v) {d : ℕ → ℤ} (hd : ∀ᶠ j in atTop, Has (S j) (v j) (d j)) {t : MosaicTime}
    (hl : ∀ᶠ j in atTop, AtS p ω h m n t j fun z => OldBoundary (Lb (S j)) z.disk) (hle : ∀ᶠ j in atTop, stp p ω h m n t j ≤ stp p ω h m n (.beforeJump i) j)
    {τ : ℤ} (hτ : τ = 1 ∨ τ = -1) (H : Runs (fun lo hi => Away p ω h m n i s lo ∧ Away p ω h m n i s hi) τ fun j k d => AtS p ω h m n t j fun z => Ext z.frame s (S j) k d) : Deep p.scale S d := by
  have C := E.kk n
  obtain ⟨L, hL, hR⟩ := H
  set l := lw p ω h m n s (.afterJump i) (.afterJump i) with hl'
  have kl : KK p ω h m n l := .low (.after hi ha hj) (.after hi ha hj)
  have far : ∀ {Y : ℕ → ℤ}, Away p ω h m n i s Y → Big p.scale fun j => |l j + 2 - Y j| := fun {Y} hY =>
    .of_tame E.gen.scale (E.tm (C.sub (C.addc kl 2) hY.1)) fun ⟨c, hc⟩ => hY.2 ⟨c - 2, hc.mono fun j hj => by dsimp only at hj ⊢; change l j - Y j = c - 2; omega⟩
  obtain ⟨w, hw, h1⟩ := Big.all E.gen.scale L (Y := fun a j => min |l j + 2 - a.1 j| |l j + 2 - a.2.1 j|) fun a h0 => (far (hL a h0).1).min E.gen.scale (far (hL a h0).2)
  refine ⟨w, hw, ?_⟩
  filter_upwards [V, V.ext hd, hl, hle, h1, hR] with j ⟨c, z, e, q, h2, h3, h4, _⟩ h5 ⟨y, h6, h7⟩ h8 h9 h10 k hk
  have h11 := ((ext_later h2 h3 h8 h6 h4.1 h7 s _ _).1 ((AtS.iff h4.1).1 h5)).1
  obtain ⟨a, b1, k1, k2, k3⟩ := (h10 _ _).1 ((AtS.iff h6).2 h11)
  have k4 := h9 a b1
  have k6 := lt_of_lt_of_le hk (k4.trans (min_le_left _ _))
  have k7 := lt_of_lt_of_le hk (k4.trans (min_le_right _ _))
  change a.1 j ≤ l j + 2 at k1; change l j + 2 < a.2.1 j at k2; change d j = a.2.2 j + τ * (l j + 2) at k3
  rw [abs_of_nonneg (by omega : 0 ≤ l j + 2 - a.1 j)] at k6
  rw [abs_of_neg (by omega : l j + 2 - a.2.1 j < 0)] at k7
  rw [abs_lt] at k6 k7
  have k8 := (h10 (l j + 2 + τ * (k - d j)) k).2 ⟨a, b1, by rcases hτ with rfl | rfl <;> omega, by rcases hτ with rfl | rfl <;> omega, by rcases hτ with rfl | rfl <;> omega⟩
  rcases (AtS.iff h6).1 k8 with ⟨-, h⟩ | ⟨_, v', e', -, h10, -, h11⟩
  · exact ⟨_, h⟩
  · exact ⟨v', e', h10, h11⟩

/-- **The labels of a passage of the same caller.** -/
theorem sweep_same (E : Sure p ω h m) (Z : P1644.Set3 p ω m) (hC : P2262.Clean (p.limit ω)) {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests h)[i]? = some r) (ha : r.address = n) (hj : r.isJump = true)
    {i0 : ℕ} {t u : MosaicTime} (h0 : (mosaicRequests h)[i0]? = some (.sweep n t u)) (s0 : F14.Side) {s : F14.Side} {v : ℕ → ℕ} (V : Pair p ω h m n i s v) {d : ℕ → ℤ}
    (hd : ∀ᶠ j in atTop, Has (newLabels (p.finite j ω) (p.scale j) h m n t u s0) (v j) (d j)) (hle : ∀ᶠ j in atTop, stp p ω h m n u j ≤ stp p ω h m n (.beforeJump i) j) :
    Deep p.scale (fun j => newLabels (p.finite j ω) (p.scale j) h m n t u s0) d := by
  have hm := List.mem_of_getElem? h0
  have G := sweep_states E.gen.env h0
  have W : Wn p ω h m n t u := ⟨.sweep_first hm, .sweep_last hm, G.mono fun j ⟨_, _, _, _, _, _, _, h⟩ => h.le⟩
  refine side_deep E hi ha hj V hd (t := u) (sweep_anch E.gen.env h0 s0).old hle (.inr rfl) ?_
  by_cases hs : s = s0
  · subst hs
    refine .one (lo := fun j => lw p ω h m n s t u j + 1) (hi := fun j => lw p ω h m n s u u j + 1) (c := fun j => lw p ω h m n s u u j + 1)
      ⟨away_low E Z hC hi ha hj V W hle 1, away_low E Z hC hi ha hj V (.one W.lst) hle 1⟩ ?_
    filter_upwards [G] with j ⟨c, z, w, h1, h2, h3, h4, h5⟩ k d
    rw [AtS.iff h4, ext_sweep h1 h2 h5.le h3 h4 s (newLabels_eq h3 h4), P2263.lw_len]
    simp only [true_and]; rfl
  · refine .none ?_
    filter_upwards [G] with j ⟨c, z, w, h1, h2, h3, h4, h5⟩ k d
    rw [AtS.iff h4, ext_sweep h1 h2 h5.le h3 h4 s0 (newLabels_eq h3 h4)]
    exact fun h => hs h.1

end CriticalFK.P2270
