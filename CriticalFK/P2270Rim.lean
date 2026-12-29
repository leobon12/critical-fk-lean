import CriticalFK.P2263Chain
import CriticalFK.P2265Generic
import CriticalFK.P2257Jump

/-! P2270, part 2: the slot which a requested bridge pairs with the active slot, seen at a caller on whose rim the labels S stand (`P2263.Rimmed`): it lies deep inside of an arc of labels
(`rim_deep`). The ends of the arcs were fixed before the caller began, the landing level was not (`P2263.low_far`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2270
open I01 S08 P799 P961 P965 P1645 P872 P865 P1514 P1647
open P2254 (lw Wn Ext ext_later ext_start)
open P2263 (Sure Mine Rimmed Ab QR)
open P2265 (Big)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n : S12.Address} {h : ℕ} {S : ℕ → List (ℕ × ℕ)}

/-- All numbers near d are taken, up to a distance of the order of the scale. -/
def Deep (P : ℕ → ℝ) (S : ℕ → List (ℕ × ℕ)) (d : ℕ → ℤ) : Prop := ∃ w : ℕ → ℤ, Big P w ∧ ∀ᶠ j in atTop, ∀ k : ℤ, |k - d j| < w j → ∃ v, Has (S j) v k

/-- The slot v j is the partner of the active slot at the bridge number i, which is on the side s; the side has the length L j afterwards. -/
def Pair (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (n : S12.Address) (i : ℕ) (s : F14.Side) (v : ℕ → ℕ) : Prop :=
  ∀ᶠ j in atTop, ∃ c z e q, mosaicCaller (p.finite j ω) n = some c ∧ 0 < (mosaicTrace (p.finite j ω) n).length ∧ jumpAt (p.finite j ω) (p.scale j) h m n i z e ∧ e.step = .bridge s q ∧
    stp p ω h m n (.afterJump i) j = stp p ω h m n (.beforeJump i) j + 1 ∧
    lw p ω h m n s (.afterJump i) (.afterJump i) j = (e.after.frame.sideList s).length ∧ (z.frame.sideList s)[(e.after.frame.sideList s).length + 1]? = some (v j)

theorem Pair.ext {i : ℕ} {s : F14.Side} {v : ℕ → ℕ} (V : Pair p ω h m n i s v) {d : ℕ → ℤ} (hd : ∀ᶠ j in atTop, Has (S j) (v j) (d j)) :
    ∀ᶠ j in atTop, AtS p ω h m n (.beforeJump i) j fun z => Ext z.frame s (S j) (lw p ω h m n s (.afterJump i) (.afterJump i) j + 2) (d j) := by
  filter_upwards [V, hd] with j ⟨c, z, e, q, h1, h2, h3, h4, h5, h6, h7⟩ h8
  refine ⟨z, h3.1, .inr ?_⟩
  rw [h6, show ((e.after.frame.sideList s).length : ℤ) + 2 - 1 = ((e.after.frame.sideList s).length + 1 : ℕ) by push_cast; ring]
  exact rel_nat.2 ⟨_, h7, h8⟩

theorem rim_deep (E : Sure p ω h m) (A : Rimmed p ω h m S n) {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests h)[i]? = some r) (ha : r.address = n) (hj : r.isJump = true)
    {s : F14.Side} {v : ℕ → ℕ} (V : Pair p ω h m n i s v) {d : ℕ → ℤ} (hd : ∀ᶠ j in atTop, Has (S j) (v j) (d j)) : Deep p.scale S d := by
  have hn := A.rim.here
  have B := A.anch E
  have cb : IsCut h n (.beforeJump i) := .before hi ha hj
  have ca : IsCut h n (.afterJump i) := .after hi ha hj
  have W : Wn p ω h m n .start (.beforeJump i) := ⟨.start, cb, (P2257.jump_pos E.gen.env hi ha hj).mono fun j h => h.le⟩
  obtain ⟨τ, hτ, R, ⟨L, hL, hR⟩, hr⟩ := A.runs
  set l := lw p ω h m n s (.afterJump i) (.afterJump i) with hl
  set T := fun j => targetAt (p.finite j ω) n
  set N := fun j => rimLen (p.finite j ω) n
  set ρ : ℤ := if s = .right then 1 else -1 with hρ
  -- the place of the partner on the rim
  have both : ∀ᶠ j in atTop, ∃ c z, mosaicCaller (p.finite j ω) n = some c ∧ 0 < (mosaicTrace (p.finite j ω) n).length ∧ mosaicState (p.finite j ω) n (stp p ω h m n .start j) = some z ∧ Rim (p.finite j ω) n c.disk.boundary z := by
    filter_upwards [A.rim.live] with j ⟨c, h1, h2, h3⟩
    obtain ⟨z, R, -⟩ := rim_of h1 h2
    exact ⟨c, z, h1, h2, R.state, R⟩
  have place : ∀ᶠ j in atTop, l j < lw p ω h m n s .start .start j ∧ ∃ q ∈ [(-1 : ℤ), 0, 1, 2], R j (T j + ρ * (l j + 2) + q * N j) (d j) := by
    filter_upwards [V.ext hd, both, jump_live E.gen.env hi ha hj, B.anch.old, W.le, hr] with j h1 ⟨c, z, h2, h3, h4, h5⟩ ⟨c', w, _, _, h6⟩ h7 h8 h9
    have h10 := (ext_later h2 h3 h8 h4 h6 ((AtS.iff h4).1 h7) s _ _).1 ((AtS.iff h6).1 h1)
    have h11 := low_le (x := p.finite j ω) (n := n) le_rfl h8 s
    have h12 : lw p ω h m n s .start .start j = sideLen (p.finite j ω) n (stp p ω h m n .start j) s := P2263.lw_len s j
    refine ⟨by rw [h12]; change lw p ω h m n s (.afterJump i) (.afterJump i) j < _; omega, ?_⟩
    have e := ext_start h5 (S := S j) (l j + 2) (d j)
    have key : ∀ K, Rel c.disk.boundary (S j) K (d j) → R j K (d j) ∨ R j (K + N j) (d j) := fun K hK => ((h9 c h2 K (d j)).1 hK).2
    cases s with
    | right =>
      simp only [hρ, ite_true]
      rcases e.1.1 h10.1 with ⟨⟨h, -⟩, -⟩ | ⟨⟨h, -⟩, -⟩ <;> rcases key _ h with h | h
      · exact ⟨0, by simp, by convert h using 1; ring⟩
      · exact ⟨1, by simp, by convert h using 1; ring⟩
      · exact ⟨-1, by simp, by convert h using 1; ring⟩
      · exact ⟨0, by simp, by convert h using 1; ring⟩
    | left =>
      simp only [hρ, reduceCtorEq, ite_false]
      rcases e.2.1 h10.1 with ⟨⟨h, -⟩, -⟩ | ⟨⟨h, -⟩, -⟩ <;> rcases key _ h with h | h
      · exact ⟨0, by simp, by convert h using 1; ring⟩
      · exact ⟨1, by simp, by convert h using 1; ring⟩
      · exact ⟨1, by simp, by convert h using 1; ring⟩
      · exact ⟨2, by simp, by convert h using 1; ring⟩
  have hne : ¬ ∀ᶠ j in atTop, l j = lw p ω h m n s .start .start j := fun h0 => by
    obtain ⟨j, h1, h2⟩ := (h0.and place).exists
    exact h2.1.ne h1
  have C := E.kk n
  have kT : KK p ω h m n T := seen_target E.gen.env.set hn
  have kl : KK p ω h m n l := .low ca ca
  have far : ∀ {Y : ℕ → ℤ}, Ab p ω h m n Y → ∀ q : ℤ, Big p.scale fun j => |T j + ρ * (l j + 2) + q * N j - Y j| := by
    intro Y hY q
    have one : ∀ Y', Ab p ω h m n Y' → Big p.scale fun j => |l j + ρ * T j - Y' j| := fun Y' hY' =>
      .of_tame E.gen.scale (E.tm (C.sub (C.add kl (Seen.zsmul kT ρ)) hY'.1)) fun h0 => hne (P2263.low_far E hn hY' (.one ca) ρ h0)
    cases s with
    | right =>
      refine (one _ (hY.shift E hn (-q) (-2))).mono (.of_forall fun j => le_of_eq ?_)
      simp only [hρ, ite_true]
      congr 1; ring
    | left =>
      refine (one _ ((P2263.neg_ab E hn hY q).shift E hn 0 (-2))).mono (.of_forall fun j => le_of_eq ?_)
      simp only [hρ, reduceCtorEq, ite_false]
      rw [← abs_neg]; congr 1; ring
  -- all ends of arcs
  obtain ⟨w, hw, h1⟩ := Big.all E.gen.scale (L.product [(-1 : ℤ), 0, 1, 2]) (Y := fun a j => min |T j + ρ * (l j + 2) + a.2 * N j - a.1.1 j| |T j + ρ * (l j + 2) + a.2 * N j - a.1.2.1 j|)
    fun a h0 => (far (hL a.1 (List.pair_mem_product.1 h0).1).klo a.2).min E.gen.scale (far (hL a.1 (List.pair_mem_product.1 h0).1).khi a.2)
  have ends : ∀ᶠ j in atTop, ∀ a ∈ L.toFinset, 0 ≤ a.1 j ∧ a.2.1 j ≤ N j + 1 := (Finset.eventually_all _).2 fun a h0 =>
    (hL a (List.mem_toFinset.1 h0)).lo0.and (hL a (List.mem_toFinset.1 h0)).hiN
  refine ⟨w, hw, ?_⟩
  filter_upwards [place, h1, ends, hR, hr, both] with j ⟨_, q, hq, h2⟩ h3 h4 h5 h6 ⟨c, z, h7, _, _, h8⟩ k hk
  obtain ⟨a, h9, k1, k2, k3⟩ := (h5 _ _).1 h2
  have k4 := h3 (a, q) (List.pair_mem_product.2 ⟨h9, hq⟩)
  have k5 := h4 a (List.mem_toFinset.2 h9)
  have hN : 0 < N j := h8.target.1.trans_lt h8.target.2.1
  dsimp only at k4
  set K := T j + ρ * (l j + 2) + q * N j
  have k6 := lt_of_lt_of_le hk (k4.trans (min_le_left _ _))
  have k7 := lt_of_lt_of_le hk (k4.trans (min_le_right _ _))
  rw [abs_of_nonneg (by omega : 0 ≤ K - a.1 j)] at k6
  rw [abs_of_neg (by omega : K - a.2.1 j < 0)] at k7
  rw [abs_lt] at k6 k7
  have k8 : R j (K + τ * (k - d j)) k := by
    refine (h5 _ _).2 ⟨a, h9, ?_, ?_, ?_⟩ <;> rcases hτ with rfl | rfl <;> omega
  have k9 : 0 ≤ K + τ * (k - d j) ∧ K + τ * (k - d j) ≤ N j := by rcases hτ with rfl | rfl <;> constructor <;> omega
  obtain ⟨K', hK'⟩ : ∃ K', Rel c.disk.boundary (S j) K' k := by
    rcases k9.2.lt_or_eq with h | h
    · exact ⟨_, (h6 c h7 _ _).2 ⟨⟨k9.1, h⟩, .inl k8⟩⟩
    · exact ⟨0, (h6 c h7 _ _).2 ⟨⟨le_rfl, hN⟩, .inr (by rw [h] at k8; simpa using k8)⟩⟩
  obtain ⟨_, v', e', -, h10, -, h11⟩ := hK'
  exact ⟨v', e', h10, h11⟩

end CriticalFK.P2270
