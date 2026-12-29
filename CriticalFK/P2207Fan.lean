import CriticalFK.P2207One
import CriticalFK.P2037Stay
import CriticalFK.P1862Defs

/-! P2207, part 4: **loops of other branches.** If the branch j touches a loop which the branch i found, then j found it itself, not later: before the separation the branches agree, and what i finds
after it lies in the closed piece which j cut off at the separation, where j never comes again. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2207
open S05 (PinchDisk)
open S07 P1862
open S10 (MarkSample heightGap)

/-- The sample of the branch j. -/
abbrev sm (m : MarkSample) (c : ℝ) (J : Fld dWin) (j : ℕ) : CutSample := (P1904.mark j m, P2037.gm m c J j)

/-- What is used of all branches of one disk. -/
structure Board (m : MarkSample) (c : ℝ) (J : Fld dWin) : Prop where
  sound : ∀ j, Sound (sm m c J j)
  split : ∃ τ, P2037.Split m c J τ
  nest : ∀ i j e e' k k', Piece m c J j e k → ¬0 < sideJump (branchPath (br m c J j)) e.2 e.1 → Stay m c J j e i → e.1 < e'.1 →
    Piece m c J i e' k' → S10.childDomain k' ⊆ S10.childDomain k

variable {m : MarkSample} {c : ℝ} {J : Fld dWin}

theorem piece_get (B : Board m c J) {j : ℕ} {e : ℝ≥0 × S07.Side} (h : IsJump (branchPath (br m c J j)) e) :
    ∃ k, Piece m c J j e k ∧ pc (sm m c J j) e.2 e.1 = S10.childDomain k := by
  obtain ⟨k, hk⟩ := P229.component_some (B.sound j).good.matched h
  refine ⟨k, ⟨h, hk⟩, ?_⟩
  show P2037.pieceB (br m c J j) e.2 e.1 = _
  unfold P2037.pieceB
  rw [show jumpComponent (br m c J j) e.1 e.2 = some k from hk]; rfl

/-- **A loop which is touched has been found.** -/
theorem found_of (B : Board m c J) {i j : ℕ} {a : S07.Side} {w v : ℝ≥0} (hj : IsJump (branchPath (br m c J i)) (w, a)) (hp : 0 < jp (sm m c J i) a w)
    (hv : (v : ℝ≥0∞) < lf (sm m c J j)) (ht : tr (sm m c J j) v ∈ closure (pc (sm m c J i) a w)) :
    0 < w ∧ w ≤ v ∧ 0 < jp (sm m c J j) a w ∧ pc (sm m c J j) a w = pc (sm m c J i) a w := by
  by_cases hij : i = j
  · subst hij
    obtain ⟨n, d, x, A⟩ := At.of_jump (B.sound i) hj
    exact ⟨hj.1, not_lt.1 fun h => A.new (B.sound i) hp h ht, hp, rfl⟩
  obtain ⟨τ, T⟩ := B.split
  rcases lt_trichotomy w (τ i j) with h | h | h
  · obtain ⟨-, h1⟩ := T.agree i j hij w h w le_rfl
    obtain ⟨h2, h3⟩ := (h1 a).2 hj.1
    have hp' : 0 < jp (sm m c J j) a w := by
      show 0 < sideJump (branchPath (br m c J j)) a w
      rw [← h2]; exact hp
    have h3' : pc (sm m c J j) a w = pc (sm m c J i) a w := h3.symm
    refine ⟨hj.1, not_lt.1 fun k => ?_, hp', h3'⟩
    have hl : (w : ℝ≥0∞) < lf (sm m c J j) := (ENNReal.coe_lt_coe.2 (h.trans_eq (T.symm i j))).trans (T.life j i (Ne.symm hij))
    obtain ⟨n, d, x, A⟩ := At.of_jump (B.sound j) (jump_of (B.sound j) hj.1 hl hp'.ne')
    exact A.new (B.sound j) hp' k (h3' ▸ ht)
  · exfalso
    obtain ⟨σ, h1, h2, -⟩ := T.stay i j hij
    rw [← h] at h1 h2
    have e : σ = a := by
      have n1 := h1.2.2
      have n2 := hj.2.2
      rcases (T.corner i).2.2.2.2.2.2 w with h3 | h3 <;> cases σ <;> cases a <;> first | rfl | exact absurd h3 n1 | exact absurd h3 n2
    subst e
    exact lt_asymm h2 hp
  · exfalso
    obtain ⟨σ, h1, h2, h3⟩ := T.stay j i (Ne.symm hij)
    rw [T.symm j i] at h1 h2 h3
    obtain ⟨k, k1, k2⟩ := piece_get B h1
    obtain ⟨k', k3, k4⟩ := piece_get B hj
    have hsub : pc (sm m c J i) a w ⊆ pc (sm m c J j) σ (τ i j) := by
      rw [show pc (sm m c J i) a w = _ from k4, show pc (sm m c J j) σ (τ i j) = _ from k2]
      exact B.nest i j _ _ k k' k1 (not_lt.2 h2.le) h3 h k3
    obtain ⟨n, d, x, A⟩ := At.of_jump (B.sound j) h1
    rcases lt_or_ge (τ i j) v with g | g
    · exact A.gone (B.sound j) h2 g hv (closure_mono hsub ht)
    -- up to the separation the trunks agree
    have hag : ∀ q < τ i j, tr (sm m c J i) q = tr (sm m c J j) q := fun q hq => (T.agree i j hij q hq q le_rfl).1
    have e : tr (sm m c J i) v = tr (sm m c J j) v := by
      rcases g.lt_or_eq with g | g
      · exact hag v g
      have h0 : 0 < τ i j := T.pos i j hij
      have hN : (𝓝[Iio (τ i j)] (τ i j)).NeBot := nhdsLT_neBot_of_exists_lt ⟨(0 : ℝ≥0), h0⟩
      have c1 : ContinuousAt (tr (sm m c J i)) (τ i j) :=
        (trunk_cont (B.sound i)).continuousAt ((isOpen_Iio.preimage ENNReal.continuous_coe).mem_nhds (T.life i j hij))
      have c2 : ContinuousAt (tr (sm m c J j)) (τ i j) :=
        (trunk_cont (B.sound j)).continuousAt ((isOpen_Iio.preimage ENNReal.continuous_coe).mem_nhds (by rw [← g]; exact hv))
      rw [g]
      refine tendsto_nhds_unique (c1.mono_left (nhdsWithin_le_nhds (s := Iio (τ i j)))) ((c2.mono_left (nhdsWithin_le_nhds (s := Iio (τ i j)))).congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with q hq using (hag q hq).symm
    obtain ⟨n', d', x', A'⟩ := At.of_jump (B.sound i) hj
    exact A'.new (B.sound i) hp (g.trans_lt h) (e ▸ ht)

end CriticalFK.P2207
