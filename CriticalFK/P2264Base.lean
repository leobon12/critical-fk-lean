import CriticalFK.P2264Rim
import CriticalFK.P1648Tops

/-! P2264, part 5, one caller. `Base n t₀`: the labels of a list S at the cut t₀, as arcs whose ends are far from the place where a later requested bridge lands (`firm`).
At a later mark, and after a requested jump, one of the two lists of slots is `Tap` and the other one is `Dry` (`Base.point`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2264
open I01 S08 S03 P799 P965 P1645 P872 P865 P1514 P1647 P1648 P1680 P2254

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n n' : S12.Address} {h : ℕ} {S : ℕ → List (ℕ × ℕ)}

theorem lw_len {t : MosaicTime} (s : F14.Side) (j : ℕ) : lw p ω h m n s t t j = sideLen (p.finite j ω) n (stp p ω h m n t j) s := by
  simp only [lw, lowAt]; rw [low_self]

theorem lw_low {t u : MosaicTime} (s : F14.Side) (j : ℕ) : lw p ω h m n s t u j = low (p.finite j ω) n (stp p ω h m n t j) (stp p ω h m n u j) s := rfl

theorem lt_low {x : PalmSample} {l l' y : ℕ} {s : F14.Side} (hl : l ≤ l') (H : ∀ k, l ≤ k → k ≤ l' → y < sideLen x n k s) : y < low x n l l' s := by
  obtain ⟨k, h1, h2, h3⟩ := Nat.sInf_mem (s := {k | ∃ i, l ≤ i ∧ i ≤ l' ∧ k = sideLen x n i s}) ⟨_, l, le_rfl, hl, rfl⟩
  exact (H k h1 h2).trans_eq h3.symm

theorem far (Z : Sure p ω h m) {y : ℕ → ℤ} (hy : KK p ω h m n y) (h0 : ¬ Fixed y) : ∃ c : ℝ, c ≠ 0 ∧ Tendsto (fun j => (y j : ℝ) / p.scale j) atTop (𝓝 c) :=
  (Z.gen.env.set.tame n y hy).resolve_left h0

/-- Every label has one number. -/
def Once (S : ℕ → List (ℕ × ℕ)) : Prop := ∀ᶠ j in atTop, ∀ v d d', (v, d) ∈ S j → (v, d') ∈ S j → d = d'

theorem Once.rel (H : Once S) : ∀ᶠ j in atTop, ∀ (l : List ℕ) (k d d' : ℤ), Rel l (S j) k d → Rel l (S j) k d' → d = d' := by
  filter_upwards [H] with j hj l k d d' ⟨q, v, e, h1, h2, h3, h4⟩ ⟨q', v', e', h1', h2', h3', h4'⟩
  obtain rfl : q = q' := by omega
  cases h3.symm.trans h3'
  have := hj _ _ _ h4 h4'
  omega

/-- The common slots of S with the list of the side s (the active slot has the number 0). -/
def SlotAt (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (S : ℕ → List (ℕ × ℕ)) (n : S12.Address) (t : MosaicTime) (s : F14.Side) (j : ℕ) (c d : ℤ) : Prop :=
  AtS p ω h m n t j fun z => (c = 0 ∧ Has (S j) z.frame.active d) ∨ (1 ≤ c ∧ Rel (z.frame.sideList s) (S j) ((z.frame.sideList s).length - c) d)

def Point (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (S : ℕ → List (ℕ × ℕ)) (n : S12.Address) (t : MosaicTime) : Prop :=
  ∃ s, Tap p.scale (SlotAt p ω h m S n t s) ∧ ∀ s', s' ≠ s → Dry p.scale (SlotAt p ω h m S n t s')

structure Base (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (S : ℕ → List (ℕ × ℕ)) (n : S12.Address) (t₀ : MosaicTime) : Prop where
  anch : Anch p ω h m S n t₀
  early : ∀ i, IsCut h n (.beforeJump i) → (∀ᶠ j in atTop, stp p ω h m n t₀ j ≤ stp p ω h m n (.beforeJump i) j) → ∀ᶠ j in atTop, stp p ω h m n t₀ j < stp p ω h m n (.beforeJump i) j
  firm : ∀ i s, IsCut h n (.beforeJump i) → IsCut h n (.afterJump i) → (∀ᶠ j in atTop, stp p ω h m n t₀ j < stp p ω h m n (.beforeJump i) j) →
    (∀ᶠ j in atTop, lw p ω h m n s (.afterJump i) (.afterJump i) j < lw p ω h m n s (.beforeJump i) (.beforeJump i) j) → ∀ c ρ : ℤ, (ρ = 1 ∨ ρ = -1) →
    Tap p.scale fun j k d => AtS p ω h m n t₀ j fun z => Rel (z.frame.sideList s) (S j) (lw p ω h m n s (.afterJump i) (.afterJump i) j + c + ρ * k) d

/-- Numbers k with |k| small, for a bound far from X. -/
theorem Tap.cut {P : ℕ → ℝ} (hP : Tendsto P atTop atTop) {R : ℕ → ℤ → ℤ → Prop} {X M : ℕ → ℤ} {ρ : ℤ} (hρ : ρ = 1 ∨ ρ = -1) (H : Tap P fun j k d => R j (X j + ρ * k) d)
    (hM : ∃ c : ℝ, c ≠ 0 ∧ Tendsto (fun j => ((M j - X j : ℤ) : ℝ) / P j) atTop (𝓝 c)) : Tap P fun j k d => R j (X j + ρ * k) d ∧ X j + ρ * k < M j := by
  obtain ⟨δ, h0, h1⟩ := end_side hP hM
  have small : ∀ {j} {k : ℤ}, 0 ≤ k → (k : ℝ) ≤ δ * P j → |((ρ * k : ℤ) : ℝ)| ≤ δ * P j := fun {j k} a b => by
    have : (0 : ℝ) ≤ k := by exact_mod_cast a
    rcases hρ with rfl | rfl <;> push_cast <;> simp [abs_of_nonneg this, b]
  rcases h1 with h1 | h1
  · refine ⟨δ, h0, .inl ?_⟩
    filter_upwards [h1] with j a k d hk hk' hR
    have := a _ (small hk hk')
    omega
  · refine H.congr hP ⟨δ, h0, ?_⟩
    filter_upwards [h1] with j a k d hk hk'
    exact ⟨fun h => ⟨h, a _ (small hk hk')⟩, fun h => h.1⟩

/-- **One requested jump**: a side which gets shorter ends at a slot of the old side, which is the new active slot; the other side keeps its length. -/
theorem jump_ev (E : Env p ω h m) {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests h)[i]? = some r) (ha : r.address = n) (hj : r.isJump = true) :
    ∀ᶠ j in atTop, ∃ c z w, mosaicCaller (p.finite j ω) n = some c ∧ 0 < (mosaicTrace (p.finite j ω) n).length ∧
      mosaicState (p.finite j ω) n (stp p ω h m n (.beforeJump i) j) = some z ∧ mosaicState (p.finite j ω) n (stp p ω h m n (.afterJump i) j) = some w ∧
      stp p ω h m n (.afterJump i) j = stp p ω h m n (.beforeJump i) j + 1 ∧
      ∀ s : F14.Side, (w.frame.sideList s).length < (z.frame.sideList s).length → (z.frame.sideList s)[(w.frame.sideList s).length]? = some w.frame.active ∧
        ∀ s', s' ≠ s → (w.frame.sideList s').length = (z.frame.sideList s').length := by
  filter_upwards [jump_facts E hi ha hj, ring_big E hi ha hj 2] with j ⟨c, z, e, h1, h2, h3, h4, _⟩ h5
  obtain ⟨-, -, -, -, -, h6⟩ := step_data h1 h4.2
  have h7 : stp p ω h m n (.afterJump i) j = stp p ω h m n (.beforeJump i) j + 1 := after_eq h3
  refine ⟨c, z, e.after, h1, h2, h4.1, by rw [h7]; exact h6, h7, fun s hs => ⟨?_, ?_⟩⟩
  · refine old_step h1 (T := stp p ω h m n (.beforeJump i) j) le_rfl h4.1 h4.1 h6 h4.2 (fun s runs k => h5 z e s runs h4 k) ?_
    rw [low_self, sideLen_eq h4.1, sideLen_eq h6]; exact hs
  · cases hst : e.step with
    | bridge s₀ q =>
      obtain ⟨-, k1, k2, -⟩ := bridge_eats h1 h2 h4.1 h4.2 hst
      obtain rfl : s = s₀ := by by_contra h; have := k2 s h; omega
      exact k2
    | face s₀ runs =>
      obtain ⟨-, k1, k2, -⟩ := face_eats h1 h2 h4.1 h4.2 hst (h5 z e _ _ h4 hst)
      have := h5 z e _ _ h4 hst
      by_cases h : s = s₀
      · subst h; omega
      · have := k2 s h; omega

/-- The side s at t is longer than its least length since t₀, by a multiple of the scale. -/
def Rise (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (n : S12.Address) (t₀ t : MosaicTime) (s : F14.Side) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in atTop, δ * p.scale j ≤ ((lw p ω h m n s t t j - lw p ω h m n s t₀ t j : ℤ) : ℝ)

theorem rise_plain (Z : Sure p ω h m) (hn : Here p ω n) {t₀ t : MosaicTime} (h0 : IsCut h n t₀) (ht : IsCut h n t) (hp : Plain t)
    (hlt : ∀ᶠ j in atTop, stp p ω h m n t₀ j < stp p ω h m n t j) (s : F14.Side) : Rise p ω h m n t₀ t s := by
  obtain ⟨c, hc, h1⟩ := Z.way.gap n t₀ t s hn h0 ht hp hlt
  have hP := Z.gen.scale
  have h2 : 0 ≤ c := ge_of_tendsto h1 (by
    filter_upwards [hlt, hP.eventually_gt_atTop 0] with j a b
    refine div_nonneg ?_ b.le
    have := low_le (x := p.finite j ω) (n := n) a.le le_rfl s
    have : 0 ≤ lw p ω h m n s t t j - lw p ω h m n s t₀ t j := by rw [lw_len, lw_low]; omega
    exact_mod_cast this)
  have h3 : 0 < c := lt_of_le_of_ne h2 hc.symm
  refine ⟨c / 2, half_pos h3, ?_⟩
  filter_upwards [h1.eventually (lt_mem_nhds (half_lt_self h3)), hP.eventually_gt_atTop 0] with j a b
  exact ((lt_div_iff₀ b).1 a).le

theorem rise_jump (Z : Sure p ω h m) (hn : Here p ω n) {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests h)[i]? = some r) (ha : r.address = n) (hj : r.isJump = true)
    {t₀ : MosaicTime} (h0 : IsCut h n t₀) (hlt : ∀ᶠ j in atTop, stp p ω h m n t₀ j < stp p ω h m n (.beforeJump i) j) {s : F14.Side}
    (hs : ∀ᶠ j in atTop, lw p ω h m n s (.beforeJump i) (.beforeJump i) j ≤ lw p ω h m n s (.afterJump i) (.afterJump i) j) : Rise p ω h m n t₀ (.afterJump i) s := by
  obtain ⟨δ, h1, h2⟩ := rise_plain Z hn h0 (.before hi ha hj) trivial hlt s
  refine ⟨δ, h1, ?_⟩
  filter_upwards [h2, hs, hlt, jump_ev Z.gen.env hi ha hj] with j a b c ⟨_, _, _, _, _, _, _, k, _⟩
  refine a.trans ?_
  have := low_succ (x := p.finite j ω) (n := n) c.le s
  have k1 : lw p ω h m n s t₀ (.afterJump i) j ≤ lw p ω h m n s t₀ (.beforeJump i) j := by
    simp only [lw, lowAt]
    rw [show requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n (.afterJump i) = stp p ω h m n (.afterJump i) j from rfl, k, this]
    exact_mod_cast min_le_left _ _
  exact_mod_cast (by omega : lw p ω h m n s (.beforeJump i) (.beforeJump i) j - lw p ω h m n s t₀ (.beforeJump i) j ≤ _)

theorem Rise.dry {t₀ t : MosaicTime} (A : Anch p ω h m S n t₀) (hl : Live p ω h m n t) (hle : ∀ᶠ j in atTop, stp p ω h m n t₀ j ≤ stp p ω h m n t j) {s : F14.Side} (H : Rise p ω h m n t₀ t s) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in atTop, ∀ k d : ℤ, (k : ℝ) ≤ δ * p.scale j → ¬ AtS p ω h m n t j fun z => Rel (z.frame.sideList s) (S j) ((z.frame.sideList s).length - k) d := by
  obtain ⟨δ, h0, h1⟩ := H
  refine ⟨δ, h0, ?_⟩
  filter_upwards [h1, A.live, hl, A.old, hle] with j a ⟨c, z, h1, h2, h3⟩ ⟨_, w, _, _, h4⟩ h5 h6 k d hk hR
  rw [AtS.iff h4, side_later h1 h2 h6 h3 h4 ((AtS.iff h3).1 h5)] at hR
  have : k ≤ lw p ω h m n s t t j - lw p ω h m n s t₀ t j := by exact_mod_cast hk.trans a
  rw [lw_len, sideLen_eq h4, lw_low] at this
  have := hR.2
  omega

/-- If both sides rose, the active slot is new. -/
theorem Rise.new (hP : Tendsto p.scale atTop atTop) {t₀ t : MosaicTime} (A : Anch p ω h m S n t₀) (hl : Live p ω h m n t) (hlt : ∀ᶠ j in atTop, stp p ω h m n t₀ j < stp p ω h m n t j)
    (H : ∀ s, Rise p ω h m n t₀ t s) : ∀ᶠ j in atTop, ∀ d, ¬ AtS p ω h m n t j fun z => Has (S j) z.frame.active d := by
  have key : ∀ s, ∀ᶠ j in atTop, lw p ω h m n s t₀ t j < lw p ω h m n s t t j := fun s => by
    obtain ⟨δ, h0, h1⟩ := H s
    filter_upwards [h1, hP.eventually_gt_atTop 0] with j a b
    have : (0 : ℝ) < ((lw p ω h m n s t t j - lw p ω h m n s t₀ t j : ℤ) : ℝ) := (mul_pos h0 b).trans_le a
    have : 0 < lw p ω h m n s t t j - lw p ω h m n s t₀ t j := by exact_mod_cast this
    omega
  filter_upwards [key .left, key .right, A.live, hl, A.old, hlt] with j a b ⟨c, z, h1, h2, h3⟩ ⟨_, w, _, _, h4⟩ h5 h6 d hR
  rw [AtS.iff h4, active_later h1 h2 h6 h3 h4 ((AtS.iff h3).1 h5)] at hR
  obtain ⟨s, k1, -⟩ := hR
  have hs : lw p ω h m n s t₀ t j < lw p ω h m n s t t j := by cases s <;> assumption
  rw [lw_len] at hs
  refine absurd (lt_low (x := p.finite j ω) (n := n) (s := s) h6.le (y := sideLen (p.finite j ω) n (stp p ω h m n t j) s - 1) fun i' i1 i2 => ?_) ?_
  · have : 0 < sideLen (p.finite j ω) n (stp p ω h m n t j) s := by have : (0:ℤ) ≤ lw p ω h m n s t₀ t j := Int.natCast_nonneg _; omega
    rcases i2.eq_or_lt with rfl | i2
    · omega
    · have := old_below h1 h6 h3 h4 k1 i1 i2; omega
  · rw [lw_low] at hs
    omega

/-- **Both sides rose**: no common slot near the active slot. -/
theorem point_new (Z : Sure p ω h m) {t₀ t : MosaicTime} (A : Anch p ω h m S n t₀) (hl : Live p ω h m n t) (hlt : ∀ᶠ j in atTop, stp p ω h m n t₀ j < stp p ω h m n t j)
    (H : ∀ s, Rise p ω h m n t₀ t s) : Point p ω h m S n t := by
  have hP := Z.gen.scale
  have k1 := Rise.new hP A hl hlt H
  have k2 := fun s => (H s).dry A hl (hlt.mono fun j hj => hj.le)
  refine ⟨.left, ?_, fun s' _ => ?_⟩
  · obtain ⟨δ, h0, h1⟩ := k2 .left
    refine ⟨δ, h0, .inl ?_⟩
    filter_upwards [k1, h1] with j a b c d hc hc' ⟨z, h2, h3⟩
    rcases h3 with ⟨-, h3⟩ | ⟨-, h3⟩
    · exact a d ⟨z, h2, h3⟩
    · exact b c d hc' ⟨z, h2, h3⟩
  · obtain ⟨δ, h0, h1⟩ := k2 s'
    refine ⟨δ, h0, ?_⟩
    filter_upwards [h1] with j b c d hc hc' ⟨z, h2, h3⟩
    rcases h3 with ⟨h3, -⟩ | ⟨-, h3⟩
    · omega
    · exact b c d hc' ⟨z, h2, h3⟩

section base
variable (Z : Sure p ω h m) {t₀ : MosaicTime} (B : Base p ω h m S n t₀) {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests h)[i]? = some r) (ha : r.address = n) (hj : r.isJump = true)
  (hle : ∀ᶠ j in atTop, stp p ω h m n t₀ j ≤ stp p ω h m n (.beforeJump i) j)
include Z B hi ha hj hle

/-- **Near a landing**, on the side just before the jump. -/
theorem Base.at_jump {s : F14.Side} (hs : ∀ᶠ j in atTop, lw p ω h m n s (.afterJump i) (.afterJump i) j < lw p ω h m n s (.beforeJump i) (.beforeJump i) j) (c : ℤ) {ρ : ℤ} (hρ : ρ = 1 ∨ ρ = -1) :
    Tap p.scale fun j k d => AtS p ω h m n (.beforeJump i) j fun z => Rel (z.frame.sideList s) (S j) (lw p ω h m n s (.afterJump i) (.afterJump i) j + c + ρ * k) d := by
  have hP := Z.gen.scale
  have hb : IsCut h n (.beforeJump i) := .before hi ha hj
  have hc : IsCut h n (.afterJump i) := .after hi ha hj
  have hlt := B.early i hb hle
  have hn : Here p ω n := B.anch.live.mono fun j ⟨c, _, h, _⟩ => ⟨c, h⟩
  obtain ⟨a, h0, h1⟩ := Z.way.land n t₀ (.beforeJump i) s i hn ⟨B.anch.cut, hb, hle⟩ hb (.of_forall fun _ => le_rfl) (hs.mono fun j hj => hj.ne)
  have T := (B.firm i s hb hc hlt hs c ρ hρ).cut hP (R := fun j k d => AtS p ω h m n t₀ j fun z => Rel (z.frame.sideList s) (S j) k d) hρ (M := lw p ω h m n s t₀ (.beforeJump i)) ⟨-a, neg_ne_zero.2 h0, by
    have h2 := h1.neg.sub ((tendsto_const_nhds (x := (c : ℝ))).div_atTop hP)
    rw [sub_zero] at h2
    exact h2.congr fun j => by push_cast; ring⟩
  refine T.congr hP ⟨1, one_pos, ?_⟩
  filter_upwards [B.anch.live, B.anch.old, hle, jump_facts Z.gen.env hi ha hj] with j ⟨c', z, h1, h2, h3⟩ h4 h5 ⟨_, w, _, _, _, _, h6, _⟩ k d _ _
  rw [AtS.iff h3, AtS.iff h6.1, side_later h1 h2 h5 h3 h6.1 ((AtS.iff h3).1 h4)]
  rfl

/-- **Just after a requested jump.** -/
theorem Base.point_after : Point p ω h m S n (.afterJump i) := by
  have hP := Z.gen.scale
  have hb : IsCut h n (.beforeJump i) := .before hi ha hj
  have hc : IsCut h n (.afterJump i) := .after hi ha hj
  have hlt := B.early i hb hle
  have hn : Here p ω n := B.anch.live.mono fun j ⟨c, _, h, _⟩ => ⟨c, h⟩
  have J := jump_ev Z.gen.env hi ha hj
  have C := cls Z.gen.env.set n
  have hl : Live p ω h m n (.afterJump i) := J.mono fun j ⟨c, _, w, h1, h2, _, h3, _⟩ => ⟨c, w, h1, h2, h3⟩
  have hlt' : ∀ᶠ j in atTop, stp p ω h m n t₀ j < stp p ω h m n (.afterJump i) j := by
    filter_upwards [hle, J] with j a ⟨_, _, _, _, _, _, _, b, _⟩; omega
  have two : ∀ s, (∀ᶠ j in atTop, lw p ω h m n s (.beforeJump i) (.beforeJump i) j ≤ lw p ω h m n s (.afterJump i) (.afterJump i) j) ∨
      ∀ᶠ j in atTop, lw p ω h m n s (.afterJump i) (.afterJump i) j < lw p ω h m n s (.beforeJump i) (.beforeJump i) j := fun s => C.le (Seen.low hb hb) (Seen.low hc hc)
  by_cases H : ∀ s, ∀ᶠ j in atTop, lw p ω h m n s (.beforeJump i) (.beforeJump i) j ≤ lw p ω h m n s (.afterJump i) (.afterJump i) j
  · exact point_new Z B.anch hl hlt' fun s => rise_jump Z hn hi ha hj B.anch.cut hlt (H s)
  obtain ⟨s, hs⟩ := not_forall.1 H
  have hs := (two s).resolve_left hs
  have J' : ∀ᶠ j in atTop, ∃ c z w, mosaicCaller (p.finite j ω) n = some c ∧ 0 < (mosaicTrace (p.finite j ω) n).length ∧
      mosaicState (p.finite j ω) n (stp p ω h m n (.beforeJump i) j) = some z ∧ mosaicState (p.finite j ω) n (stp p ω h m n (.afterJump i) j) = some w ∧
      stp p ω h m n (.afterJump i) j = stp p ω h m n (.beforeJump i) j + 1 ∧ (w.frame.sideList s).length < (z.frame.sideList s).length ∧
      (z.frame.sideList s)[(w.frame.sideList s).length]? = some w.frame.active ∧ ∀ s', s' ≠ s → (w.frame.sideList s').length = (z.frame.sideList s').length := by
    filter_upwards [J, hs] with j ⟨c, z, w, h1, h2, h3, h4, h5, h6⟩ h7
    rw [lw_len, lw_len, sideLen_eq h3, sideLen_eq h4] at h7
    have h7 : (w.frame.sideList s).length < (z.frame.sideList s).length := by exact_mod_cast h7
    exact ⟨c, z, w, h1, h2, h3, h4, h5, h7, h6 s h7⟩
  refine ⟨s, ?_, fun s' hs' => ?_⟩
  · refine (B.at_jump Z hi ha hj hle hs 0 (.inr rfl)).congr hP ⟨1, one_pos, ?_⟩
    have B' := B.anch.move Z.gen.env.set hb (jump_live Z.gen.env hi ha hj) (fun s => Z.gen.env.tops n _ _ s B.anch.cut hb) (.inl hlt)
    filter_upwards [J', B'.old] with j ⟨c, z, w, h1, h2, h3, h4, h5, h6, h7, _⟩ h8 k d hk _
    unfold SlotAt
    rw [AtS.iff h3, AtS.iff h4, lw_len, sideLen_eq h4]
    rcases hk.eq_or_lt with rfl | hk
    · rw [show ((w.frame.sideList s).length : ℤ) + 0 + -1 * 0 = ((w.frame.sideList s).length : ℕ) by ring, rel_at h7]
      simp
    · have k0 : ((w.frame.sideList s).length : ℤ) + 0 + -1 * k = (w.frame.sideList s).length - k := by ring
      rw [h5] at h4
      have := low_succ (x := p.finite j ω) (n := n) (le_refl (stp p ω h m n (.beforeJump i) j)) s
      rw [low_self, sideLen_eq h3, sideLen_eq h4, min_eq_right h6.le] at this
      rw [k0, side_later h1 h2 (Nat.le_succ _) h3 h4 ((AtS.iff h3).1 h8), this]
      constructor
      · exact fun h => .inr ⟨by omega, h, by omega⟩
      · rintro (⟨h, _⟩ | ⟨_, h, _⟩)
        · omega
        · exact h
  · have R : Rise p ω h m n t₀ (.afterJump i) s' := rise_jump Z hn hi ha hj B.anch.cut hlt (J'.mono fun j ⟨c, z, w, h1, h2, h3, h4, h5, h6, h7, h8⟩ => by
      rw [lw_len, lw_len, sideLen_eq h3, sideLen_eq h4, h8 s' hs'])
    obtain ⟨δ, h0, h1⟩ := R.dry B.anch hl (hlt'.mono fun j hj => hj.le)
    refine ⟨δ, h0, ?_⟩
    filter_upwards [h1] with j b c d hc hc' ⟨z, h2, h3⟩
    rcases h3 with ⟨h3, -⟩ | ⟨-, h3⟩
    · omega
    · exact b c d hc' ⟨z, h2, h3⟩
end base

/-- **At a later mark, or after a later requested jump.** -/
theorem Base.point (Z : Sure p ω h m) {t₀ t : MosaicTime} (B : Base p ω h m S n t₀) (ht : IsCut h n t) (hl : Live p ω h m n t) (hlt : ∀ᶠ j in atTop, stp p ω h m n t₀ j < stp p ω h m n t j)
    (hT : Plain t ∨ ∃ i, t = .afterJump i) : Point p ω h m S n t := by
  have hn : Here p ω n := B.anch.live.mono fun j ⟨c, _, h, _⟩ => ⟨c, h⟩
  rcases hT with hT | ⟨i, rfl⟩
  · exact point_new Z B.anch hl hlt fun s => rise_plain Z hn B.anch.cut ht hT hlt s
  · obtain ⟨r, hi, ha, hj⟩ : ∃ r, (mosaicRequests h)[i]? = some r ∧ r.address = n ∧ r.isJump = true := by
      obtain ⟨j, hv⟩ := (cut_valid (Z.gen.env.adm.mono fun j hj => hj.2.1) ht).exists
      exact designated_request (hv.2.2 i (by simp))
    exact B.point_after Z hi ha hj (by filter_upwards [hlt, jump_ev Z.gen.env hi ha hj] with j a ⟨_, _, _, _, _, _, _, b, _⟩; omega)

end CriticalFK.P2264
