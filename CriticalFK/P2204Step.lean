import CriticalFK.P1886Start

/-! P2204, part 5, one caller of one finite map. `up`: the place on the rim, counted from the source once around. A child has its rim on one side of its mother, and the place on this rim is `up` plus a constant (`kid`);
all slots between two slots which reach the child reach it too. -/
set_option autoImplicit false
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2204
open I01 S08 S03 P799 P873 P872 P1649 P1514
open P865 hiding reqs
open P866 (rim rimPos sgn Steady reqs pairValue AtBirth freshAt sourceAt rightAt)
open P965 (rimLen sideLen)

variable {x : PalmSample} {n a : S12.Address} {v y w : ℕ}

/-- The place on the rim, counted from the source. -/
def up (x : PalmSample) (a : S12.Address) (v : ℕ) : ℤ := rimPos x a v + if rimPos x a v < sourceAt x a then rimLen x a else 0

/-- The place on the rim gives the place on the sides at the start. -/
theorem up_cases (H : Alive x a) (hv : v ∈ rim x a) :
    IsA x a 0 v ∧ up x a v = sourceAt x a ∨ IsT x a 0 v ∧ up x a v = sourceAt x a + sideLen x a 0 .left + 1 ∨
    (∃ g : ℕ, On x a 0 .left g v ∧ up x a v = sourceAt x a + sideLen x a 0 .left - g) ∨ ∃ g : ℕ, On x a 0 .right g v ∧ up x a v = sourceAt x a + sideLen x a 0 .left + 2 + g := by
  obtain ⟨R, T, S, F⟩ := start_of H caller_valid
  obtain ⟨p, hp⟩ := P1805.place_rim hv
  have g1 := F.hT; have g2 := F.hS; have g3 := F.len; have g4 := F.cyc; have g5 := F.lt hp
  unfold up
  rw [(P1805.rim_place hp).2, show sourceAt x a = S from F.src_eq, F.rim_eq]
  rcases F.place hp with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨g, h, h1, h2⟩ | ⟨g, h, h1, h2⟩
  · refine .inr (.inl ⟨h, ?_⟩); split_ifs <;> omega
  · refine .inl ⟨h, ?_⟩; split_ifs <;> omega
  · refine .inr (.inr (.inl ⟨g, h, ?_⟩)); split_ifs <;> omega
  · refine .inr (.inr (.inr ⟨g, h, ?_⟩)); split_ifs <;> omega

theorem per (H : Alive x a) : rimLen x a = sideLen x a 0 .left + sideLen x a 0 .right + 2 := by
  obtain ⟨R, T, S, F⟩ := start_of H caller_valid
  rw [F.rim_eq]; exact_mod_cast F.len

/-- `up` lies in one period. -/
theorem up_range (H : Alive x a) (hv : v ∈ rim x a) : sourceAt x a ≤ up x a v ∧ up x a v < sourceAt x a + rimLen x a := by
  have := per H
  rcases up_cases H hv with ⟨-, h⟩ | ⟨-, h⟩ | ⟨g, h', h⟩ | ⟨g, h', h⟩
  · omega
  · omega
  · have := h'.len; omega
  · have := h'.len; omega

/-- Slots between two slots of one side which reach the child reach it too. -/
theorem kid_between (H : Alive x n) {s T : ℕ} (hT : T ≤ birthStep x n s) {σ : F14.Side} {gy gv gw : ℕ} (hy : On x n T σ gy y) (hw : On x n T σ gw w) (hv : On x n T σ gv v)
    (h1 : gy ≤ gv) (h2 : gv ≤ gw) (ky : y ∈ rim x (child n s)) (kw : w ∈ rim x (child n s)) : v ∈ rim x (child n s) := by
  obtain ⟨d, hd, -⟩ := P1804.caller_of_rim ky
  obtain ⟨e, he, -, h4, h5⟩ := child_rel H ⟨d, hd⟩
  have hT' : ∃ z, mosaicState x n T = some z := hy.imp fun _ h => h.1
  have key : ∀ {u g}, On x n T σ g u → u ∈ rim x (child n s) → ∃ k p, e.step = .bridge σ k ∧ p < k ∧ g < P965.low x n T (birthStep x n s) σ ∧ g = if σ = .left then sideLen x n (birthStep x n s) σ - 1 - p else sideLen x n (birthStep x n s) σ - k + p := by
    intro u g hu ku
    obtain ⟨p, hp⟩ := P1805.place_rim ku
    cases hs : e.step with
    | face τ r => exact (h4 τ r hs T u hp.lies (hu.bd H)).elim
    | bridge τ k =>
      obtain ⟨-, -, -, k2⟩ := h5 τ k hs
      obtain ⟨k3, k4⟩ := (k2 p u).1 hp
      obtain ⟨o1, o2⟩ := k4.old H hT hT'
      have o3 := o1.1 (hu.bd H)
      obtain ⟨rfl, e⟩ := hu.uniq H (o2 o3)
      exact ⟨k, p, rfl, k3, by omega, e⟩
  obtain ⟨k, p, hs, a1, a2, a3⟩ := key hy ky
  obtain ⟨k', p', hs', b1, b2, b3⟩ := key hw kw
  rw [hs] at hs'
  cases hs'
  obtain ⟨k1, -, -, k2⟩ := h5 σ k hs
  have hb : ∃ z, mosaicState x n (birthStep x n s) = some z := state_some H (List.getElem?_eq_some_iff.1 he).1.le
  have hO := hv.new H hT hb (by omega)
  refine (P1805.rim_place ((k2 (if σ = .left then sideLen x n (birthStep x n s) σ - 1 - gv else gv + k - sideLen x n (birthStep x n s) σ) v).2 ⟨?_, ?_⟩)).1
  · split_ifs at a3 b3 ⊢ <;> omega
  · convert hO using 1
    split_ifs at a3 b3 ⊢ <;> omega

/-- **From the rim to the rim of a child.** -/
theorem kid (H : Alive x a) (s : ℕ) : ∃ (σ : F14.Side) (C : ℤ), (∀ v, v ∈ rim x a → v ∈ rim x (child a s) → (∃ g, On x a 0 σ g v) ∧ rimPos x (child a s) v = up x a v + C) ∧
    ∀ y w v, v ∈ rim x a → y ∈ rim x a → w ∈ rim x a → y ∈ rim x (child a s) → w ∈ rim x (child a s) → up x a y ≤ up x a v → up x a v ≤ up x a w → v ∈ rim x (child a s) := by
  by_cases hex : ∃ v, v ∈ rim x a ∧ v ∈ rim x (child a s)
  swap
  · exact ⟨.left, 0, fun v h1 h2 => (hex ⟨v, h1, h2⟩).elim, fun y _ _ _ h _ h' => (hex ⟨y, h, h'⟩).elim⟩
  obtain ⟨v0, h1, h2⟩ := hex
  obtain ⟨e, σ, k, g, he, hs, -, -⟩ := P1804.bridge_slot H (P1805.rim_bd h1) h2 (Nat.zero_le _)
  have key : ∀ v, v ∈ rim x a → v ∈ rim x (child a s) → ∃ g, On x a 0 σ g v ∧ rimPos x (child a s) v = if σ = .left then (sideLen x a (birthStep x a s) σ : ℤ) - 1 - g else (g : ℤ) - sideLen x a (birthStep x a s) σ + k := by
    intro v h3 h4
    obtain ⟨e', σ', k', g', he', hs', h5, h6⟩ := P1804.bridge_slot H (P1805.rim_bd h3) h4 (Nat.zero_le _)
    cases he.symm.trans he'
    rw [hs] at hs'
    cases hs'
    exact ⟨g', h5, h6⟩
  -- heights and `up`
  have hh : ∀ v, v ∈ rim x a → ∀ g, On x a 0 σ g v → up x a v = if σ = .left then (sourceAt x a + sideLen x a 0 .left - g : ℤ) else sourceAt x a + sideLen x a 0 .left + 2 + g := by
    intro v h3 g hg
    rcases up_cases H h3 with ⟨h, -⟩ | ⟨h, -⟩ | ⟨g', h, h'⟩ | ⟨g', h, h'⟩
    · exact (hg.not_a H h).elim
    · exact (hg.not_t H h).elim
    · obtain ⟨rfl, rfl⟩ := hg.uniq H h; simpa using h'
    · obtain ⟨rfl, rfl⟩ := hg.uniq H h; simpa using h'
  refine ⟨σ, if σ = .left then (sideLen x a (birthStep x a s) σ : ℤ) - 1 - sourceAt x a - sideLen x a 0 .left else -(sideLen x a (birthStep x a s) σ : ℤ) + k - sourceAt x a - sideLen x a 0 .left - 2, fun v h3 h4 => ?_, ?_⟩
  · obtain ⟨g, h5, h6⟩ := key v h3 h4
    refine ⟨⟨g, h5⟩, ?_⟩
    rw [h6, hh v h3 g h5]
    split_ifs <;> ring
  · intro y w v hv hy hw ky kw l1 l2
    obtain ⟨gy, oy, -⟩ := key y hy ky
    obtain ⟨gw, ow, -⟩ := key w hw kw
    have ey := hh y hy gy oy
    have ew := hh w hw gw ow
    have ly := oy.len
    have lw := ow.len
    obtain ⟨gv, ov, hm⟩ : ∃ gv, On x a 0 σ gv v ∧ (gy ≤ gv ∧ gv ≤ gw ∨ gw ≤ gv ∧ gv ≤ gy) := by
      have hr := up_range H hv
      have hp := per H
      rcases up_cases H hv with ⟨-, h'⟩ | ⟨-, h'⟩ | ⟨g', h, h'⟩ | ⟨g', h, h'⟩ <;> cases σ <;> simp only [reduceCtorEq, ite_true, ite_false] at ey ew
      · omega
      · omega
      · omega
      · omega
      · exact ⟨g', h, by omega⟩
      · have := h.len; omega
      · omega
      · exact ⟨g', h, by omega⟩
    rcases hm with ⟨m1, m2⟩ | ⟨m1, m2⟩
    · exact kid_between H (Nat.zero_le _) oy ow ov m1 m2 ky kw
    · exact kid_between H (Nat.zero_le _) ow oy ov m1 m2 kw ky

end CriticalFK.P2204
