import CriticalFK.P1647Track
import CriticalFK.P1647Fam

/-! P2254, for `P2180.Gap1`: finitely many arcs with a property of their two ends (`Runs`), and the labels of a list on a side which is prolonged by
the target (`Ext`): at a later state, at the start, at the rim of a child. One sample. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P2254
open I01 S08 S03 P799 P961 P965 P872 P1647

/-! ### Arcs -/

/-- Finitely many arcs `d = c + τ h` over `lo ≤ h < hi`, with `Q lo hi`. -/
def Runs (Q : (ℕ → ℤ) → (ℕ → ℤ) → Prop) (τ : ℤ) (R : ℕ → ℤ → ℤ → Prop) : Prop :=
  ∃ L : List Tri, (∀ a ∈ L, Q a.1 a.2.1) ∧ ∀ᶠ j in atTop, ∀ h d : ℤ, R j h d ↔ ∃ a ∈ L, a.1 j ≤ h ∧ h < a.2.1 j ∧ d = a.2.2 j + τ * h

variable {Q Q' : (ℕ → ℤ) → (ℕ → ℤ) → Prop} {τ : ℤ} {R R' : ℕ → ℤ → ℤ → Prop}

theorem Runs.congr (h : Runs Q τ R) (e : ∀ᶠ j in atTop, ∀ h d, R j h d ↔ R' j h d) : Runs Q τ R' := by
  obtain ⟨L, h1, h2⟩ := h
  exact ⟨L, h1, by filter_upwards [h2, e] with j a b h d; rw [← b, a]⟩

theorem Runs.none (e : ∀ᶠ j in atTop, ∀ h d, ¬ R j h d) : Runs Q τ R := ⟨[], by simp, by filter_upwards [e] with j a h d; simp [a]⟩

theorem Runs.one {lo hi c : ℕ → ℤ} (h1 : Q lo hi) (e : ∀ᶠ j in atTop, ∀ h d, R j h d ↔ lo j ≤ h ∧ h < hi j ∧ d = c j + τ * h) : Runs Q τ R :=
  ⟨[(lo, hi, c)], by simp [h1], by filter_upwards [e] with j a h d; simp [a]⟩

theorem Runs.or (h : Runs Q τ R) (h' : Runs Q τ R') : Runs Q τ fun j h d => R j h d ∨ R' j h d := by
  obtain ⟨L, h1, h2⟩ := h
  obtain ⟨L', h1', h2'⟩ := h'
  refine ⟨L ++ L', fun a ha => (List.mem_append.1 ha).elim (h1 a) (h1' a), ?_⟩
  filter_upwards [h2, h2'] with j a b h d
  rw [a, b]
  simp only [List.mem_append, or_and_right, exists_or]

theorem Runs.map {τ' : ℤ} (h : Runs Q τ R) (f : Tri → Tri) (hf : ∀ a, Q a.1 a.2.1 → Q' (f a).1 (f a).2.1)
    (e : ∀ j, ∀ L : List Tri, (∀ h d, R j h d ↔ ∃ a ∈ L, a.1 j ≤ h ∧ h < a.2.1 j ∧ d = a.2.2 j + τ * h) →
      ∀ h d, R' j h d ↔ ∃ a ∈ L, (f a).1 j ≤ h ∧ h < (f a).2.1 j ∧ d = (f a).2.2 j + τ' * h) : Runs Q' τ' R' := by
  obtain ⟨L, h1, h2⟩ := h
  refine ⟨L.map f, ?_, ?_⟩
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    exact hf b (h1 b hb)
  · filter_upwards [h2] with j a h d
    rw [e j L a h d]
    simp only [List.mem_map, exists_exists_and_eq_and]

/-- The places below `w`. -/
theorem Runs.lt {w : ℕ → ℤ} (h : Runs Q τ R) (hQ : ∀ lo hi, Q lo hi → Q' lo fun j => min (hi j) (w j)) : Runs Q' τ fun j h d => R j h d ∧ h < w j :=
  h.map (fun a => (a.1, fun j => min (a.2.1 j) (w j), a.2.2)) (fun a h1 => hQ _ _ h1) fun j L e h d => by
    rw [e]; constructor
    · rintro ⟨⟨a, ha, h1, h2, h3⟩, h4⟩; exact ⟨a, ha, h1, lt_min h2 h4, h3⟩
    · rintro ⟨a, ha, h1, h2, h3⟩; exact ⟨⟨a, ha, h1, h2.trans_le (min_le_left _ _), h3⟩, h2.trans_le (min_le_right _ _)⟩

/-- The places `u + h` with `v ≤ h < w`. -/
theorem Runs.fwd {u v w : ℕ → ℤ} (h : Runs Q τ R) (hQ : ∀ lo hi, Q lo hi → Q' (fun j => max (lo j - u j) (v j)) fun j => min (hi j - u j) (w j)) :
    Runs Q' τ fun j h d => (R j (u j + h) d ∧ v j ≤ h) ∧ h < w j :=
  h.map (fun a => (fun j => max (a.1 j - u j) (v j), fun j => min (a.2.1 j - u j) (w j), fun j => a.2.2 j + τ * u j)) (fun a h1 => hQ _ _ h1) fun j L e h d => by
    rw [e]
    constructor
    · rintro ⟨⟨⟨a, ha, h1, h2, h3⟩, h4⟩, h5⟩
      exact ⟨a, ha, max_le (by omega) h4, lt_min (by omega) h5, by dsimp only; rw [h3]; ring⟩
    · rintro ⟨a, ha, h1, h2, h3⟩
      dsimp only at h1 h2 h3
      exact ⟨⟨⟨a, ha, by omega, by omega, by rw [h3]; ring⟩, by omega⟩, by omega⟩

/-- The places `u - h` with `v ≤ h < w`. -/
theorem Runs.bwd {u v w : ℕ → ℤ} (h : Runs Q τ R) (hQ : ∀ lo hi, Q lo hi → Q' (fun j => max (u j - hi j + 1) (v j)) fun j => min (u j - lo j + 1) (w j)) :
    Runs Q' (-τ) fun j h d => (R j (u j - h) d ∧ v j ≤ h) ∧ h < w j :=
  h.map (fun a => (fun j => max (u j - a.2.1 j + 1) (v j), fun j => min (u j - a.1 j + 1) (w j), fun j => a.2.2 j + τ * u j)) (fun a h1 => hQ _ _ h1) fun j L e h d => by
    rw [e]
    constructor
    · rintro ⟨⟨⟨a, ha, h1, h2, h3⟩, h4⟩, h5⟩
      exact ⟨a, ha, max_le (by omega) h4, lt_min (by omega) h5, by dsimp only; rw [h3]; ring⟩
    · rintro ⟨a, ha, h1, h2, h3⟩
      dsimp only at h1 h2 h3
      exact ⟨⟨⟨a, ha, by omega, by omega, by rw [h3]; ring⟩, by omega⟩, by omega⟩

/-! ### Sides with their target -/

/-- The labels of `S` on the side `s`, the target in front of it at the place 0: the height `k` has the place `k + 1`. -/
def Ext (b : SlotFrame) (s : F14.Side) (S : List (ℕ × ℕ)) (k d : ℤ) : Prop := (k = 0 ∧ Has S b.target d) ∨ Rel (b.sideList s) S (k - 1) d

theorem rel_nonneg {l : List ℕ} {S} {h d : ℤ} (H : Rel l S h d) : 0 ≤ h ∧ h < l.length := by
  obtain ⟨p, rfl, h⟩ := H.nat; omega

variable {x : PalmSample} {n : S12.Address} {c : FanCaller (ST1.representative x.2.1.1.1)}

theorem ext_later (hc : mosaicCaller x n = some c) (h0 : 0 < (mosaicTrace x n).length) {S : List (ℕ × ℕ)} {l l' : ℕ} (hl : l ≤ l') {z w}
    (hz : mosaicState x n l = some z) (hw : mosaicState x n l' = some w) (hS : OldBoundary (Lb S) z.disk) (s : F14.Side) (k d : ℤ) :
    Ext w.frame s S k d ↔ Ext z.frame s S k d ∧ k < low x n l l' s + 1 := by
  unfold Ext
  rw [side_later hc h0 hl hz hw hS, target_later hc hz hw]
  constructor
  · rintro (⟨rfl, h⟩ | ⟨h, h'⟩)
    · exact ⟨.inl ⟨rfl, h⟩, by omega⟩
    · exact ⟨.inr h, by omega⟩
  · rintro ⟨h | h, h'⟩
    · exact .inl h
    · exact .inr ⟨h, by omega⟩

theorem ext_start {B : List ℕ} {z} (R : Rim x n B z) {S : List (ℕ × ℕ)} (k d : ℤ) :
    (Ext z.frame .right S k d ↔ (((Rel B S (targetAt x n + k) d) ∧ 0 ≤ k) ∧ k < sideLen x n 0 .right + 1) ∨
      ((Rel B S (targetAt x n - rimLen x n + k) d) ∧ 0 ≤ k) ∧ k < sideLen x n 0 .right + 1) ∧
    (Ext z.frame .left S k d ↔ (((Rel B S (targetAt x n - k) d) ∧ 0 ≤ k) ∧ k < sideLen x n 0 .left + 1) ∨
      ((Rel B S (targetAt x n + rimLen x n - k) d) ∧ 0 ≤ k) ∧ k < sideLen x n 0 .left + 1) := by
  have hN := R.len
  have hT := R.target
  have no : ∀ {y : ℤ}, (y < 0 ∨ rimLen x n ≤ y) → ¬ Rel B S y d := fun {y} hy h => by have := rel_nonneg h; omega
  unfold Ext
  rw [R.start_side, R.start_side, R.start_target]
  simp only [pos]
  constructor
  · by_cases h0 : k = 0
    · subst h0
      simp only [true_and, add_zero]
      constructor
      · rintro (h | ⟨⟨-, h⟩, -⟩)
        · exact .inl ⟨⟨h, le_rfl⟩, by omega⟩
        · omega
      · rintro (⟨⟨h, -⟩, -⟩ | ⟨⟨h, -⟩, -⟩)
        · exact .inl h
        · exact (no (by omega) h).elim
    · simp only [h0, false_and, false_or]
      rw [show targetAt x n + 1 + (k - 1) = targetAt x n + k by ring, show targetAt x n - rimLen x n + k = targetAt x n + k - rimLen x n by ring]
      constructor
      · rintro ⟨⟨h | h | h, h1⟩, h2⟩
        · exact .inl ⟨⟨h, by omega⟩, by omega⟩
        · exact (no (by omega) h).elim
        · exact .inr ⟨⟨h, by omega⟩, by omega⟩
      · rintro (⟨⟨h, h1⟩, h2⟩ | ⟨⟨h, h1⟩, h2⟩)
        · exact ⟨⟨.inl h, by omega⟩, by omega⟩
        · exact ⟨⟨.inr (.inr h), by omega⟩, by omega⟩
  · by_cases h0 : k = 0
    · subst h0
      simp only [true_and, sub_zero]
      constructor
      · rintro (h | ⟨⟨-, h⟩, -⟩)
        · exact .inl ⟨⟨h, le_rfl⟩, by omega⟩
        · omega
      · rintro (⟨⟨h, -⟩, -⟩ | ⟨⟨h, -⟩, -⟩)
        · exact .inl h
        · exact (no (by omega) h).elim
    · simp only [h0, false_and, false_or]
      rw [show targetAt x n - 1 - (k - 1) = targetAt x n - k by ring, show targetAt x n + rimLen x n - k = targetAt x n - k + rimLen x n by ring]
      constructor
      · rintro ⟨⟨h | h | h, h1⟩, h2⟩
        · exact .inl ⟨⟨h, by omega⟩, by omega⟩
        · exact .inr ⟨⟨h, by omega⟩, by omega⟩
        · exact (no (by omega) h).elim
      · rintro (⟨⟨h, h1⟩, h2⟩ | ⟨⟨h, h1⟩, h2⟩)
        · exact ⟨⟨.inl h, by omega⟩, by omega⟩
        · exact ⟨⟨.inr (.inl h), by omega⟩, by omega⟩

/-- The rim of a bridge child in places of the side which is cut, `H` the length of this side. -/
theorem ext_child {k : ℕ} {y : FiniteSample k} {z e} (he : IsPeelEvent y z e) {s : F14.Side} {j : ℕ} (hs : e.step = .bridge s j) (hj : j + 2 ≤ (z.frame.sideList s).length)
    (S : List (ℕ × ℕ)) (q d : ℤ) : Rel e.child.boundary S q d ↔ match s with
      | .left => (Ext z.frame .left S ((z.frame.sideList .left).length - q) d ∧ 0 ≤ q) ∧ q < j
      | .right => (Ext z.frame .right S ((z.frame.sideList .right).length - j + 1 + q) d ∧ 0 ≤ q) ∧ q < j := by
  rw [child_rel he hs]
  unfold Ext
  cases s with
  | left =>
    simp only [P1647.start, dir]
    refine and_congr_left fun h1 => and_congr_left fun h2 => ?_
    rw [or_iff_right (by rintro ⟨h, -⟩; omega), show ((z.frame.sideList .left).length : ℤ) - 1 + -1 * q = (z.frame.sideList .left).length - q - 1 by ring]
  | right =>
    simp only [P1647.start, dir]
    refine and_congr_left fun h1 => and_congr_left fun h2 => ?_
    rw [or_iff_right (by rintro ⟨h, -⟩; omega), show ((z.frame.sideList .right).length : ℤ) - j + 1 * q = (z.frame.sideList .right).length - j + 1 + q - 1 by ring]

/-- The labels created by a sweep. -/
theorem ext_sweep (hc : mosaicCaller x n = some c) (h0 : 0 < (mosaicTrace x n).length) {l r : ℕ} (hl : l ≤ r) {z w} (hz : mosaicState x n l = some z)
    (hw : mosaicState x n r = some w) (s0 : F14.Side) {S : List (ℕ × ℕ)} (hS : S = (sideLabels w.frame s0).filter fun a => a.1 ∉ z.disk.boundary) (s : F14.Side) (k d : ℤ) :
    Ext w.frame s S k d ↔ s = s0 ∧ low x n l r s0 + 1 ≤ k ∧ k < sideLen x n r s0 + 1 ∧ d = sideLen x n r s0 + 1 + -1 * k := by
  obtain ⟨-, h1, -, h2⟩ := sweep_side hc h0 hl hz hw s0 hS
  unfold Ext
  rw [or_iff_right (fun h => h2 d h.2), h1]
  refine and_congr_right fun _ => ⟨fun h => ⟨by omega, by omega, by omega⟩, fun h => ⟨by omega, by omega, by omega⟩⟩

end CriticalFK.P2254
