import CriticalFK.P1492Ring

/-! P1492: one walk of polygons. Where a slot of a later polygon comes from: it is an old slot with the same
label, or the base of a triangle which was exposed or cut off on the way. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1492
open I01 S03 ST1 P490 P506 P1487

variable {n : ℕ+} {M : ST1.Decorated n}

/-- The flag is used by the step from `T` to `E`. -/
def Own (T E : EmbeddedDisk M) (t : Flag n) : Prop := .inl t ∈ range T.dart ∧ .inl t ∉ range E.dart

/-- Change of the number of a slot. -/
def lft (g : F14.Step) : ℤ := if g.side = .left then g.increment else 0

theorem FaceAt.newTri {T C E E₀ : EmbeddedDisk M} {k : ℕ} {w : List Bool} {rt : Bool → TutteSide M}
    {lk : Fin w.length × Bool → TutteSide M} (h : FaceAt T C E₀ k w rt lk) (rE : range E.dart = range E₀.dart) {m : ℕ} (hm : m + 1 < k)
    {s} (hs : sd E₀ m = some s) : ∃ t, bs M t = s ∧ Own T E t := by
  obtain ⟨i, hi, hc⟩ := ct_surj (w := w) (b := true) (c := m + 1) (by rw [h.countT]; exact hm)
  have g1 := h.baseE i hi (by omega)
  rw [hc, Nat.add_sub_cancel, hs] at g1
  obtain ⟨t, ht⟩ := h.inl (i, true)
  refine ⟨t, ?_, ht ▸ h.lkT _, by rw [rE]; exact ht ▸ h.lkE _⟩
  rw [Option.some.inj g1]; exact (h.tri ht).2.1.symm

/-- **Slots of the next polygon.** -/
theorem slot_from {T C E : EmbeddedDisk M} {g : F14.Step} (hT : DiskGeometry T) (h : EmbeddedStep T g C E) {j : ℕ} {s}
    (hj : j < E.filling.1) (hs : sd E j = some s) :
    ((∃ t, bs M t = s ∧ Own T E t) ∧ ∀ i : ℕ, 1 ≤ i → i < T.filling.1 → (j : ℤ) ≠ i + lft g) ∨
    ∃ i : ℕ, 1 ≤ i ∧ i < T.filling.1 ∧ sd T i = some s ∧ ((j : ℤ) = i + lft g ∨ j = 0 ∧ i = E.filling.1 ∧ g.side = .right) := by
  rcases g with ⟨_ | _, q⟩ | ⟨sd', runs⟩
  · obtain ⟨rfl, h⟩ := h
    obtain ⟨rt, h1⟩ := bridge_at hT h
    have p := h1.per
    refine .inr ⟨C.filling.1 + 2 + j, by omega, by omega, (h1.right j hj).trans hs, .inl ?_⟩
    simp only [lft, F14.Step.side, F14.Step.increment, ite_true]; push_cast; ring
  · obtain ⟨rfl, D, hr, h⟩ := h
    obtain ⟨rt, h1⟩ := bridge_at hT h
    obtain ⟨-, a2, -, a3⟩ := reroot_sd hr
    have p := h1.per
    have l := h1.left
    rw [← a2] at p l a3
    have h3 := a3 j hj
    simp only [lft, F14.Step.side, reduceCtorEq, ite_false, add_zero]
    rcases Nat.eq_zero_or_pos j with rfl | h0
    · refine .inr ⟨E.filling.1, by omega, by omega, ?_, .inr ⟨rfl, rfl, trivial⟩⟩
      rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega), ← l _ (by omega), show E.filling.1 - 1 + 1 = E.filling.1 by omega] at h3
      exact h3.symm.trans hs
    · refine .inr ⟨j, h0, by omega, ?_, .inl rfl⟩
      rw [show j + (E.filling.1 - 1) = (j - 1) + E.filling.1 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
        ← l _ (by omega), show j - 1 + 1 = j by omega] at h3
      exact h3.symm.trans hs
  · obtain ⟨D, hr, h⟩ := h
    obtain ⟨rt, lk, h1⟩ := face_at hT h
    have hk := h.1
    obtain ⟨a1, a2, -, a3⟩ := reroot_sd hr
    have p := h1.per
    have o := h1.outer
    rw [← a2] at p
    cases sd'
    · have h3 : sd E j = sd D j := by
        rw [a3 j hj]; simp only [ringRoot, ite_true, Nat.add_zero]; rw [Nat.mod_eq_of_lt (by omega)]
      rw [hs] at h3
      simp only [lft, F14.Step.side, F14.Step.increment, ite_true]
      rcases Nat.lt_or_ge (j + 1) runs.length with g | g
      · exact .inl ⟨h1.newTri a1 g h3.symm, fun i _ _ => by omega⟩
      · refine .inr ⟨j + 2 - runs.length, by omega, by omega, ?_, .inl (by omega)⟩
        have := o (j + 1 - runs.length) (by omega)
        rw [show runs.length - 1 + (j + 1 - runs.length) = j by omega, ← h3] at this
        rw [← this]; congr 1; omega
    · obtain ⟨m, h3, h4⟩ := right_ring_sd hk hr hj
      rw [hs] at h3
      simp only [lft, F14.Step.side, reduceCtorEq, ite_false, add_zero]
      rcases Nat.lt_or_ge (m + 1) runs.length with g | g
      · exact .inl ⟨h1.newTri a1 g h3.symm, fun i _ _ => by omega⟩
      · refine .inr ⟨m + 2 - runs.length, by omega, by omega, ?_, ?_⟩
        · have := o (m + 1 - runs.length) (by omega)
          rw [show runs.length - 1 + (m + 1 - runs.length) = m by omega, ← h3] at this
          rw [← this]; congr 1; omega
        · rcases h4 with h4 | h4 | h4 | h4
          · exact .inl (by omega)
          · exact .inr ⟨by omega, by omega, trivial⟩
          · omega
          · omega

theorem step_sub {T C E : EmbeddedDisk M} {g : F14.Step} (hT : DiskGeometry T) (h : EmbeddedStep T g C E) : range E.dart ⊆ range T.dart := by
  rcases g with ⟨_ | _, q⟩ | ⟨sd', runs⟩
  · obtain ⟨rt, h1⟩ := bridge_at hT h.2
    exact h1.subE
  · obtain ⟨-, D, hr, h⟩ := h
    obtain ⟨rt, h1⟩ := bridge_at hT h
    rw [(reroot_sd hr).1]; exact h1.subD
  · obtain ⟨D, hr, h⟩ := h
    obtain ⟨rt, lk, h1⟩ := face_at hT h
    rw [(reroot_sd hr).1]; exact h1.subE

theorem step_blue {T C E : EmbeddedDisk M} {g : F14.Step} (hT : DiskGeometry T) (h : EmbeddedStep T g C E) : E.blue = T.blue := by
  rcases g with ⟨_ | _, q⟩ | ⟨sd', runs⟩
  · obtain ⟨-, -, -, -, -, -, b2, -⟩ := h
    exact b2
  · obtain ⟨-, D, hr, h⟩ := h
    obtain ⟨-, -, -, -, b1, -, -⟩ := h
    exact hr.2.2.1.trans b1
  · obtain ⟨D, hr, h⟩ := h
    obtain ⟨-, -, -, -, -, -, -, -, b2, -⟩ := h
    exact hr.2.2.1.trans b2

/-- A drawn walk with its two labels. -/
structure Walk (M : ST1.Decorated n) (W : ℕ) (S C : ℕ → EmbeddedDisk M) (g : ℕ → F14.Step) (h f : ℕ → ℤ) : Prop where
  geo : ∀ u ≤ W, DiskGeometry (S u)
  per : ∀ u ≤ W, ((S u).filling.1 : ℤ) = h u - f u + 1
  step : ∀ u < W, EmbeddedStep (S u) (g u) (C u) (S (u+1))
  hs : ∀ u < W, h (u+1) = h u + lft (g u)
  fs : ∀ u < W, f (u+1) = f u - if (g u).side = .right then (g u).increment else 0

namespace Walk
variable {W : ℕ} {S C : ℕ → EmbeddedDisk M} {g : ℕ → F14.Step} {h f : ℕ → ℤ} (w : Walk M W S C g h f)
include w

/-- A triangle with base `s` is used in the times `[u,v)`. -/
theorem prov {u v : ℕ} (huv : u ≤ v) (hv : v ≤ W) : ∀ {j : ℕ} {s}, j < (S v).filling.1 → sd (S v) j = some s →
    (∃ x, u ≤ x ∧ x < v ∧ ∃ t, bs M t = s ∧ Own (S x) (S (x+1)) t) ∨
    ∃ i : ℕ, i < (S u).filling.1 ∧ sd (S u) i = some s ∧ (v = u ∧ i = j ∨ u < v ∧ 1 ≤ i ∧ (1 ≤ j → h v - j = h u - i) ∧
      (j = 0 → h u - i = h v ∨ h u - i = f v - 1)) := by
  induction v, huv using Nat.le_induction with
  | base => exact fun hj hs => .inr ⟨_, hj, hs, .inl ⟨rfl, rfl⟩⟩
  | succ v huv ih =>
    intro j s hj hs
    have e1 := w.hs v hv
    have e2 := w.per (v+1) hv
    rcases slot_from (w.geo v (by omega)) (w.step v hv) hj hs with ⟨h1, -⟩ | ⟨i, h1, h2, h3, h4⟩
    · exact .inl ⟨v, huv, Nat.lt_succ_self v, h1⟩
    · rcases ih (by omega) h2 h3 with ⟨x, a, b, c⟩ | ⟨i', a, b, c⟩
      · exact .inl ⟨x, a, by omega, c⟩
      · have key : h v - i = h u - i' ∧ 1 ≤ i' := by
          rcases c with ⟨rfl, rfl⟩ | ⟨-, c1, c, -⟩
          · exact ⟨rfl, h1⟩
          · exact ⟨c h1, c1⟩
        refine .inr ⟨i', a, b, .inr ⟨by omega, key.2, fun hj => ?_, fun hj => ?_⟩⟩
        · rcases h4 with h4 | ⟨h4, -⟩ <;> omega
        · rcases h4 with h4 | ⟨-, h4, h5⟩
          · left; omega
          · right
            have h6 : lft (g v) = 0 := by simp [lft, h5]
            omega

/-- Slots which keep their label. -/
theorem persist {u v : ℕ} (huv : u ≤ v) (hv : v ≤ W) {L : ℤ} (hL : ∀ x, u ≤ x → x ≤ v → f x ≤ L ∧ L < h x) :
    sd (S v) (h v - L).toNat = sd (S u) (h u - L).toNat := by
  induction v, huv using Nat.le_induction with
  | base => rfl
  | succ v huv ih =>
    rw [← ih (by omega) fun x h1 h2 => hL x h1 (by omega)]
    have a := hL v huv (by omega)
    have b := hL (v+1) (by omega) le_rfl
    have e1 := w.hs v hv
    have e2 := w.per (v+1) hv
    have e3 := w.per v (by omega)
    obtain ⟨s, hs⟩ := sd_exists (S (v+1)) (i := (h (v+1) - L).toNat) (by omega)
    rw [hs]
    rcases slot_from (w.geo v (by omega)) (w.step v hv) (by omega) hs with ⟨-, h1⟩ | ⟨i, h1, h2, h3, h4⟩
    · exact (h1 (h v - L).toNat (by omega) (by omega) (by omega)).elim
    · rw [show (h v - L).toNat = i by omega, h3]

theorem nest {u v : ℕ} (huv : u ≤ v) (hv : v ≤ W) : range (S v).dart ⊆ range (S u).dart := by
  induction v, huv using Nat.le_induction with
  | base => exact subset_rfl
  | succ v huv ih => exact (step_sub (w.geo v (by omega)) (w.step v hv)).trans (ih (by omega))

omit w in
/-- Every flag of the disk has its step, or it stays to the end. -/
theorem owner {u v : ℕ} (huv : u ≤ v) (hv : v ≤ W) {t : Flag n} (ht : .inl t ∈ range (S u).dart) :
    (∃ x, u ≤ x ∧ x < v ∧ Own (S x) (S (x+1)) t) ∨ .inl t ∈ range (S v).dart := by
  induction v, huv using Nat.le_induction with
  | base => exact .inr ht
  | succ v huv ih =>
    rcases ih (by omega) with ⟨x, a, b, c⟩ | h
    · exact .inl ⟨x, a, by omega, c⟩
    · by_cases h1 : .inl t ∈ range (S (v+1)).dart
      · exact .inr h1
      · exact .inl ⟨v, huv, Nat.lt_succ_self v, h, h1⟩

omit w in
/-- The same for the bases. -/
theorem ownerB {u v : ℕ} (huv : u ≤ v) (hv : v ≤ W) {s : TutteSide M} (ht : s ∈ range (S u).dart) :
    (∃ x, u ≤ x ∧ x < v ∧ s ∈ range (S x).dart ∧ s ∉ range (S (x+1)).dart) ∨ s ∈ range (S v).dart := by
  induction v, huv using Nat.le_induction with
  | base => exact .inr ht
  | succ v huv ih =>
    rcases ih (by omega) with ⟨x, a, b, c⟩ | h
    · exact .inl ⟨x, a, by omega, c⟩
    · by_cases h1 : s ∈ range (S (v+1)).dart
      · exact .inr h1
      · exact .inl ⟨v, huv, Nat.lt_succ_self v, h, h1⟩

theorem own_unique {x y : ℕ} (hx : x < W) (hy : y < W) {t : Flag n} (h1 : Own (S x) (S (x+1)) t) (h2 : Own (S y) (S (y+1)) t) : x = y := by
  rcases Nat.lt_trichotomy x y with h | h | h
  · exact (h1.2 (w.nest h hy.le h2.1)).elim
  · exact h
  · exact (h2.2 (w.nest h hx.le h1.1)).elim

end Walk

end CriticalFK.P1492
