import CriticalFK.P388Split

/-! The split of the cycle of `r` after its first `j + 1` darts, for `j + 1` less than the length. -/
noncomputable section
open scoped Classical
open Function (minimalPeriod)
namespace CriticalFK.P388
open P72

theorem period_semiconj {α β : Type} {f : α → α} {g : β → β} {p : α → β}
    (hp : Function.Injective p) (h : ∀ a, p (f a) = g (p a)) (a : α) :
    minimalPeriod f a = minimalPeriod g (p a) := by
  rw [Function.minimalPeriod_eq_minimalPeriod_iff]
  intro n
  have h1 : p (f^[n] a) = g^[n] (p a) := (Function.Semiconj.iterate_right (f := p) h n) a
  change f^[n] a = a ↔ g^[n] (p a) = p a
  rw [← h1, hp.eq_iff]

section
variable {D : Type} (σ : Equiv.Perm D) (r : D) (j : ℕ)

def cx : D := σ^[j] r
def cy : D := σ.symm r
def cS (a : D) : Prop := ∃ k ≤ j, σ^[k] r = a

theorem s_cy : σ (cy σ r) = r := σ.apply_symm_apply r
theorem s_cx : σ (cx σ r j) = σ^[j + 1] r := (Function.iterate_succ_apply' _ _ _).symm

variable {j} (hj : j + 1 < minimalPeriod σ r)
include hj

theorem it_inj {k l : ℕ} (hk : k ≤ j + 1) (hl : l ≤ j + 1) (h : σ^[k] r = σ^[l] r) : k = l :=
  Function.iterate_injOn_Iio_minimalPeriod (f := σ) (x := r)
    (Set.mem_Iio.2 (hk.trans_lt hj)) (Set.mem_Iio.2 (hl.trans_lt hj)) h

theorem it_ne_cy {k : ℕ} (hk : k ≤ j) : σ^[k] r ≠ cy σ r := by
  intro h
  have h1 : σ^[k + 1] r = σ^[0] r := by
    rw [Function.iterate_succ_apply', h, s_cy]; rfl
  have := it_inj σ r hj (by omega) (by omega) h1
  omega

theorem cxy : cx σ r j ≠ cy σ r := it_ne_cy σ r hj le_rfl

omit hj in
theorem cS_x : cS σ r j (cx σ r j) := ⟨j, le_rfl, rfl⟩
theorem cS_sx : ¬ cS σ r j (σ (cx σ r j)) := by
  rintro ⟨k, hk, h⟩
  rw [s_cx] at h
  have := it_inj σ r hj (by omega) le_rfl h
  omega
theorem cS_y : ¬ cS σ r j (cy σ r) := by
  rintro ⟨k, hk, h⟩; exact it_ne_cy σ r hj hk h
omit hj in
theorem cS_sy : cS σ r j (σ (cy σ r)) := ⟨0, Nat.zero_le _, (s_cy σ r).symm⟩
omit hj in
theorem cS_step (a : D) (hx : a ≠ cx σ r j) (hy : a ≠ cy σ r) :
    cS σ r j a ↔ cS σ r j (σ a) := by
  constructor
  · rintro ⟨k, hk, rfl⟩
    have : k ≠ j := by rintro rfl; exact hx rfl
    exact ⟨k + 1, by omega, Function.iterate_succ_apply' _ _ _⟩
  · rintro ⟨k, hk, h⟩
    cases k with
    | zero => exact absurd (by rw [cy, Equiv.eq_symm_apply]; exact h.symm) hy
    | succ k =>
      rw [Function.iterate_succ_apply'] at h
      exact ⟨k, by omega, σ.injective h⟩

omit hj in
theorem quot_it (φ : Equiv.Perm D) (P : D → Prop) (k : ℕ) :
    Quot.mk (gen σ φ P) r = Quot.mk _ (σ^[k] r) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [ih, Function.iterate_succ_apply']; exact Quot.sound (Or.inl rfl)

omit hj in
theorem quot_y (φ : Equiv.Perm D) (P : D → Prop) :
    Quot.mk (gen σ φ P) (cy σ r) = Quot.mk _ r :=
  Quot.sound (Or.inl (s_cy σ r))

theorem spl_it {k : ℕ} (hk : k ≤ j) :
    (spl σ (cx σ r j) (cy σ r))^[k] (.inl r) = .inl (σ^[k] r) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih (by omega), spl_ne, Function.iterate_succ_apply']
    · intro h
      have := it_inj σ r hj (by omega) (by omega) h
      omega
    · exact it_ne_cy σ r hj (by omega)

theorem spl_e : spl σ (cx σ r j) (cy σ r) (.inr false) = .inl r := by
  rw [spl_false σ (cxy σ r hj), s_cy]

/-- The old root keeps `j + 2` darts. -/
theorem spl_period : minimalPeriod (spl σ (cx σ r j) (cy σ r)) (.inl r) = j + 2 := by
  have h1 : (spl σ (cx σ r j) (cy σ r))^[j + 1] (.inl r) = .inr false := by
    rw [Function.iterate_succ_apply', spl_it σ r hj le_rfl]; exact spl_x σ (cxy σ r hj)
  have h2 : Function.IsPeriodicPt (spl σ (cx σ r j) (cy σ r)) (j + 2) (.inl r) := by
    change (spl σ (cx σ r j) (cy σ r))^[j + 2] (.inl r) = .inl r
    rw [Function.iterate_succ_apply', h1, spl_e σ r hj]
  refine le_antisymm (h2.minimalPeriod_le (by omega)) ?_
  by_contra hlt
  have hpos := h2.minimalPeriod_pos (by omega)
  have h3 := Function.iterate_minimalPeriod (f := spl σ (cx σ r j) (cy σ r)) (x := .inl r)
  generalize minimalPeriod (spl σ (cx σ r j) (cy σ r)) (.inl r) = m at *
  by_cases hm : m = j + 1
  · rw [hm, h1] at h3; cases h3
  · rw [spl_it σ r hj (by omega)] at h3
    have := it_inj σ r hj (k := m) (l := 0) (by omega) (by omega) (Sum.inl.inj h3)
    omega

variable (φ : Equiv.Perm D) (P : D ⊕ Bool → Prop)

def cycleCluster (h : P (.inr false)) :
    Quot (gen (spl σ (cx σ r j) (cy σ r)) (sumFlip φ) P) ≃
      Quot (gen σ φ (fun a => P (.inl a))) :=
  splCluster σ (cxy σ r hj) φ P h ((quot_it σ r φ _ j).symm.trans (quot_y σ r φ _).symm)

def cycleVertex (hP : ∀ a, ¬ P a) :
    Quot (gen (spl σ (cx σ r j) (cy σ r)) (sumFlip φ) P) ≃
      Option (Quot (gen σ φ (fun a => P (.inl a)))) :=
  splVertex σ (cxy σ r hj) φ P hP (cS σ r j) (cS_x σ r) (cS_sx σ r hj) (cS_y σ r hj)
    (cS_sy σ r) (cS_step σ r)
    (by
      rintro a ⟨k, hk, rfl⟩
      rw [← spl_it σ r hj hk]
      have h1 : ∀ k, Quot.mk (gen (spl σ (cx σ r j) (cy σ r)) (sumFlip φ) P) (.inl r) =
          Quot.mk _ ((spl σ (cx σ r j) (cy σ r))^[k] (.inl r)) := quot_it _ _ (sumFlip φ) P
      have h2 : Quot.mk (gen (spl σ (cx σ r j) (cy σ r)) (sumFlip φ) P) (.inr false) =
          Quot.mk _ (.inl r) := Quot.sound (Or.inl (spl_e σ r hj))
      exact h2.trans (h1 k))
    (by
      rintro a ⟨k, hk, rfl⟩
      exact (quot_y σ r φ _).trans (quot_it σ r φ _ k))

omit hj in
/-- The old rotation is read from the split one by jumping over the new edge. -/
def jump (s : Equiv.Perm (D ⊕ Bool)) : D ⊕ Bool → D ⊕ Bool
  | .inl b => .inl b
  | .inr b => s (.inr !b)

theorem jump_spl (a : D) : jump (spl σ (cx σ r j) (cy σ r)) (spl σ (cx σ r j) (cy σ r) (.inl a)) =
    .inl (σ a) := by
  by_cases hx : a = cx σ r j
  · subst hx; rw [spl_x σ (cxy σ r hj)]; exact spl_true σ
  · by_cases hy : a = cy σ r
    · subst hy; rw [spl_y σ]; exact spl_false σ (cxy σ r hj)
    · rw [spl_ne σ hx hy]; rfl
end
end CriticalFK.P388
