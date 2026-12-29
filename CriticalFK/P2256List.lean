import CriticalFK.P2180Build
import CriticalFK.P2254End

/-! P2256, part 7, sequences of lists only: if all contacts of S and T are finitely many arcs over the numbers b of T, each empty or long, and beginning at 0 or far from 0 (`Whole`), then every contact lies in a long arc (`Whole.long`),
and a long arc which comes near the number 0 reaches it (`Whole.tip`). If all contacts have the number 0 there is no long arc (`no_run`). -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P2256
open CriticalFK.P2180 P1647 P1645 P2254

variable {P : ℕ → ℝ} {S T : ℕ → List (ℕ × ℕ)} {σ : Bool}

/-- All contacts, the number 0 included, lie in finitely many arcs over b, each empty or long, which begin at most at 0 or far from 0. -/
def Whole (P : ℕ → ℝ) (S T : ℕ → List (ℕ × ℕ)) : Prop := ∃ τ : ℤ, (τ = 1 ∨ τ = -1) ∧
  Runs (fun lo hi => Clear P (fun j => hi j - lo j) ∧ Clear P lo) τ fun j b d => ∃ d' b' : ℕ, Con (S j) (T j) d' b' ∧ (d' : ℤ) = d ∧ (b' : ℤ) = b

theorem sg_abs (σ : Bool) : sg σ = 1 ∨ sg σ = -1 := by cases σ <;> simp [sg]

theorem LongRun.con {d b : ℕ → ℕ} (h : LongRun P S T σ d b) : ∀ᶠ j in atTop, Con (S j) (T j) (d j) (b j) := by
  obtain ⟨δ, -, h⟩ := h
  filter_upwards [h] with j ⟨lo, hi, h1, h2, _, h3⟩
  obtain ⟨f, h4, h5⟩ := h3 _ h1 h2
  obtain rfl : f = b j := by rw [sub_self, mul_zero, add_zero] at h5; exact_mod_cast h5
  exact h4

/-- The arcs over b, in the orientation σ of the shape. -/
theorem Whole.arcs (hP : Tendsto P atTop atTop) (H : Whole P S T) (h : Shape P S T σ) {d₀ b₀ : ℕ → ℕ} (h₀ : ∀ᶠ j in atTop, Con (S j) (T j) (d₀ j) (b₀ j)) :
    Runs (fun lo hi => Clear P (fun j => hi j - lo j) ∧ Clear P lo) (sg σ) (fun j b d => ∃ d' b' : ℕ, Con (S j) (T j) d' b' ∧ (d' : ℤ) = d ∧ (b' : ℤ) = b) ∧
    ∀ d b : ℕ → ℕ, (∀ᶠ j in atTop, Con (S j) (T j) (d j) (b j)) → LongRun P S T σ d b := by
  obtain ⟨τ, hτ, R⟩ := H
  obtain ⟨L, h1, h2⟩ := id R
  obtain ⟨δ, h3, h4⟩ := least_len hP L fun a ha => (h1 a ha).1
  have e : sg (decide (τ = -1)) = τ := by rcases hτ with rfl | rfl <;> simp [sg]
  have key : ∀ d b : ℕ → ℕ, (∀ᶠ j in atTop, Con (S j) (T j) (d j) (b j)) → LongRun P S T (decide (τ = -1)) d b := fun d b hb => by
    refine ⟨δ, h3, ?_⟩
    rw [e]
    filter_upwards [hb, h2, h4] with j k1 k3 k4
    obtain ⟨a, ha, u1, u2, u3⟩ := (k3 (b j) (d j)).1 ⟨_, _, k1, rfl, rfl⟩
    have k5 := k4 a ha (by omega)
    have arc : ∀ f : ℤ, a.1 j ≤ f → f < a.2.1 j → ∃ d' b' : ℕ, Con (S j) (T j) d' b' ∧ (d' : ℤ) = a.2.2 j + τ * f ∧ (b' : ℤ) = f := fun f v1 v2 =>
      (k3 f _).2 ⟨a, ha, v1, v2, rfl⟩
    obtain ⟨x, -, -, x1, -⟩ := arc (a.1 j) le_rfl (by omega)
    obtain ⟨y, -, -, y1, -⟩ := arc (a.2.1 j - 1) (by omega) (by omega)
    rcases hτ with rfl | rfl
    · refine ⟨x, y + 1, by omega, by omega, ?_, fun e e1 e2 => ?_⟩
      · have : ((y + 1 : ℕ) : ℤ) - x = a.2.1 j - a.1 j := by push_cast; omega
        calc δ * P j ≤ _ := k5
          _ = _ := by rw [← this]; push_cast; ring
      · obtain ⟨d', b', v1, v2, v3⟩ := arc (e - a.2.2 j) (by omega) (by omega)
        obtain rfl : d' = e := by omega
        exact ⟨b', v1, by omega⟩
    · refine ⟨y, x + 1, by omega, by omega, ?_, fun e e1 e2 => ?_⟩
      · have : ((x + 1 : ℕ) : ℤ) - y = a.2.1 j - a.1 j := by push_cast; omega
        calc δ * P j ≤ _ := k5
          _ = _ := by rw [← this]; push_cast; ring
      · obtain ⟨d', b', v1, v2, v3⟩ := arc (a.2.2 j - e) (by omega) (by omega)
        obtain rfl : d' = e := by omega
        exact ⟨b', v1, by omega⟩
  have hs := one_way hP h (key d₀ b₀ h₀)
  rw [hs] at key e
  rw [← e] at R
  exact ⟨R, key⟩

/-- **Every contact lies in a long arc.** -/
theorem Whole.long (hP : Tendsto P atTop atTop) (H : Whole P S T) (h : Shape P S T σ) {d b : ℕ → ℕ} (hb : ∀ᶠ j in atTop, Con (S j) (T j) (d j) (b j)) : LongRun P S T σ d b :=
  (H.arcs hP h hb).2 d b hb

/-- **A long arc which comes near the number 0 reaches it.** -/
theorem Whole.tip (hP : Tendsto P atTop atTop) (H : Whole P S T) (h : Shape P S T σ) {d b : ℕ → ℕ} (hr : LongRun P S T σ d b) (hb : Lim P (fun j => (b j : ℤ)) 0) :
    ∃ d' : ℕ → ℕ, (∀ᶠ j in atTop, (0 : ℤ) = b j + sg σ * ((d' j : ℤ) - d j)) ∧ ∀ᶠ j in atTop, Con (S j) (T j) (d' j) 0 := by
  have hc := hr.con
  obtain ⟨L, h1, h2⟩ := (H.arcs hP h hc).1
  have low : ∀ᶠ j in atTop, ∀ a ∈ L, a.1 j ≤ b j → a.1 j ≤ 0 := by
    clear h2
    induction L with
    | nil => simp
    | cons a L ih =>
      have h4 : ∀ᶠ j in atTop, a.1 j ≤ b j → a.1 j ≤ 0 := by
        rcases (h1 a List.mem_cons_self).2 with k | ⟨c, hc', k⟩
        · exact k.mono fun j hj _ => hj
        · filter_upwards [k.eventually_const_lt (half_lt_self hc'), (show Tendsto _ _ _ from hb).eventually_lt_const (half_pos hc'), hP.eventually_gt_atTop 0] with j k1 k2 k3 k4
          exfalso
          have := k2.trans k1
          rw [div_lt_div_iff_of_pos_right k3] at this
          have : (b j : ℤ) < a.1 j := by exact_mod_cast this
          omega
      filter_upwards [h4, ih fun b hb => h1 b (List.mem_cons_of_mem _ hb)] with j k1 k2 b hb
      rcases List.mem_cons.1 hb with rfl | hb
      exacts [k1, k2 b hb]
  have key : ∀ᶠ j in atTop, ∃ d' : ℕ, Con (S j) (T j) d' 0 ∧ (0 : ℤ) = b j + sg σ * ((d' : ℤ) - d j) := by
    filter_upwards [hc, h2, low] with j k1 k2 k3
    obtain ⟨a, ha, u1, u2, u3⟩ := (k2 (b j) (d j)).1 ⟨_, _, k1, rfl, rfl⟩
    obtain ⟨d', b', v1, v2, v3⟩ := (k2 0 (a.2.2 j + sg σ * 0)).2 ⟨a, ha, k3 a ha u1, by omega, rfl⟩
    obtain rfl : b' = 0 := by omega
    refine ⟨d', v1, ?_⟩
    rw [v2, u3]; rcases sg_abs σ with h | h <;> rw [h] <;> ring
  choose! d' hd using fun j (hj : ∃ d' : ℕ, Con (S j) (T j) d' 0 ∧ (0 : ℤ) = b j + sg σ * ((d' : ℤ) - d j)) => hj
  exact ⟨d', key.mono fun j hj => (hd j hj).2, key.mono fun j hj => (hd j hj).1⟩

/-- Contacts with the number 0 only make no long arc. -/
theorem no_run (hP : Tendsto P atTop atTop) {d b : ℕ → ℕ} (h : LongRun P S T σ d b) (h0 : ∀ᶠ j in atTop, ∀ d b, Con (S j) (T j) d b → b = 0) : False := by
  obtain ⟨δ, h1, h2⟩ := h
  obtain ⟨j, ⟨lo, hi, -, -, h3, h4⟩, h5, h6⟩ := (h2.and (h0.and (hP.eventually_gt_atTop (2 / δ)))).exists
  rw [div_lt_iff₀ h1] at h6
  have : lo + 2 < hi := by
    have : ((lo + 2 : ℕ) : ℝ) < hi := by push_cast; linarith
    exact_mod_cast this
  obtain ⟨f, k1, k2⟩ := h4 lo le_rfl (by omega)
  obtain ⟨g, k3, k4⟩ := h4 (lo + 1) (by omega) (by omega)
  have := h5 _ _ k1
  have := h5 _ _ k3
  subst_vars
  push_cast at k4
  rcases sg_abs σ with h | h <;> rw [h] at k2 k4 <;> omega

/-- In a long arc through (d,b) there is a contact at most one place further, whose number is not 0. -/
theorem LongRun.step (hP : Tendsto P atTop atTop) {d b : ℕ → ℕ} (h : LongRun P S T σ d b) : ∃ e f : ℕ → ℕ, ∀ᶠ j in atTop, Con (S j) (T j) (e j) (f j) ∧ 0 < f j ∧ |(e j : ℤ) - d j| ≤ 1 ∧ (f j : ℤ) = b j + sg σ * ((e j : ℤ) - d j) ∧
    ∃ e' f' : ℕ, Con (S j) (T j) e' f' ∧ 0 < f' ∧ |(e' : ℤ) - e j| = 1 ∧ (f' : ℤ) = f j + sg σ * ((e' : ℤ) - e j) := by
  obtain ⟨δ, h1, h2⟩ := h
  have key : ∀ᶠ j in atTop, ∃ e f : ℕ, Con (S j) (T j) e f ∧ 0 < f ∧ |(e : ℤ) - d j| ≤ 1 ∧ (f : ℤ) = b j + sg σ * ((e : ℤ) - d j) ∧
      ∃ e' f' : ℕ, Con (S j) (T j) e' f' ∧ 0 < f' ∧ |(e' : ℤ) - e| = 1 ∧ (f' : ℤ) = f + sg σ * ((e' : ℤ) - e) := by
    filter_upwards [h2, hP.eventually_gt_atTop (6 / δ)] with j ⟨lo, hi, h3, h4, h5, h6⟩ h7
    rw [div_lt_iff₀ h1] at h7
    have : lo + 6 < hi := by
      have : ((lo + 6 : ℕ) : ℝ) < hi := by push_cast; linarith
      exact_mod_cast this
    have num : ∀ e : ℕ, lo ≤ e → e < hi → ∃ f : ℕ, Con (S j) (T j) e f ∧ (f : ℤ) = b j + sg σ * ((e : ℤ) - d j) := fun e a b => h6 e a b
    -- two neighbours in one direction in which the numbers grow, or the only possible direction
    have go : ∀ (u u' : ℕ), lo ≤ u → u < hi → lo ≤ u' → u' < hi → |(u : ℤ) - d j| ≤ 1 → |(u' : ℤ) - u| = 1 → 0 < (b j : ℤ) + sg σ * ((u : ℤ) - d j) → 0 < (b j : ℤ) + sg σ * ((u' : ℤ) - d j) →
        ∃ e f : ℕ, Con (S j) (T j) e f ∧ 0 < f ∧ |(e : ℤ) - d j| ≤ 1 ∧ (f : ℤ) = b j + sg σ * ((e : ℤ) - d j) ∧ ∃ e' f' : ℕ, Con (S j) (T j) e' f' ∧ 0 < f' ∧ |(e' : ℤ) - e| = 1 ∧ (f' : ℤ) = f + sg σ * ((e' : ℤ) - e) := by
      intro u u' a1 a2 a3 a4 a5 a6 a7 a8
      obtain ⟨f, k1, k2⟩ := num u a1 a2
      obtain ⟨f', k3, k4⟩ := num u' a3 a4
      exact ⟨u, f, k1, by omega, a5, k2, u', f', k3, by omega, a6, by rw [k4, k2]; ring⟩
    -- the ends of the arc have numbers at least 0
    obtain ⟨f₁, -, g1⟩ := num lo le_rfl (by omega)
    obtain ⟨f₂, -, g2⟩ := num (hi - 1) (by omega) (by omega)
    rw [Nat.cast_sub (by omega)] at g2
    push_cast at g2
    have ab : ∀ {x y : ℤ}, x = y + 1 ∨ x = y - 1 → |x - y| = 1 := by rintro x y (rfl | rfl) <;> simp
    have ab' : ∀ {x y : ℤ}, x = y + 1 ∨ x = y - 1 ∨ x = y → |x - y| ≤ 1 := by rintro x y (rfl | rfl | rfl) <;> simp
    rcases sg_abs σ with hs | hs <;> rw [hs] at g1 g2 go ⊢
    · by_cases c1 : d j + 2 < hi
      · exact go (d j + 1) (d j + 2) (by omega) (by omega) (by omega) (by omega) (ab' (by push_cast; omega)) (ab (by push_cast; omega)) (by push_cast; omega) (by push_cast; omega)
      · exact go (d j - 1) (d j - 2) (by omega) (by omega) (by omega) (by omega) (ab' (by omega)) (ab (by omega)) (by omega) (by omega)
    · by_cases c1 : lo + 2 ≤ d j
      · exact go (d j - 1) (d j - 2) (by omega) (by omega) (by omega) (by omega) (ab' (by omega)) (ab (by omega)) (by omega) (by omega)
      · exact go (d j + 1) (d j + 2) (by omega) (by omega) (by omega) (by omega) (ab' (by push_cast; omega)) (ab (by push_cast; omega)) (by push_cast; omega) (by push_cast; omega)
  choose! e f hf using fun j (hj : ∃ e f : ℕ, Con (S j) (T j) e f ∧ 0 < f ∧ |(e : ℤ) - d j| ≤ 1 ∧ (f : ℤ) = b j + sg σ * ((e : ℤ) - d j) ∧
      ∃ e' f' : ℕ, Con (S j) (T j) e' f' ∧ 0 < f' ∧ |(e' : ℤ) - e| = 1 ∧ (f' : ℤ) = f + sg σ * ((e' : ℤ) - e)) => hj
  exact ⟨e, f, key.mono hf⟩

end CriticalFK.P2256
