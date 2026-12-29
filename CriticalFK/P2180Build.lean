import CriticalFK.P2180Shape

/-! P2180: from arcs with tame data to a drawing (`drawn_of`): short arcs are single contacts of the active slot (`NoShort`), long arcs with the same offset are joined (`Straight`), and single contacts are no continuation of an
arc (clause (c) of `Tip`). -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P2180
open I01 P1645 P1647

variable {P : ℕ → ℝ} {S T : ℕ → List (ℕ × ℕ)} {σ : Bool} {d b d' b' : ℕ → ℕ}

theorem Lim.le (hP : Tendsto P atTop atTop) {y y' : ℕ → ℤ} {l l' : ℝ} (h : Lim P y l) (h' : Lim P y' l') (e : ∃ᶠ n in atTop, y n ≤ y' n) : l ≤ l' := by
  by_contra H
  rw [not_le] at H
  exact e ((Lim.lt hP h' h H).mono fun n hn => by omega)

theorem Lim.eq (hP : Tendsto P atTop atTop) {y y' : ℕ → ℤ} {l l' : ℝ} (h : Lim P y l) (h' : Lim P y' l') (e : ∃ᶠ n in atTop, y n = y' n) : l = l' :=
  le_antisymm (Lim.le hP h h' (e.mono fun _ h => h.le)) (Lim.le hP h' h (e.mono fun _ h => h.ge))

theorem Lim.congr {y y' : ℕ → ℤ} {l : ℝ} (h : Lim P y l) (e : ∀ᶠ n in atTop, y n = y' n) : Lim P y' l :=
  Tendsto.congr' (e.mono fun n hn => by rw [hn]) h

theorem Lim.sgn {y : ℕ → ℤ} {l : ℝ} (h : Lim P y l) (σ : Bool) : Lim P (fun n => sg σ * y n) (sg σ * l) := by
  refine (Tendsto.const_mul (sg σ : ℝ) h).congr fun n => ?_
  push_cast; ring

theorem Lim.add {y y' : ℕ → ℤ} {l l' : ℝ} (h : Lim P y l) (h' : Lim P y' l') : Lim P (fun n => y n + y' n) (l + l') := by
  refine (Tendsto.add h h').congr fun n => ?_
  push_cast; ring

theorem Lim.shift (hP : Tendsto P atTop atTop) {y : ℕ → ℤ} {l : ℝ} (h : Lim P y l) (N : ℤ) : Lim P (fun n => y n + N) l := by
  have : Lim P (fun _ => N) 0 := hP.const_div_atTop _
  simpa using h.add this

theorem LongRun.con (R : LongRun P S T σ d b) : ∀ᶠ n in atTop, Con (S n) (T n) (d n) (b n) := by
  obtain ⟨δ,_,h⟩ := R
  filter_upwards [h] with n ⟨lo,hi,h1,h2,_,h4⟩
  obtain ⟨f,h5,h6⟩ := h4 _ h1 h2
  obtain rfl : f = b n := by simpa using h6
  exact h5

/-- Another contact on the same arc. -/
theorem LongRun.along (R : LongRun P S T σ d b) (h : ∀ᶠ n in atTop, ∃ lo hi : ℕ, lo ≤ d n ∧ d n < hi ∧ lo ≤ d' n ∧ d' n < hi ∧ ∀ e, lo ≤ e → e < hi → ∃ f, Con (S n) (T n) e f ∧ (f : ℤ) = b n + sg σ * ((e : ℤ) - d n))
    (h' : ∀ᶠ n in atTop, (b' n : ℤ) = b n + sg σ * ((d' n : ℤ) - d n)) : LongRun P S T σ d' b' := by
  obtain ⟨δ,h0,R⟩ := R
  refine ⟨δ,h0,?_⟩
  filter_upwards [R, h, h'] with n ⟨lo,hi,h1,h2,h3,h4⟩ ⟨lo',hi',k1,k2,k3,k4,k5⟩ e
  refine ⟨min lo lo',max hi hi',by omega,by omega,h3.trans ?_,fun x x1 x2 => ?_⟩
  · have : (hi : ℝ) ≤ (max hi hi' : ℕ) := by exact_mod_cast le_max_left _ _
    have : ((min lo lo' : ℕ) : ℝ) ≤ lo := by exact_mod_cast min_le_left _ _
    linarith
  · obtain ⟨f,f1,f2⟩ : ∃ f, Con (S n) (T n) x f ∧ (f : ℤ) = b n + sg σ * ((x : ℤ) - d n) := by
      by_cases hx : lo ≤ x ∧ x < hi
      · exact h4 x hx.1 hx.2
      · exact k5 x (by omega) (by omega)
    exact ⟨f,f1,by rw [f2, e]; ring⟩

theorem LongRun.congr (R : LongRun P S T σ d b) (h : ∀ᶠ n in atTop, d n = d' n ∧ b n = b' n) : LongRun P S T σ d' b' := by
  obtain ⟨δ,h0,R⟩ := R
  exact ⟨δ,h0,by filter_upwards [R, h] with n k ⟨h1,h2⟩; rw [← h1, ← h2]; exact k⟩

/-- d and b lie on the arc a at the size n. -/
def OnArc (σ : Bool) (a : Tri) (n d b : ℕ) : Prop := a.1 n ≤ d ∧ (d : ℤ) < a.2.1 n ∧ (b : ℤ) = a.2.2 n + sg σ * d

theorem Shape.fam (H : Shape P S T σ) : ∃ (K : (ℕ → ℤ) → Prop) (L : Finset Tri), Cls K ∧ (∀ y, K y → Tame P y) ∧ (∀ a ∈ L, K a.1 ∧ K a.2.1 ∧ K a.2.2) ∧ (∀ᶠ n in atTop, ∀ a ∈ L, a.1 n < a.2.1 n) ∧
    (∀ᶠ n in atTop, ∀ d b : ℕ, Con (S n) (T n) d b ↔ ∃ a ∈ L, OnArc σ a n d b) ∧ ∀ᶠ n in atTop, ∀ a ∈ L, 0 ≤ a.1 n ∧ ∀ d : ℤ, a.1 n ≤ d → d < a.2.1 n → 0 ≤ a.2.2 n + sg σ * d := by
  obtain ⟨-,-,K,C,tm,L,h1,h2⟩ := H
  have ne : ∀ᶠ n in atTop, ∀ a ∈ L.toFinset, (∀ᶠ m in atTop, a.1 m < a.2.1 m) ∨ a.2.1 n ≤ a.1 n := by
    refine (Finset.eventually_all _).2 fun a ha => ?_
    have := h1 a (List.mem_toFinset.1 ha)
    rcases C.le this.2.1 this.1 with h | h
    · exact h.mono fun n h => .inr h
    · exact .of_forall fun n => .inl h
  have key : ∀ᶠ n in atTop, ∀ d b : ℤ, (∃ d' b' : ℕ, Con (S n) (T n) d' b' ∧ (d' : ℤ) = d ∧ (b' : ℤ) = b) ↔ ∃ a ∈ L.toFinset.filter fun a => ∀ᶠ n in atTop, a.1 n < a.2.1 n, a.1 n ≤ d ∧ d < a.2.1 n ∧ b = a.2.2 n + sg σ * d := by
    filter_upwards [ne, h2] with n k1 k2 d b
    rw [k2]
    constructor
    · rintro ⟨a,ha,h3,h4,h5⟩
      refine ⟨a,Finset.mem_filter.2 ⟨List.mem_toFinset.2 ha,?_⟩,h3,h4,h5⟩
      exact (k1 a (List.mem_toFinset.2 ha)).resolve_right (by omega)
    · rintro ⟨a,ha,h3⟩
      exact ⟨a,List.mem_toFinset.1 (Finset.mem_filter.1 ha).1,h3⟩
  have ne' : ∀ᶠ n in atTop, ∀ a ∈ L.toFinset.filter fun a => ∀ᶠ n in atTop, a.1 n < a.2.1 n, a.1 n < a.2.1 n := (Finset.eventually_all _).2 fun a ha => (Finset.mem_filter.1 ha).2
  refine ⟨K,_,C,tm,fun a ha => h1 a (List.mem_toFinset.1 (Finset.mem_filter.1 ha).1),ne',?_,?_⟩
  · filter_upwards [key] with n k d b
    have e : Con (S n) (T n) d b ↔ ∃ d' b' : ℕ, Con (S n) (T n) d' b' ∧ (d' : ℤ) = d ∧ (b' : ℤ) = b := by
      constructor
      · exact fun h => ⟨d,b,h,rfl,rfl⟩
      · rintro ⟨d',b',h,h1,h2⟩
        obtain rfl : d' = d := by exact_mod_cast h1
        obtain rfl : b' = b := by exact_mod_cast h2
        exact h
    rw [e, k]
    rfl
  · filter_upwards [key, ne'] with n k k' a ha
    have hh : ∀ d : ℤ, a.1 n ≤ d → d < a.2.1 n → 0 ≤ d ∧ 0 ≤ a.2.2 n + sg σ * d := fun d h3 h4 => by
      obtain ⟨d',b',-,h5,h6⟩ := (k d _).2 ⟨a,ha,h3,h4,rfl⟩
      omega
    exact ⟨(hh _ le_rfl (k' a ha)).1,fun d h3 h4 => (hh d h3 h4).2⟩

/-- Contacts of one arc lie together in long arcs or not. -/
theorem arc_along {a : Tri} (h1 : ∀ᶠ n in atTop, 0 ≤ a.1 n ∧ ∀ d : ℤ, a.1 n ≤ d → d < a.2.1 n → 0 ≤ a.2.2 n + sg σ * d) (h2 : ∀ᶠ n in atTop, ∀ d b : ℕ, OnArc σ a n d b → Con (S n) (T n) d b)
    (R : LongRun P S T σ d b) (h : ∀ᶠ n in atTop, OnArc σ a n (d n) (b n)) (h' : ∀ᶠ n in atTop, OnArc σ a n (d' n) (b' n)) : LongRun P S T σ d' b' := by
  refine R.along ?_ ?_
  · filter_upwards [h1, h2, h, h'] with n ⟨k0,k1⟩ k2 k3 k4
    refine ⟨(a.1 n).toNat,(a.2.1 n).toNat,by have := k3.1; omega,by have := k3.2.1; omega,by have := k4.1; omega,by have := k4.2.1; omega,fun e e1 e2 => ?_⟩
    have := k1 e (by omega) (by omega)
    refine ⟨(a.2.2 n + sg σ * e).toNat,k2 _ _ ⟨by omega,by omega,by omega⟩,?_⟩
    rw [Int.toNat_of_nonneg this, k3.2.2]; ring
  · filter_upwards [h, h'] with n k3 k4
    rw [k3.2.2, k4.2.2]; ring

theorem ext_min {K : (ℕ → ℤ) → Prop} (C : Cls K) {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (y : ι → ℕ → ℤ) (hy : ∀ a ∈ s, K (y a)) : ∃ a ∈ s, ∀ a' ∈ s, ∀ᶠ n in atTop, y a n ≤ y a' n := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => exact ⟨a,by simp,by simp⟩
  | cons a s h hs ih =>
    obtain ⟨c,h1,h2⟩ := ih fun x hx => hy x (Finset.mem_cons_of_mem hx)
    rcases C.le (hy a (Finset.mem_cons_self _ _)) (hy c (Finset.mem_cons_of_mem h1)) with k | k
    · refine ⟨a,Finset.mem_cons_self _ _,fun x hx => ?_⟩
      rcases Finset.mem_cons.1 hx with rfl | hx
      · exact .of_forall fun _ => le_rfl
      · filter_upwards [k, h2 x hx] with n a b using a.trans b
    · refine ⟨c,Finset.mem_cons_of_mem h1,fun x hx => ?_⟩
      rcases Finset.mem_cons.1 hx with rfl | hx
      · exact k.mono fun n h => h.le
      · exact h2 x hx

end CriticalFK.P2180
