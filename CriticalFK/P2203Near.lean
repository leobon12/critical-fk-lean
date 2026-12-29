import CriticalFK.P2179Back
import CriticalFK.P2025Defs

/-! P2203, part 1: **from places to labels on a whole window.** Two interfaces which run along rings and are open to the same caller, and whose rims agree up to small changes of the windows (`Close2`), have common labels near every place (`near_labels`); if close common labels have only common labels between them (`P2179.Tight`),
then on every inner window all slots of s are slots of t with ONE shift (`window_of`). `pick_shift`: one sequence of shifts for all inner windows. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2203
open I01 P1548 P2153 P2179

variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {b : Block Ω} {s t : BoundaryPort} {d : S12.Address} {σ : Bool} {o L M α β : ℝ}

/-- The rim of s in a window lies in the rim of t in a slightly larger window. -/
def Close2 (y : RawSurfaceData Ω) (b : Block Ω) (s t : BoundaryPort) (σ : Bool) (o α β : ℝ) : Prop :=
  ∀ φ ψ, α < φ → φ < ψ → ψ < β → ∀ ε : ℝ, 0 < ε → b.rim y s φ ψ ⊆ b.rim y t (low σ o φ ψ - ε) (high σ o φ ψ + ε)

theorem near_labels (hs : Tendsto y.primary.scale atTop atTop) (hl : Labels y b.ω) (hL : Loops y b.ω) (R : Runs y b s d) (R' : Runs y b t d) (r1 : b.Reach y s L) (r2 : b.Reach y t M)
    (h0 : 0 ≤ α) (h1 : β ≤ L) (h2 : 0 ≤ low σ o α β) (h3 : high σ o α β ≤ M) (A : Close2 y b s t σ o α β) {x₀ x₁ ε : ℝ} (g1 : α ≤ x₀) (g2 : x₀ < x₁) (g3 : x₁ ≤ β) (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∃ a ∈ b.face y s j, ∃ c ∈ b.face y t j, c.1 = a.1 ∧ x₀ * y.primary.scale j ≤ a.2 ∧ (a.2 : ℝ) ≤ x₁ * y.primary.scale j ∧ |(c.2 : ℝ) - spot σ (o * y.primary.scale j) a.2| ≤ ε * y.primary.scale j := by
  obtain ⟨u₁, w₁, g, rev, κ, a1, a2, a3, F⟩ := R L r1 x₀ x₁ (h0.trans g1) g2 (g3.trans h1)
  obtain ⟨m1, m2⟩ := low_mono σ o (g1.trans a1.le) (a3.le.trans g3)
  have e₁ := low_high σ o u₁ w₁
  obtain ⟨u₂, w₂, g', rev', κ', b1, b2, b3, F'⟩ := R' M r2 (low σ o u₁ w₁) (high σ o u₁ w₁) (h2.trans m1) (by linarith) (m2.trans h3)
  obtain ⟨u₃, w₃, c1, c2, c3, rfl, rfl⟩ := pull b1 b2 b3
  -- a short window in the middle, with room θ
  obtain ⟨θ, t0, t1, t2⟩ : ∃ θ : ℝ, 0 < θ ∧ θ ≤ (w₃ - u₃) / 8 ∧ θ ≤ ε / 16 :=
    ⟨min ((w₃ - u₃) / 8) (ε / 16), lt_min (by linarith) (by linarith), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = u₃ + 2 * θ := ⟨_, rfl⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ, ψ = φ + θ := ⟨_, rfl⟩
  have e₂ := low_high σ o φ ψ
  have n1 : low σ o u₃ w₃ ≤ low σ o φ ψ - θ := by cases σ <;> simp only [low, Bool.false_eq_true, ite_false, ite_true] <;> linarith
  have n2 : high σ o φ ψ + θ ≤ high σ o u₃ w₃ := by cases σ <;> simp only [high, Bool.false_eq_true, ite_false, ite_true] <;> linarith
  obtain ⟨rfl, q⟩ := same_place hs hl hL F F' (φ := φ) (ψ := ψ) (by linarith) (by linarith) (by linarith) n1 (by linarith) n2 (A φ ψ (by linarith) (by linarith) (by linarith) θ t0)
  obtain ⟨q1, q2⟩ := q rfl
  have e₃ := low_high rev κ φ ψ
  obtain ⟨p1, p2⟩ := low_mono rev κ (show u₁ ≤ φ by linarith) (show ψ ≤ w₁ by linarith)
  obtain ⟨p1', p2'⟩ := low_mono rev' κ' n1 n2
  have hpos := F.pos
  filter_upwards [nat_in hs (φ := low rev κ φ ψ) (ψ := high rev κ φ ψ) (by linarith) (by linarith), F.full θ t0, F'.full θ t0, hl.one g d F.side, hs.eventually_gt_atTop 0] with j ⟨x, x1, x2⟩ k1 k2 k3 k4
  have up : ∀ {A B : ℝ}, A ≤ B → A * y.primary.scale j ≤ B * y.primary.scale j := fun h => mul_le_mul_of_nonneg_right h k4.le
  obtain ⟨a, f1, f2, f3⟩ := k1 x ((up p1).trans x1) (x2.trans (up p2))
  obtain ⟨c, f1', f2', f3'⟩ := k2 x ((up (p1'.trans q1)).trans x1) (x2.trans (up (q2.trans p2')))
  obtain ⟨z1, z2⟩ := back x1 x2 f3
  obtain ⟨z1', z2'⟩ := back ((up q1).trans x1) (x2.trans (up q2)) f3'
  have w1 := up (show x₀ ≤ φ - θ by linarith)
  have w2 := up (show ψ + θ ≤ x₁ by linarith)
  have w3 := up (show 16 * θ ≤ ε by linarith)
  have w4 := mul_pos t0 k4
  refine ⟨a, f1, c, f1', k3 _ _ _ f2' f2, w1.trans z1, z2.trans w2, ?_⟩
  rw [abs_le]
  subst hφ hψ
  cases σ <;> simp only [low, high, spot, Bool.false_eq_true, ite_false, ite_true] at z1' z2' ⊢ <;> constructor <;> linarith

/-- Two pairs of common labels which are close have the same constant, and so have all slots between them. -/
theorem step {A B Γ H δ : ℝ} {j : ℕ} (T : TightAt y b s t A B Γ H δ j) {a c a' c' : ℕ × ℕ} (a1 : a ∈ b.face y s j) (a2 : c ∈ b.face y t j) (a3 : c.1 = a.1) (b1 : a' ∈ b.face y s j) (b2 : c' ∈ b.face y t j) (b3 : c'.1 = a'.1)
    (n1 : A * y.primary.scale j ≤ a.2) (n2 : (a.2 : ℝ) < a'.2) (n3 : (a'.2 : ℝ) ≤ B * y.primary.scale j) (n4 : Γ * y.primary.scale j ≤ c.2) (n5 : (c.2 : ℝ) ≤ H * y.primary.scale j) (n6 : Γ * y.primary.scale j ≤ c'.2) (n7 : (c'.2 : ℝ) ≤ H * y.primary.scale j)
    (n8 : (a'.2 : ℝ) - a.2 ≤ δ * y.primary.scale j) (n9 : |(c'.2 : ℝ) - c.2| ≤ δ * y.primary.scale j) (n10 : if σ then (c'.2 : ℝ) < c.2 else (c.2 : ℝ) < c'.2) :
    (c'.2 : ℤ) - sgn σ * a'.2 = c.2 - sgn σ * a.2 ∧ ∀ f ∈ b.face y s j, a.2 ≤ f.2 → f.2 ≤ a'.2 → ∃ f' ∈ b.face y t j, f'.1 = f.1 ∧ (f'.2 : ℤ) - sgn σ * f.2 = c.2 - sgn σ * a.2 := by
  have lt : a.2 < a'.2 := by exact_mod_cast n2
  obtain ⟨τ, t1, t2, t3⟩ := T a a1 a' b1 c a2 c' b2 a3 b3 n1 lt n3 n4 n5 n6 n7 n8 n9
  have hτ : τ = sgn σ := by
    cases σ
    · have n11 : c.2 < c'.2 := by simpa using n10
      rcases t1 with rfl | rfl
      · rfl
      · omega
    · have n11 : c'.2 < c.2 := by simpa using n10
      rcases t1 with rfl | rfl
      · omega
      · rfl
  subst hτ
  refine ⟨by linarith, fun f f1 f2 f3 => ?_⟩
  obtain ⟨f', g1, g2, g3⟩ := t3 f f1 f2 f3
  exact ⟨f', g1, g2, by linarith⟩

/-- All slots of s between φ and ψ are slots of t, with the shift w. -/
def SharedAt (y : RawSurfaceData Ω) (b : Block Ω) (s t : BoundaryPort) (σ : Bool) (φ ψ : ℝ) (j : ℕ) (w : ℤ) : Prop :=
  ∀ f ∈ b.face y s j, φ * y.primary.scale j ≤ f.2 → (f.2 : ℝ) ≤ ψ * y.primary.scale j → ∃ f' ∈ b.face y t j, f'.1 = f.1 ∧ (f'.2 : ℤ) - sgn σ * f.2 = w

/-- **One shift on an inner window.** -/
theorem window_of (hs : Tendsto y.primary.scale atTop atTop) (T : Tight y b s t) (r1 : b.Reach y s L) (r2 : b.Reach y t M) (h0 : 0 ≤ α) (h1 : β ≤ L) (h2 : 0 ≤ low σ o α β) (h3 : high σ o α β ≤ M)
    (D : ∀ x₀ x₁ ε : ℝ, α ≤ x₀ → x₀ < x₁ → x₁ ≤ β → 0 < ε → ∀ᶠ j in atTop, ∃ a ∈ b.face y s j, ∃ c ∈ b.face y t j, c.1 = a.1 ∧ x₀ * y.primary.scale j ≤ a.2 ∧ (a.2 : ℝ) ≤ x₁ * y.primary.scale j ∧ |(c.2 : ℝ) - spot σ (o * y.primary.scale j) a.2| ≤ ε * y.primary.scale j)
    {φ ψ ε : ℝ} (hα : α < φ) (hφ : φ ≤ ψ) (hβ : ψ < β) (hε : 0 < ε) : ∀ᶠ j in atTop, ∃ w : ℤ, |(w : ℝ) - o * y.primary.scale j| ≤ ε * y.primary.scale j ∧ SharedAt y b s t σ φ ψ j w := by
  obtain ⟨m, m0, m1, m2⟩ : ∃ m : ℝ, 0 < m ∧ α + 4 * m ≤ φ ∧ ψ + 4 * m ≤ β :=
    ⟨min (φ - α) (β - ψ) / 4, by have := lt_min (sub_pos.2 hα) (sub_pos.2 hβ); linarith, by linarith [min_le_left (φ - α) (β - ψ)], by linarith [min_le_right (φ - α) (β - ψ)]⟩
  obtain ⟨δ, δ0, hT⟩ := T L M r1 r2 (φ - 2 * m) (ψ + 2 * m) (low σ o (φ - 3 * m) (ψ + 3 * m)) (high σ o (φ - 3 * m) (ψ + 3 * m)) (by linarith) (by linarith)
    (by cases σ <;> simp only [low, Bool.false_eq_true, ite_false, ite_true] at h2 ⊢ <;> linarith) (by cases σ <;> simp only [high, Bool.false_eq_true, ite_false, ite_true] at h3 ⊢ <;> linarith)
  -- the grid: K steps of length h from φ - m to ψ + m
  have W0 : 0 < ψ - φ + 2 * m := by linarith
  obtain ⟨h', z0', z1'⟩ : ∃ h' : ℝ, 0 < h' ∧ h' ≤ m ∧ 4 * h' ≤ δ ∧ h' ≤ ε :=
    ⟨min m (min (δ / 4) ε), lt_min m0 (lt_min (by linarith) hε), min_le_left _ _, by linarith [(min_le_right m (min (δ / 4) ε)).trans (min_le_left _ _)], (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨K, hK⟩ := exists_nat_gt ((ψ - φ + 2 * m) / h')
  have K0' : (0 : ℝ) < K := lt_trans (div_pos W0 z0') hK
  obtain ⟨h, hh⟩ : ∃ h : ℝ, h = (ψ - φ + 2 * m) / K := ⟨_, rfl⟩
  have hKh : K * h = ψ - φ + 2 * m := by rw [hh]; field_simp
  have z0 : 0 < h := by rw [hh]; positivity
  have hle : h ≤ h' := by
    rw [hh, div_le_iff₀ K0']; rw [div_lt_iff₀ z0'] at hK; linarith
  have z1 : h ≤ m := hle.trans z1'.1
  have z2 : 4 * h ≤ δ := by linarith [z1'.2.1]
  have z3 : h ≤ ε := hle.trans z1'.2.2
  set p : ℕ → ℝ := fun i => φ - m + i * h with hp
  have p0 : ∀ i : ℕ, φ - m ≤ p i := fun i => by
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) i) z0.le
    simp only [hp]; linarith
  have p1 : ∀ i : ℕ, i ≤ K → p i ≤ ψ + m := fun i hi => by
    have := mul_le_mul_of_nonneg_right (show (i : ℝ) ≤ K by exact_mod_cast hi) z0.le
    simp only [hp]; linarith
  have p2 : ∀ i : ℕ, p (i + 1) = p i + h := fun i => by simp only [hp]; push_cast; ring
  have pz : p 0 = φ - m := by simp only [hp]; push_cast; ring
  have pe : p K = ψ + m := by simp only [hp]; linarith
  let At : ℕ → ℕ → ℕ × ℕ → ℕ × ℕ → Prop := fun i j a c => a ∈ b.face y s j ∧ c ∈ b.face y t j ∧ c.1 = a.1 ∧ (p i - h / 8) * y.primary.scale j ≤ a.2 ∧ (a.2 : ℝ) ≤ (p i + h / 8) * y.primary.scale j ∧
    |(c.2 : ℝ) - spot σ (o * y.primary.scale j) a.2| ≤ h / 8 * y.primary.scale j
  have ex : ∀ i ≤ K, ∀ᶠ j in atTop, ∃ a c, At i j a c := fun i hi => by
    filter_upwards [D (p i - h / 8) (p i + h / 8) (h / 8) (by linarith [p0 i]) (by linarith) (by linarith [p1 i hi]) (by linarith)] with j ⟨a, a1, c, a2, a3, a4, a5, a6⟩
    exact ⟨a, c, a1, a2, a3, a4, a5, a6⟩
  have all : ∀ᶠ j in atTop, ∀ i ∈ Finset.range (K + 1), ∃ a c, At i j a c := (Filter.eventually_all_finset _).2 fun i hi => ex i (by have := Finset.mem_range.1 hi; omega)
  filter_upwards [hT, all, hs.eventually_gt_atTop 0] with j k1 k4 k5
  have up : ∀ {A B : ℝ}, A ≤ B → A * y.primary.scale j ≤ B * y.primary.scale j := fun h => mul_le_mul_of_nonneg_right h k5.le
  have hS : 0 < h * y.primary.scale j := mul_pos z0 k5
  have hZ : h * y.primary.scale j ≤ m * y.primary.scale j := up z1
  have near : ∀ i ≤ K, ∀ a c, At i j a c → ((φ - 2 * m) * y.primary.scale j ≤ a.2 ∧ (a.2 : ℝ) ≤ (ψ + 2 * m) * y.primary.scale j) ∧
      low σ o (φ - 3 * m) (ψ + 3 * m) * y.primary.scale j ≤ c.2 ∧ (c.2 : ℝ) ≤ high σ o (φ - 3 * m) (ψ + 3 * m) * y.primary.scale j := by
    rintro i hi a c ⟨-, -, -, a4, a5, a6⟩
    have u1 := up (p0 i)
    have u2 := up (p1 i hi)
    obtain ⟨a6, a7⟩ := abs_le.1 a6
    cases σ <;> simp only [low, high, spot, Bool.false_eq_true, ite_false, ite_true] at a6 a7 ⊢ <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  have stp : ∀ i, i + 1 ≤ K → ∀ a c a' c', At i j a c → At (i + 1) j a' c' → a.2 < a'.2 ∧ (c'.2 : ℤ) - sgn σ * a'.2 = c.2 - sgn σ * a.2 ∧
      ∀ f ∈ b.face y s j, a.2 ≤ f.2 → f.2 ≤ a'.2 → ∃ f' ∈ b.face y t j, f'.1 = f.1 ∧ (f'.2 : ℤ) - sgn σ * f.2 = c.2 - sgn σ * a.2 := by
    intro i hi a c a' c' A A'
    obtain ⟨⟨n1, -⟩, n4, n5⟩ := near i (by omega) a c A
    obtain ⟨⟨-, n3⟩, n6, n7⟩ := near (i + 1) hi a' c' A'
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := A
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := A'
    rw [p2 i] at b4 b5
    have u2 := up z2
    have n2 : (a.2 : ℝ) < a'.2 := by linarith
    refine ⟨by exact_mod_cast n2, step (σ := σ) k1 a1 a2 a3 b1 b2 b3 n1 n2 n3 n4 n5 n6 n7 (by linarith) ?_ ?_⟩
    all_goals
      obtain ⟨a6, a7⟩ := abs_le.1 a6
      obtain ⟨b6, b7⟩ := abs_le.1 b6
    · rw [abs_le]
      cases σ <;> simp only [spot, Bool.false_eq_true, ite_false, ite_true] at a6 a7 b6 b7 <;> constructor <;> linarith
    · cases σ <;> simp only [spot, Bool.false_eq_true, ite_false, ite_true] at a6 a7 b6 b7 ⊢ <;> linarith
  obtain ⟨a, c, k0⟩ := k4 0 (Finset.mem_range.2 (by omega))
  have ind : ∀ i ≤ K, ∃ a' c', At i j a' c' ∧ (c'.2 : ℤ) - sgn σ * a'.2 = c.2 - sgn σ * a.2 ∧ ∀ f ∈ b.face y s j, a.2 < f.2 → f.2 ≤ a'.2 → ∃ f' ∈ b.face y t j, f'.1 = f.1 ∧ (f'.2 : ℤ) - sgn σ * f.2 = c.2 - sgn σ * a.2 := by
    intro i
    induction i with
    | zero => exact fun _ => ⟨a, c, k0, rfl, fun f _ g1 g2 => absurd g1 (not_lt.2 g2)⟩
    | succ i ih =>
      intro hi
      obtain ⟨a₁, c₁, q1, q2, q3⟩ := ih (by omega)
      obtain ⟨a₂, c₂, q4⟩ := k4 (i + 1) (Finset.mem_range.2 (by omega))
      obtain ⟨q5, q6, q7⟩ := stp i hi a₁ c₁ a₂ c₂ q1 q4
      refine ⟨a₂, c₂, q4, q6.trans q2, fun f f1 g1 g2 => ?_⟩
      rcases le_total f.2 a₁.2 with h | h
      · exact q3 f f1 g1 h
      · obtain ⟨f', e1, e2, e3⟩ := q7 f f1 h g2
        exact ⟨f', e1, e2, e3.trans q2⟩
  obtain ⟨a', c', q1, -, q3⟩ := ind K le_rfl
  refine ⟨(c.2 : ℤ) - sgn σ * a.2, ?_, fun f f1 f2 f3 => q3 f f1 ?_ ?_⟩
  · have a6 := abs_le.1 k0.2.2.2.2.2
    have u3 := up z3
    rw [abs_le]
    cases σ <;> simp only [sgn, spot, Bool.false_eq_true, ite_false, ite_true] at a6 ⊢ <;> push_cast <;> constructor <;> linarith [a6.1, a6.2]
  · have w1 := k0.2.2.2.2.1
    rw [pz] at w1
    exact_mod_cast (show (a.2 : ℝ) < f.2 by linarith)
  · have w2 := q1.2.2.2.1
    rw [pe] at w2
    exact_mod_cast (show (f.2 : ℝ) ≤ a'.2 by linarith)

/-- **One sequence of shifts for all inner windows.** -/
theorem pick_shift (hs : Tendsto y.primary.scale atTop atTop) (h : ∀ φ ψ ε : ℝ, α < φ → φ ≤ ψ → ψ < β → 0 < ε → ∀ᶠ j in atTop, ∃ w : ℤ, |(w : ℝ) - o * y.primary.scale j| ≤ ε * y.primary.scale j ∧ SharedAt y b s t σ φ ψ j w) (hαβ : α < β) :
    ∃ w : ℕ → ℤ, Tendsto (fun j => (w j : ℝ) / y.primary.scale j) atTop (𝓝 o) ∧ ∀ φ ψ, α < φ → φ ≤ ψ → ψ < β → ∀ᶠ j in atTop, SharedAt y b s t σ φ ψ j (w j) := by
  -- the window number n
  set e : ℕ → ℝ := fun n => (β - α) / (2 * (n + 1)) with he
  have e0 : ∀ n, 0 < e n := fun n => by simp only [he]; have := sub_pos.2 hαβ; positivity
  have e1 : ∀ n, e n ≤ (β - α) / 2 := fun n => by
    simp only [he]
    refine div_le_div_of_nonneg_left (sub_pos.2 hαβ).le two_pos ?_
    have := Nat.cast_nonneg (α := ℝ) n
    linarith
  have e2 : ∀ {n m}, n ≤ m → e m ≤ e n := fun {n m} hnm => by
    simp only [he]
    refine div_le_div_of_nonneg_left (sub_pos.2 hαβ).le (by positivity) ?_
    have : (n : ℝ) ≤ m := by exact_mod_cast hnm
    linarith
  have e3 : Tendsto e atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ((β - α) / 2)
    rw [mul_zero] at this
    exact this.congr fun n => by simp only [he]; field_simp
  let P : ℕ → ℕ → ℤ → Prop := fun n j w => |(w : ℝ) - o * y.primary.scale j| ≤ e n * y.primary.scale j ∧ SharedAt y b s t σ (α + e n) (β - e n) j w
  have hP : ∀ n, ∀ᶠ j in atTop, ∃ w, P n j w := fun n => h _ _ _ (by linarith [e0 n]) (by linarith [e1 n]) (by linarith [e0 n]) (e0 n)
  have mono : ∀ {n m j w}, 0 < y.primary.scale j → n ≤ m → P m j w → P n j w := fun {n m j w} h0 hnm ⟨h1, h2⟩ => by
    have q := e2 hnm
    refine ⟨h1.trans (mul_le_mul_of_nonneg_right q h0.le), fun f f1 f2 f3 => h2 f f1 ((mul_le_mul_of_nonneg_right (by linarith) h0.le).trans f2) (f3.trans (mul_le_mul_of_nonneg_right (by linarith) h0.le))⟩
  let N : ℕ → ℕ := fun j => Nat.findGreatest (fun n => ∃ w, P n j w) j
  let w : ℕ → ℤ := fun j => if H : ∃ w, P (N j) j w then H.choose else 0
  have key : ∀ n, ∀ᶠ j in atTop, P n j (w j) := fun n => by
    filter_upwards [hP n, eventually_ge_atTop n, hs.eventually_gt_atTop 0] with j k1 k2 k3
    have H : ∃ w, P (N j) j w := Nat.findGreatest_spec (P := fun n => ∃ w, P n j w) k2 k1
    have : w j = H.choose := dif_pos H
    rw [this]
    exact mono k3 (Nat.le_findGreatest k2 k1) H.choose_spec
  refine ⟨w, Metric.tendsto_nhds.2 fun ε hε => ?_, fun φ ψ a1 a2 a3 => ?_⟩
  · obtain ⟨n, hn⟩ := (e3.eventually_lt_const hε).exists
    filter_upwards [key n, hs.eventually_gt_atTop 0] with j k1 k2
    have e : (w j : ℝ) / y.primary.scale j - o = ((w j : ℝ) - o * y.primary.scale j) / y.primary.scale j := by field_simp
    rw [Real.dist_eq, e, abs_div, abs_of_pos k2, div_lt_iff₀ k2]
    exact k1.1.trans_lt (mul_lt_mul_of_pos_right hn k2)
  · obtain ⟨n, hn⟩ := (e3.eventually_lt_const (lt_min (sub_pos.2 a1) (sub_pos.2 a3))).exists
    obtain ⟨n1, n2⟩ := lt_min_iff.1 hn
    filter_upwards [key n, hs.eventually_gt_atTop 0] with j k1 k2 f f1 f2 f3
    exact k1.2 f f1 ((mul_le_mul_of_nonneg_right (by linarith) k2.le).trans f2) (f3.trans (mul_le_mul_of_nonneg_right (by linarith) k2.le))

end CriticalFK.P2203
