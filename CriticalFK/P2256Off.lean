import CriticalFK.P2256Start

/-! P2256, part 11, one finite map (the limit follows in `P2256Lone`): a side which the active slot does not continue. If the active slot is labelled, a long arc of labels on this side is neither its continuation in the numbers nor next to it in the labels:
on the rim of the caller the distance between them would be a combination of lengths which is not near 0 (`near_off`; after a jump by `land_free`, at the start by `Tied.new`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2256
open I01 S08 S03 P799 P961 P965 P1645 P872 P865 P1514 P1647 P2254
open P873 (IsCentral)
open P1680 (Parent)
open P2180 (Con LongRun Lim sg)
open P2255 (Soon Far dr)
open P2253 (Good)

/-- **One finite map.** The labels e, e' are neighbours, on the numbers f, f' of a side; d' is the active slot. -/
theorem near_off {w : ℕ} {O : Set ℤ} {X B : List ℕ} {S : List (ℕ × ℕ)} {g ρ N M y y₁ y₂ d' e e' f i : ℤ} (hw : 2 ≤ w) (F : Far w O X B) (G : Good w X B)
    (hX : ∀ v d : ℕ, (v, d) ∈ S → 1 ≤ d → ∃ q : ℕ, q + d = X.length ∧ X[q]? = some v) (r0 : Rel B S y d') (r1 : Rel B S y₁ e) (r2 : Rel B S y₂ e') (d0 : 1 ≤ d') (e0 : 1 ≤ e) (e0' : 1 ≤ e')
    (hN : 3 ≤ N) (hg : g = 1 ∨ g = -1) (hρ : ρ = 1 ∨ ρ = -1) (a1 : |e' - e| = 1) (hy : y₂ - y₁ = -ρ * g * (e' - e) ∨ y₂ - y₁ = -ρ * g * (e' - e) + N ∨ y₂ - y₁ = -ρ * g * (e' - e) - N)
    (hM : ρ * (y - y₁) = f - M + i * N)
    (x1 : ∀ c ∈ O, (w : ℤ) < |M - i * N - c| ∧ (w : ℤ) < |M - i * N + c|)
    (x2 : (w : ℤ) < |f - M + i * N|)
    (near : |f - g * (e - d')| ≤ w ∨ |e - d'| ≤ w) : False := by
  obtain ⟨p0, v0, k0, rfl, rfl, b0, s0⟩ := r0
  obtain ⟨p1, v1, k1, rfl, rfl, b1, s1⟩ := r1
  obtain ⟨p2, v2, k2, rfl, rfl, b2, s2⟩ := r2
  obtain ⟨q0, l0, z0⟩ := hX _ _ s0 (by omega)
  obtain ⟨q1, l1, z1⟩ := hX _ _ s1 (by omega)
  obtain ⟨q2, l2, z2⟩ := hX _ _ s2 (by omega)
  have a2 : (k2 : ℤ) = k1 + 1 ∨ (k2 : ℤ) = k1 - 1 := by rcases abs_eq (zero_le_one) |>.1 a1 with h | h <;> omega
  -- the direction
  obtain ⟨τ₀, t0, t1, -⟩ := G q1 q2 p1 p2 v1 v2 z1 z2 b1 b2 (by rw [abs_le]; omega)
  have hy' : (p2 : ℤ) - p1 = -ρ * g * (k2 - k1) := by
    rcases hy with h | h | h
    · exact h
    all_goals exfalso; rcases t0 with rfl | rfl <;> rcases hg with rfl | rfl <;> rcases hρ with rfl | rfl <;> omega
  obtain ⟨τ, t2, far⟩ := F
  obtain ⟨c, hc, u1, u2⟩ := far q1 q2 p1 p2 v1 v2 z1 z2 b1 b2
  have c0 : c = 0 := by
    rcases u2 with u2 | u2
    · exact u2.1
    · exfalso
      have : |c| ≤ 2 := by rw [abs_le]; rcases t2 with rfl | rfl <;> rcases hg with rfl | rfl <;> rcases hρ with rfl | rfl <;> constructor <;> omega
      omega
  subst c0
  have ht : τ = ρ * g := by rcases t2 with rfl | rfl <;> rcases hg with rfl | rfl <;> rcases hρ with rfl | rfl <;> omega
  rcases near with near | near
  · obtain ⟨c, hc, u3, -⟩ := far q1 q0 p1 p0 v1 v0 z1 z0 b1 b0
    obtain ⟨h1, h2⟩ := x1 c hc
    have e1 : ((q0 : ℤ) - q1) = k1 - k0 := by omega
    rw [u3, e1, ht] at hM
    have e2 : M - i * N = f - g * (k1 - k0) + g * c := by
      have : ρ * (ρ * g * ((k1 : ℤ) - k0 - c)) = g * (k1 - k0) - g * c := by rcases hρ with rfl | rfl <;> ring
      rw [this] at hM
      linarith
    rw [e2] at h1 h2
    have : |f - g * (k1 - k0) + g * c - c| ≤ w ∨ |f - g * (k1 - k0) + g * c + c| ≤ w := by
      rcases hg with rfl | rfl
      · left; rwa [show f - 1 * ((k1 : ℤ) - k0) + 1 * c - c = f - 1 * (k1 - k0) by ring]
      · right; rwa [show f - -1 * ((k1 : ℤ) - k0) + -1 * c + c = f - -1 * (k1 - k0) by ring]
    omega
  · obtain ⟨τ₁, t3, t4, -⟩ := G q1 q0 p1 p0 v1 v0 z1 z0 b1 b0 (by rwa [show (q0 : ℤ) - q1 = k1 - k0 by omega])
    have h1 := x2
    rw [← hM, t4, show (q0 : ℤ) - q1 = k1 - k0 by omega] at h1
    have : |ρ * (τ₁ * ((k1 : ℤ) - k0))| = |(k1 : ℤ) - k0| := by
      rcases hρ with rfl | rfl <;> rcases t3 with rfl | rfl <;> simp only [one_mul, neg_mul, neg_neg, abs_neg]
    omega

/-- Something of lower order than the scale is below a small multiple of the scale. -/
theorem Soon.small {P : ℕ → ℝ} (hP : Tendsto P atTop atTop) {q : ℕ → ℕ → Prop} (h : Soon P q) {y y' : ℕ → ℤ} (hy : Lim P y 0 ∨ Lim P y' 0) : ∃ᶠ j in atTop, ∃ w : ℕ, 2 ≤ w ∧ (|y j| + 1 ≤ w ∨ |y' j| + 1 ≤ w) ∧ q j w := by
  obtain ⟨δ, d, h⟩ := h
  have key : ∀ y : ℕ → ℤ, Lim P y 0 → ∀ᶠ j in atTop, |y j| + 1 ≤ (⌊δ * P j⌋₊ : ℤ) := fun y hy => by
    have h1 := (show Tendsto _ _ _ from hy).abs
    rw [abs_zero] at h1
    filter_upwards [h1.eventually_lt_const (half_pos d), hP.eventually_gt_atTop 0, hP.eventually_gt_atTop (4 / δ)] with j k1 k2 k3
    rw [abs_div, abs_of_pos k2, div_lt_iff₀ k2] at k1
    rw [div_lt_iff₀ d] at k3
    have k4 := Nat.lt_floor_add_one (δ * P j)
    have : ((|y j| + 1 : ℤ) : ℝ) < ((⌊δ * P j⌋₊ + 1 : ℤ) : ℝ) := by push_cast; linarith
    have := (Int.cast_lt (R := ℝ)).1 this
    omega
  have two : ∀ᶠ j in atTop, 2 ≤ ⌊δ * P j⌋₊ := by
    filter_upwards [hP.eventually_ge_atTop (2 / δ)] with j k
    rw [div_le_iff₀ d] at k
    exact Nat.le_floor (by push_cast; linarith)
  have pos := hP.eventually_gt_atTop 0
  refine Filter.Eventually.frequently ?_
  rcases hy with hy | hy
  · filter_upwards [key _ hy, h, two, pos] with j a b c e using ⟨_, c, .inl a, b _ (Nat.floor_le (mul_pos d e).le)⟩
  · filter_upwards [key _ hy, h, two, pos] with j a b c e using ⟨_, c, .inr a, b _ (Nat.floor_le (mul_pos d e).le)⟩

/-- The two cases of "near" for a neighbour. -/
theorem near_step {g d d' e b f : ℤ} {w : ℕ} (h1 : |e - d| ≤ 1) (h2 : f = b + g * (e - d)) (h : |b - g * (d - d')| + 1 ≤ w ∨ |d - d'| + 1 ≤ w) : |f - g * (e - d')| ≤ w ∨ |e - d'| ≤ w := by
  rcases h with h | h
  · left
    rw [h2, show b + g * (e - d) - g * (e - d') = b - g * (d - d') by ring]; omega
  · right
    have := abs_add_le (e - d) (d - d')
    rw [show e - d + (d - d') = e - d' by ring] at this
    omega

variable {n : S12.Address} {s s' : F14.Side}

/-- A label on the place k of a side at the start, on the rim. -/
theorem ext_place {x : PalmSample} {B : List ℕ} {z} (R : Rim x n B z) {S : List (ℕ × ℕ)} {s : F14.Side} {k d : ℤ} (H : Ext z.frame s S k d) :
    ∃ y, Rel B S y d ∧ (y = targetAt x n + dr s * k ∨ y = targetAt x n + dr s * k - dr s * rimLen x n) ∧ 0 ≤ k ∧ k < sideLen x n 0 s + 1 := by
  cases s
  · rcases (ext_start R k d).2.1 H with ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩
    · exact ⟨_, h1, .inl (by simp only [dr]; ring), h2, h3⟩
    · exact ⟨_, h1, .inr (by simp only [dr]; ring), h2, h3⟩
  · rcases (ext_start R k d).1.1 H with ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩
    · exact ⟨_, h1, .inl (by simp only [dr]; ring), h2, h3⟩
    · exact ⟨_, h1, .inr (by simp only [dr]; ring), h2, h3⟩

/-- **One finite map**, the start with source 0: L the length of the left side, R of the right one. -/
theorem start_off {x : PalmSample} {B X : List ℕ} {z} {O : Set ℤ} {w : ℕ} (R : Rim x n B z) (h0 : sourceAt x n = 0) {S : List (ℕ × ℕ)} (F : Far w O X B) (G : Good w X B)
    (hX : ∀ v d : ℕ, (v, d) ∈ S → 1 ≤ d → ∃ q : ℕ, q + d = X.length ∧ X[q]? = some v) (one : ∀ k d, Rel B S k d → 1 ≤ d) {g d' e e' f f' : ℤ} (hw : 2 ≤ w) (hg : g = 1 ∨ g = -1)
    (ha : Has S z.frame.active d') (h1 : Ext z.frame .right S ((z.frame.sideList .right).length + 1 - f) e) (h2 : Ext z.frame .right S ((z.frame.sideList .right).length + 1 - f') e')
    (a1 : |e' - e| = 1) (a2 : f' = f + g * (e' - e)) (wl : w < (z.frame.sideList .left).length) (x1 : ∀ c ∈ O, (w : ℤ) < |rimLen x n - c| ∧ (w : ℤ) < |rimLen x n + c|)
    (near : |f - g * (e - d')| ≤ w ∨ |e - d'| ≤ w) : False := by
  have hN := R.len
  have hp := R.per
  have ht := R.tgt
  have tN := R.target
  have sN := R.source
  rw [h0] at ht sN
  have ra : Rel B S 0 d' := by
    rw [show (0:ℤ) = ((0:ℕ):ℤ) from rfl, rel_nat]
    exact ⟨_, sN.2.2, ha⟩
  obtain ⟨y1, r1, p1, p2, p3⟩ := ext_place R h1
  obtain ⟨y2, r2, p4, p5, p6⟩ := ext_place R h2
  simp only [sideLen_eq R.state, dr, one_mul] at hp ht p1 p3 p4 p6
  have b1 := rel_nonneg r1
  have b2 := rel_nonneg r2
  have tz : targetAt x n = (z.frame.sideList .left).length + 1 := by omega
  have e1 : y1 = rimLen x n - f := by omega
  have e2 : y2 = rimLen x n - f' := by omega
  refine near_off (g := g) (ρ := 1) (N := rimLen x n) (M := rimLen x n) (f := f) (i := 0) hw F G hX ra r1 r2 (one _ _ ra) (one _ _ r1) (one _ _ r2) (by omega) hg (.inl rfl) a1
    (.inl ?_) ?_ ?_ ?_ near
  · rw [e1, e2, a2]; ring
  · rw [e1]; ring
  · intro c hc; rw [zero_mul, sub_zero]; exact x1 c hc
  · rw [zero_mul, add_zero, lt_abs]; right; omega

/-- **One finite map**, after a jump of the side s down to the length L: the active slot was on the place L + 1 of this side at the start; K is the length of the side s' after the jump. -/
theorem jump_off {x : PalmSample} {B X : List ℕ} {z} {O : Set ℤ} {w : ℕ} (R : Rim x n B z) {S : List (ℕ × ℕ)} (F : Far w O X B) (G : Good w X B)
    (hX : ∀ v d : ℕ, (v, d) ∈ S → 1 ≤ d → ∃ q : ℕ, q + d = X.length ∧ X[q]? = some v) (one : ∀ k d, Rel B S k d → 1 ≤ d) {g d' e e' f f' L K : ℤ} (hw : 2 ≤ w) (hg : g = 1 ∨ g = -1) (hs : s' ≠ s)
    (ha : Ext z.frame s S (L + 1) d') (h1 : Ext z.frame s' S (K + 1 - f) e) (h2 : Ext z.frame s' S (K + 1 - f') e')
    (a1 : |e' - e| = 1) (a2 : f' = f + g * (e' - e)) (wl : w < L) (wl' : w < sideLen x n 0 s - L)
    (x1 : ∀ i : ℤ, (i = -1 ∨ i = 0 ∨ i = 1) → ∀ c ∈ O, (w : ℤ) < |L + K + 2 - i * rimLen x n - c| ∧ (w : ℤ) < |L + K + 2 - i * rimLen x n + c|)
    (near : |f - g * (e - d')| ≤ w ∨ |e - d'| ≤ w) : False := by
  have hN := R.len
  have hp := R.per
  have tN := R.target
  obtain ⟨y0, ra, q1, q2, q3⟩ := ext_place R ha
  obtain ⟨y1, r1, p1, p2, p3⟩ := ext_place R h1
  obtain ⟨y2, r2, p4, p5, p6⟩ := ext_place R h2
  have b0 := rel_nonneg ra
  have b1 := rel_nonneg r1
  have b2 := rel_nonneg r2
  have hρ : (dr s' = 1 ∧ dr s = -1) ∨ (dr s' = -1 ∧ dr s = 1) := by cases s <;> cases s' <;> simp_all [dr]
  have hp' : rimLen x n = sideLen x n 0 s + sideLen x n 0 s' + 2 := by cases s <;> cases s' <;> first | exact absurd rfl hs | omega
  obtain ⟨i, hi, hM⟩ : ∃ i : ℤ, (i = -1 ∨ i = 0 ∨ i = 1) ∧ dr s' * (y0 - y1) = f - (L + K + 2) + i * rimLen x n := by
    rcases hρ with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h3] at p1 ⊢ <;> rw [h4] at q1 <;> rcases q1 with q1 | q1 <;> rcases p1 with p1 | p1
    · refine ⟨0, by omega, ?_⟩; omega
    · refine ⟨1, by omega, ?_⟩; omega
    · refine ⟨1, by omega, ?_⟩; omega
    · exfalso; omega
    · refine ⟨0, by omega, ?_⟩; omega
    · refine ⟨1, by omega, ?_⟩; omega
    · refine ⟨1, by omega, ?_⟩; omega
    · exfalso; omega
  refine near_off (g := g) (ρ := dr s') (N := rimLen x n) (M := L + K + 2) (f := f) (i := i) hw F G hX ra r1 r2 (one _ _ ra) (one _ _ r1) (one _ _ r2) (by omega) hg (by omega) a1
    ?_ hM (x1 i hi) ?_ near
  · rcases hρ with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h3] at p1 p4 ⊢ <;> rcases hg with rfl | rfl <;> omega
  · rw [lt_abs]; rcases hi with rfl | rfl | rfl <;> omega

end CriticalFK.P2256
