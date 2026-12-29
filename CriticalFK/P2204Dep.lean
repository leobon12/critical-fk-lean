import CriticalFK.P2204Step
import CriticalFK.P1886Value

/-! P2204, part 8, one caller of one finite map: `Dep x n l σ d v` is the distance of the slot v from the active slot along the side σ at the state l. What this distance says about the state 0 and about the rim; two slots which are close on the rim
are close along the side (`near_dep`). -/
set_option autoImplicit false
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2204
open I01 S08 S03 P799 P873 P872 P1649 P1514
open P866 (rim rimPos sourceAt rightAt)
open P965 (rimLen sideLen)

variable {x : PalmSample} {n : S12.Address} {l T : ℕ} {σ : F14.Side} {v y w : ℕ}

def ds (σ : F14.Side) : ℤ := if σ = .left then 1 else -1

def opp : F14.Side → F14.Side
  | .left => .right
  | .right => .left

/-- **Lower slots stay.** The slot y has a distance on the side σ at two states. Then a slot which is lower at one state is there at the other one, at the same height. -/
theorem persist (H : Alive x n) {u b : ℤ} (h1 : Dep x n T σ u y) (h2 : Dep x n l σ b y) (nt : ¬ IsT x n T y) (b2 : Bd x n l y) {g : ℕ} (hv : On x n T σ g v) (hg : (g : ℤ) < sideLen x n T σ - u) : On x n l σ g v := by
  have hT : ∃ z, mosaicState x n T = some z := hv.imp fun _ h => h.1
  have hl : ∃ z, mosaicState x n l = some z := b2.imp fun _ h => h.1
  have b1 : Bd x n T y := by
    rcases h1 with ⟨-, h⟩ | ⟨-, h⟩ | ⟨g, -, h⟩
    exacts [h.bd H, h.bd H, h.bd H]
  have nt' : ¬ IsT x n l y := fun h => nt ((isT_iff H hT hl).2 h)
  rcases lt_trichotomy T l with h | rfl | h
  · refine hv.new H h.le hl ?_
    rcases h1 with ⟨rfl, ha⟩ | ⟨-, ha⟩ | ⟨g1, e1, ha⟩
    · exact absurd b2 (ha.gone H h)
    · exact (nt ha).elim
    · obtain ⟨k1, k2⟩ := ha.later H h hl
      rcases k1.1 b2 with k | k
      · omega
      · have := k2 k; omega
  · exact hv
  · refine (hv.old H h.le hl).2 ?_
    rcases h1 with ⟨rfl, ha⟩ | ⟨-, ha⟩ | ⟨g1, e1, ha⟩
    · obtain ⟨s2, k1⟩ := ha.old H h b2
      have k2 := ha.low H h k1
      rcases h2 with ⟨-, h2⟩ | ⟨-, h2⟩ | ⟨g2, -, h2⟩
      · exact (k1.not_a H h2).elim
      · exact (nt' h2).elim
      · obtain ⟨rfl, -⟩ := k1.uniq H h2; omega
    · exact (nt ha).elim
    · have := (ha.old H h.le hl).1.1 b2; omega

/-- **Back to the start**: the distance along the same side, or v is the active slot and comes from the other side. -/
theorem dep_zero (H : Alive x n) {b : ℤ} (h : Dep x n l σ b v) (hb : Bd x n l v) (hv : v ∈ rim x n) :
    Dep x n 0 σ (b + sideLen x n 0 σ - sideLen x n l σ) v ∨ 0 < l ∧ b = 0 ∧ IsA x n l v ∧ On x n 0 (opp σ) (sideLen x n l (opp σ)) v := by
  have b0 := P1805.rim_bd hv
  have h0 : ∃ z, mosaicState x n 0 = some z := b0.imp fun _ h => h.1
  have hl : ∃ z, mosaicState x n l = some z := hb.imp fun _ h => h.1
  rcases Nat.eq_zero_or_pos l with rfl | hp
  · left; convert h using 1; ring
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨g, hg, h⟩
  · obtain ⟨s, k⟩ := h.old H hp b0
    by_cases hs : s = σ
    · subst hs; exact .inl (.inr (.inr ⟨_, by ring, k⟩))
    · right
      obtain rfl : s = opp σ := by cases s <;> cases σ <;> simp [opp] at hs ⊢
      exact ⟨hp, rfl, h, k⟩
  · exact .inl (.inr (.inl ⟨by ring, (isT_iff H h0 hl).2 h⟩))
  · obtain ⟨k1, k2⟩ := h.old H hp.le h0
    exact .inl (.inr (.inr ⟨g, by omega, k2 (k1.1 b0)⟩))

/-- The distance at the start is between 0 and the length plus 1. -/
theorem dep_range {d : ℤ} (h : Dep x n l σ d v) : 0 ≤ d ∧ d ≤ sideLen x n l σ + 1 := by
  rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨g, h1, h2⟩
  · constructor <;> omega
  · constructor <;> omega
  · have := h2.len; constructor <;> omega

/-- The place on the rim from the distance at the start. -/
theorem dep_up (H : Alive x n) (hv : v ∈ rim x n) {d : ℤ} (h : Dep x n 0 σ d v) : ∃ i : ℤ, up x n v = sourceAt x n + ds σ * d + i * rimLen x n := by
  have hR := per H
  have hne : IsA x n 0 v → ¬ IsT x n 0 v := fun h => h.not_t H
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨g, h1, h⟩ <;> rcases up_cases H hv with ⟨k, e⟩ | ⟨k, e⟩ | ⟨g', k, e⟩ | ⟨g', k, e⟩
  · exact ⟨0, by rw [e]; ring⟩
  · exact (hne h k).elim
  · exact (k.not_a H h).elim
  · exact (k.not_a H h).elim
  · exact (hne k h).elim
  · cases σ
    · exact ⟨0, by rw [e]; simp [ds]; ring⟩
    · exact ⟨1, by rw [e, hR]; simp [ds]; ring⟩
  · exact (k.not_t H h).elim
  · exact (k.not_t H h).elim
  · exact (h.not_a H k).elim
  · exact (h.not_t H k).elim
  · obtain ⟨rfl, rfl⟩ := h.uniq H k
    exact ⟨0, by rw [e]; simp [ds]; omega⟩
  · obtain ⟨rfl, rfl⟩ := h.uniq H k
    exact ⟨1, by rw [e, hR]; simp [ds]; omega⟩

theorem up_pos (v : ℕ) : ∃ i : ℤ, rimPos x n v = up x n v + i * rimLen x n := by
  unfold up; split_ifs
  exacts [⟨-1, by ring⟩, ⟨0, by ring⟩]

theorem small_mod' {R u c : ℤ} (hR : 0 < R) (h1 : -R < u - c) (h2 : u - c < R) (h : ∃ i : ℤ, u = c + i * R) : u = c := by
  obtain ⟨i, rfl⟩ := h
  have : i = 0 := by
    have h3 : i * R < 1 * R := by linarith
    have h4 : -1 * R < i * R := by linarith
    have := lt_of_mul_lt_mul_right h3 hR.le
    have := lt_of_mul_lt_mul_right h4 hR.le
    omega
  rw [this]; ring

/-- The place itself, if the slot is not active at the start. -/
theorem up_exact (H : Alive x n) (hv : v ∈ rim x n) {d : ℤ} (h : Dep x n 0 σ d v) (ha : ¬ IsA x n 0 v) : 1 ≤ d ∧ up x n v = sourceAt x n + if σ = .left then d else rimLen x n - d := by
  have hR := per H
  rcases h with ⟨-, h⟩ | ⟨rfl, h⟩ | ⟨g, h1, h⟩
  · exact (ha h).elim
  · refine ⟨by omega, ?_⟩
    rcases up_cases H hv with ⟨k, e⟩ | ⟨k, e⟩ | ⟨g', k, e⟩ | ⟨g', k, e⟩
    · exact (ha k).elim
    · cases σ <;> simp only [reduceCtorEq, ite_true, ite_false] <;> omega
    · exact (k.not_t H h).elim
    · exact (k.not_t H h).elim
  · have := h.len
    refine ⟨by omega, ?_⟩
    rcases up_cases H hv with ⟨k, e⟩ | ⟨k, e⟩ | ⟨g', k, e⟩ | ⟨g', k, e⟩
    · exact (ha k).elim
    · exact (h.not_t H k).elim
    · obtain ⟨rfl, rfl⟩ := h.uniq H k
      simp only [ite_true]; omega
    · obtain ⟨rfl, rfl⟩ := h.uniq H k
      simp only [reduceCtorEq, ite_false]; omega

theorem on_dep {g : ℕ} (h : On x n l σ g v) : Dep x n l σ (sideLen x n l σ - g) v := .inr (.inr ⟨g, by ring, h⟩)

/-- **Close on the rim, close along the side.** -/
theorem near_dep (H : Alive x n) {M : ℕ} (hM : ∀ σ, (M : ℤ) + 1 ≤ sideLen x n 0 σ) (hM' : ∀ σ, (M : ℤ) + 1 ≤ sideLen x n l σ)
    (hlow : ∀ σ, (sideLen x n 0 σ : ℤ) ≤ sideLen x n l σ ∨ (sideLen x n l σ : ℤ) + M + 1 ≤ sideLen x n 0 σ) (hy : y ∈ rim x n) (hw : w ∈ rim x n)
    {dy dw : ℤ} (ey : Dep x n l σ dy y) (ew : Dep x n l σ dw w) (by' : Bd x n l y) (bw : Bd x n l w) {k : ℤ} (hk : |k| ≤ M) (h : ∃ i : ℤ, rimPos x n y = rimPos x n w + k + i * rimLen x n) :
    y = w ∨ ds σ * (dy - dw) = k := by
  have hR := per H
  have m1 := hM .left
  have m2 := hM .right
  rw [abs_le] at hk
  have hu : ∃ i : ℤ, up x n y - up x n w = k + i * rimLen x n := by
    obtain ⟨i, e⟩ := h
    obtain ⟨i1, e1⟩ := up_pos (x := x) (n := n) y
    obtain ⟨i2, e2⟩ := up_pos (x := x) (n := n) w
    exact ⟨i + i2 - i1, by rw [e1, e2] at e; linarith⟩
  -- one from the other side
  have cross : ∀ {y w : ℕ} {dw k : ℤ}, y ∈ rim x n → w ∈ rim x n → -M ≤ k → k ≤ M → (∃ i : ℤ, up x n y - up x n w = k + i * rimLen x n) → On x n 0 (opp σ) (sideLen x n l (opp σ)) y →
      Dep x n 0 σ dw w → ¬ IsA x n 0 w → False := by
    intro y w dw k hy hw k1 k2 hu oy ew ha
    have l1 := oy.len
    have l2 := hlow (opp σ)
    have l3 := hM' (opp σ)
    obtain ⟨f1, f2⟩ := up_exact H hw ew ha
    obtain ⟨-, f3⟩ := dep_range ew
    obtain ⟨-, g2⟩ := up_exact H hy (on_dep oy) (oy.not_a H)
    have : up x n y - up x n w = k := by
      refine small_mod' (R := rimLen x n) (by omega) ?_ ?_ hu <;> cases σ <;> simp only [opp, reduceCtorEq, ite_true, ite_false] at * <;> omega
    cases σ <;> simp only [opp, reduceCtorEq, ite_true, ite_false] at * <;> omega
  have na : ∀ {w : ℕ}, 0 < l → Bd x n l w → ¬ IsA x n 0 w := fun hl h h' => h'.gone H hl h
  rcases dep_zero H ey by' hy with e1 | ⟨a1, -, a3, a4⟩ <;> rcases dep_zero H ew bw hw with e2 | ⟨b1, -, b3, b4⟩
  · right
    obtain ⟨r1, r2⟩ := dep_range e1
    obtain ⟨r3, r4⟩ := dep_range e2
    obtain ⟨i1, q1⟩ := dep_up H hy e1
    obtain ⟨i2, q2⟩ := dep_up H hw e2
    obtain ⟨i, hi⟩ := hu
    refine small_mod' (R := rimLen x n) (by omega) ?_ ?_ ⟨i - i1 + i2, ?_⟩
    · cases σ <;> simp only [ds, reduceCtorEq, ite_true, ite_false] <;> omega
    · cases σ <;> simp only [ds, reduceCtorEq, ite_true, ite_false] <;> omega
    · rw [q1, q2] at hi; linarith
  · obtain ⟨i, hi⟩ := hu
    exact (cross (k := -k) hw hy (by omega) (by omega) ⟨-i, by linarith⟩ b4 e1 (na b1 by')).elim
  · exact (cross hy hw hk.1 hk.2 hu a4 e2 (na a1 bw)).elim
  · exact .inl (a3.val b3)

end CriticalFK.P2204
