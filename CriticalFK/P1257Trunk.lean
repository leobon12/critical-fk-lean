import CriticalFK.P1257Core
import CriticalFK.P1257Joins

/-! P1257: decay of a whole trunk, for an arbitrary segment geometry (p. 178). -/
noncomputable section
open Set Filter
open scoped Topology
namespace CriticalFK.P1257
open S19

/-- Chaining along an interval in steps of length at most `h`. -/
theorem chain_bound {f : ℝ → ℝ → ℝ} {l h w : ℝ} (hh : 0 ≤ h)
    (tri : ∀ x y z, f x z ≤ f x y + f y z) (refl : ∀ x, f x x = 0)
    (step : ∀ x ∈ Icc 0 l, ∀ y ∈ Icc 0 l, |x-y| ≤ h → f x y ≤ w) :
    ∀ m : ℕ, ∀ x ∈ Icc 0 l, ∀ y ∈ Icc 0 l, x ≤ y → y - x ≤ m * h → f x y ≤ m * w := by
  intro m
  induction m with
  | zero =>
    intro x _ y _ hxy hd
    have : y = x := by simp only [Nat.cast_zero, zero_mul] at hd; linarith
    simp [this, refl]
  | succ m ih =>
    intro x hx y hy hxy hd
    push_cast at hd ⊢
    let z := max x (y - h)
    have hz : z ∈ Icc 0 l := ⟨hx.1.trans (le_max_left _ _), max_le hx.2 (by linarith [hy.2])⟩
    have hzy : z ≤ y := max_le hxy (by linarith)
    have h1 := ih x hx z hz (le_max_left _ _) (by
      rcases max_cases x (y-h) with ⟨e, _⟩ | ⟨e, _⟩
      · simp only [z, e, sub_self]; positivity
      · simp only [z, e]; linarith)
    have h2 := step z hz y hy (by
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith [le_max_right x (y-h)])
    linarith [tri x z y]

variable {g : SegmentGeometry ST1.Sphere ℕ} {L : ℝ}

/-- Trivial chronological cost. -/
theorem join_trivial (hg : Joins g L) (hL : 0 ≤ L) : ∀ u ∈ Icc 0 g.lifetime,
    ∀ v ∈ Icc 0 g.lifetime, g.distance (g.blue u) (g.blue v) ≤ (1 + |u-v|) * L := by
  obtain ⟨tri, symm, refl, one, -⟩ := hg
  have key : ∀ u ∈ Icc 0 g.lifetime, ∀ v ∈ Icc 0 g.lifetime, u ≤ v →
      g.distance (g.blue u) (g.blue v) ≤ (1 + |u-v|) * L := by
    intro u hu v hv huv
    have h := chain_bound (f := fun x y => g.distance (g.blue x) (g.blue y)) zero_le_one
      (fun x y z => tri _ _ _) (fun x => refl _) one ⌈v-u⌉₊ u hu v hv huv
      (by simpa using Nat.le_ceil (v-u))
    refine h.trans (mul_le_mul_of_nonneg_right ?_ hL)
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith [Nat.ceil_lt_add_one (sub_nonneg.mpr huv)]
  intro u hu v hv
  rcases le_total u v with h | h
  · exact key u hu v hv h
  · rw [symm, abs_sub_comm]; exact key v hv u hu h

theorem modulus_bddAbove (hg : Joins g L) (hL : 0 ≤ L) (T : ℝ) (N : ℕ) :
    ∀ r ∈ {r | ∃ u ∈ Icc 0 g.lifetime, ∃ v ∈ Icc 0 g.lifetime,
      |u - v| ≤ timeWidth T N ∧ r = g.distance (g.blue u) (g.blue v)},
      r ≤ (1 + timeWidth T N) * L := by
  rintro r ⟨u, hu, v, hv, h, rfl⟩
  exact (join_trivial hg hL u hu v hv).trans (mul_le_mul_of_nonneg_right (by linarith) hL)

theorem modulus_trivial (hg : Joins g L) (hL : 0 ≤ L) (hl : 0 ≤ g.lifetime)
    {T : ℝ} (hT : 0 ≤ T) (N : ℕ) : joiningModulus g T N ≤ (1 + timeWidth T N) * L := by
  refine csSup_le ⟨_, 0, ⟨le_rfl, hl⟩, 0, ⟨le_rfl, hl⟩, ?_, rfl⟩ (modulus_bddAbove hg hL T N)
  rw [sub_zero, abs_zero]; exact mul_nonneg hT (Real.exp_pos _).le

theorem le_modulus (hg : Joins g L) (hL : 0 ≤ L) {T : ℝ} {N : ℕ} {u v : ℝ}
    (hu : u ∈ Icc 0 g.lifetime) (hv : v ∈ Icc 0 g.lifetime) (h : |u-v| ≤ timeWidth T N) :
    g.distance (g.blue u) (g.blue v) ≤ joiningModulus g T N :=
  le_csSup ⟨_, modulus_bddAbove hg hL T N⟩ ⟨u, hu, v, hv, h, rfl⟩

/-- The whole trunk is covered by `⌈exp N⌉` intervals of level `N`. -/
theorem whole_trunk (hg : Joins g L) (hL : 0 ≤ L) {T : ℝ} (hT : 0 ≤ T)
    (hl : g.lifetime ≤ T) (N : ℕ) {w : ℝ} (hw : joiningModulus g T N ≤ w) (hw0 : 0 ≤ w) :
    ∀ u ∈ Icc 0 g.lifetime, ∀ v ∈ Icc 0 g.lifetime,
      g.distance (g.blue u) (g.blue v) ≤ 2 * Real.exp N * w := by
  have hh : 0 ≤ timeWidth T N := mul_nonneg hT (Real.exp_pos _).le
  have he : (1:ℝ) ≤ Real.exp N := Real.one_le_exp (Nat.cast_nonneg N)
  have key : ∀ u ∈ Icc 0 g.lifetime, ∀ v ∈ Icc 0 g.lifetime, u ≤ v →
      g.distance (g.blue u) (g.blue v) ≤ 2 * Real.exp N * w := by
    intro u hu v hv huv
    have h := chain_bound (f := fun x y => g.distance (g.blue x) (g.blue y)) hh
      (fun x y z => hg.1 _ _ _) (fun x => hg.2.2.1 _)
      (fun x hx y hy hxy => (le_modulus hg hL hx hy hxy).trans hw)
      ⌈Real.exp N⌉₊ u hu v hv huv (by
        calc v - u ≤ T := by linarith [hu.1, hv.2]
          _ = Real.exp N * timeWidth T N := by
            unfold timeWidth
            rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
          _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) hh)
    refine h.trans (mul_le_mul_of_nonneg_right ?_ hw0)
    linarith [Nat.ceil_lt_add_one (Real.exp_pos N).le]
  intro u hu v hv
  rcases le_total u v with h | h
  · exact key u hu v hv h
  · rw [hg.2.1]; exact key v hv u hu h

end CriticalFK.P1257
