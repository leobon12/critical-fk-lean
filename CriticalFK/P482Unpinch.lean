import CriticalFK.P482Cells

/-! **Removal of short pinches.** The homeomorphisms of the closed cells together are an embedded ring; its radial
squeeze takes the given ring near to the circle, every point near to its angle. -/
noncomputable section
open Set Filter Topology Metric Complex
namespace CriticalFK.P482
open InteractingSLE.WangWu

open scoped Classical in
/-- The chosen homeomorphism of a cell; it depends only on the boundary map. -/
def sqMap (f : ℂ → ℂ) : ℂ ≃ₜ ℂ :=
  if h : ContinuousOn f bd ∧ InjOn f bd then (square_ext h.1 h.2).choose else Homeomorph.refl ℂ

variable {Q : ℝ → ℝ → ℂ} {k m M : ℤ} {c : ℤ → ℤ}

def H (Q : ℝ → ℝ → ℂ) (k : ℤ) (c : ℤ → ℤ) (l : ℤ) : ℂ ≃ₜ ℂ := sqMap (φ Q k c l)

/-- Heights are cut off to `[0,1]`. -/
def cl (s : ℝ) : ℝ := max 0 (min 1 s)
theorem cl_mem (s : ℝ) : cl s ∈ Icc (0:ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
theorem cl_eq {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : cl s = s := by
  unfold cl; rw [min_eq_right hs.2, max_eq_right hs.1]
theorem cl_cont : Continuous cl := by unfold cl; fun_prop

/-- The new ring; `M` cells of equal angle. -/
def newRing (Q : ℝ → ℝ → ℂ) (k M : ℤ) (c : ℤ → ℤ) (θ s : ℝ) : ℂ :=
  H Q k c ⌊θ * M⌋ ⟨Int.fract (θ * M), cl s⟩

variable (h : Good Q k m M c)
include h

theorem Good.H_spec (l : ℤ) : EqOn (H Q k c l) (φ Q k c l) bd ∧ H Q k c l '' sqo = jordanIn (C Q k c l) := by
  have h1 : ContinuousOn (φ Q k c l) bd ∧ InjOn (φ Q k c l) bd := ⟨h.φ_cont l, h.φ_inj l⟩
  unfold H sqMap
  rw [dite_eq_left h1]
  exact ⟨(square_ext h1.1 h1.2).choose_spec.1, (square_ext h1.1 h1.2).choose_spec.2.1⟩

theorem Good.φ_per (l : ℤ) : φ Q k c (l + M) = φ Q k c l := by
  funext z
  have e := h.shift l 1
  have e1 := h.T_shift l 1 z.re
  rw [one_mul] at e e1
  have hk := h.kR.ne'
  unfold φ
  rw [e, e1, Int.cast_one, h.ring.per, one_mul,
    show ((c l : ℝ) + k + z.re) / k = (c l + z.re) / k + 1 by field_simp; ring, h.ring.per]

theorem Good.H_per (l : ℤ) : H Q k c (l + M) = H Q k c l := by unfold H; rw [h.φ_per]

theorem Good.H_glue (l : ℤ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : H Q k c l ⟨1, s⟩ = H Q k c (l + 1) ⟨0, s⟩ := by
  rw [(h.H_spec l).1 ⟨⟨by simp, hs⟩, by simp⟩, (h.H_spec (l + 1)).1 ⟨⟨by simp, hs⟩, by simp⟩,
    h.φ_eq l (Or.inr (Or.inl rfl)), h.φ_eq (l + 1) (Or.inl rfl)]
  simp only [T_one, T_zero]

/-- The new ring on a whole closed cell. -/
theorem Good.new_eq (l : ℤ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (s : ℝ) :
    newRing Q k M c ((l + x) / M) s = H Q k c l ⟨x, cl s⟩ := by
  have hM : (M : ℝ) ≠ 0 := by have := h.sel.pos; exact_mod_cast this.ne'
  unfold newRing
  rw [div_mul_cancel₀ _ hM]
  rcases hx.2.eq_or_lt with h1 | h1
  · rw [h1, show (l : ℝ) + 1 = ((l + 1 : ℤ) : ℝ) by push_cast; ring, Int.floor_intCast, Int.fract_intCast,
      h.H_glue l (cl_mem s)]
  · have : ⌊(l : ℝ) + x⌋ = l := by rw [Int.floor_eq_iff]; constructor <;> linarith [hx.1]
    rw [Int.fract, this, add_sub_cancel_left]

theorem Good.new_cont : Continuous fun p : ℝ × ℝ => newRing Q k M c p.1 p.2 := by
  have hM : (0 : ℝ) < M := by have := h.sel.pos; exact_mod_cast this
  let S : ℤ → Set (ℝ × ℝ) := fun l => {p | (l : ℝ) ≤ p.1 * M ∧ p.1 * M ≤ l + 1}
  have hS : LocallyFinite S := by
    intro p
    refine ⟨{q | p.1 * M - 1 < q.1 * M ∧ q.1 * M < p.1 * M + 1}, ?_, ?_⟩
    · have o1 : IsOpen {q : ℝ × ℝ | p.1 * M - 1 < q.1 * M} := isOpen_lt (by fun_prop) (by fun_prop)
      have o2 : IsOpen {q : ℝ × ℝ | q.1 * M < p.1 * M + 1} := isOpen_lt (by fun_prop) (by fun_prop)
      exact (o1.inter o2).mem_nhds ⟨by simp, by simp⟩
    · refine (Set.finite_Icc (⌊p.1 * M⌋ - 3) (⌊p.1 * M⌋ + 3)).subset ?_
      rintro l ⟨q, ⟨a, b⟩, a', b'⟩
      have h1 := Int.floor_le (p.1 * M); have h2 := Int.lt_floor_add_one (p.1 * M)
      constructor
      · have : ((⌊p.1 * M⌋ - 3 : ℤ) : ℝ) < l := by push_cast; linarith
        exact_mod_cast this.le
      · have : (l : ℝ) < ((⌊p.1 * M⌋ + 3 : ℤ) : ℝ) := by push_cast; linarith
        exact_mod_cast this.le
  refine hS.continuous ?_ (fun l => ?_) fun l => ?_
  · refine eq_univ_of_forall fun p => mem_iUnion.2 ⟨⌊p.1 * M⌋, Int.floor_le _, (Int.lt_floor_add_one _).le⟩
  · have o1 : IsClosed {p : ℝ × ℝ | (l : ℝ) ≤ p.1 * M} := isClosed_le (by fun_prop) (by fun_prop)
    have o2 : IsClosed {p : ℝ × ℝ | p.1 * M ≤ (l : ℝ) + 1} := isClosed_le (by fun_prop) (by fun_prop)
    exact o1.inter o2
  · have h1 : Continuous fun p : ℝ × ℝ => H Q k c l ((p.1 * M - l : ℝ) + (cl p.2 : ℝ) * I) :=
      (H Q k c l).continuous.comp ((continuous_ofReal.comp (by fun_prop)).add
        ((continuous_ofReal.comp (cl_cont.comp continuous_snd)).mul continuous_const))
    refine h1.continuousOn.congr fun p hp => ?_
    have h2 := h.new_eq l (x := p.1 * M - l) ⟨by linarith [hp.1], by linarith [hp.2]⟩ p.2
    rw [add_sub_cancel, mul_div_cancel_right₀ _ hM.ne'] at h2
    dsimp only
    rw [h2]; congr 1; apply Complex.ext <;> simp

theorem Good.new_split (θ : ℝ) : ∃ l : ℤ, ∃ x ∈ Ico (0:ℝ) 1, θ = (l + x) / M ∧
    ∀ s ∈ Icc (0:ℝ) 1, newRing Q k M c θ s = H Q k c l ⟨x, s⟩ := by
  have hM : (0 : ℝ) < M := by have := h.sel.pos; exact_mod_cast this
  refine ⟨⌊θ * M⌋, Int.fract (θ * M), ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_, fun s hs => ?_⟩
  · rw [Int.floor_add_fract, mul_div_cancel_right₀ _ hM.ne']
  · rw [newRing, cl_eq hs]

/-- Two points of the closed square cells have the same place only if cells and points are the same. -/
theorem Good.H_inj {l j : ℤ} {x y s r : ℝ} (hx : x ∈ Ico (0:ℝ) 1) (hy : y ∈ Ico (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1)
    (hr : r ∈ Icc (0:ℝ) 1) (e : H Q k c l ⟨x, s⟩ = H Q k c j ⟨y, r⟩) : M ∣ l - j ∧ x = y ∧ s = r := by
  by_cases hd : M ∣ l - j
  · obtain ⟨n, hn⟩ := hd
    have hp : ∀ n : ℤ, H Q k c (j + n * M) = H Q k c j := by
      intro n
      have : Function.Periodic (H Q k c) M := h.H_per
      simpa using this.int_mul n j
    rw [show l = j + n * M by linarith [mul_comm M n], hp] at e
    have := (H Q k c j).injective e
    exact ⟨⟨n, hn⟩, congrArg re this, congrArg im this⟩
  · exfalso
    have hd' : ¬ M ∣ j - l := fun h1 => hd ((dvd_sub_comm).1 h1)
    rcases sq_split (z := ⟨x, s⟩) ⟨⟨hx.1, hx.2.le⟩, hs⟩ with h1 | h1 <;>
      rcases sq_split (z := ⟨y, r⟩) ⟨⟨hy.1, hy.2.le⟩, hr⟩ with h2 | h2
    · -- both on the boundaries
      rw [(h.H_spec l).1 h1, (h.H_spec j).1 h2] at e
      by_cases a : s = 0 <;> by_cases b : r = 0
      · simp only [φ, a, b, ite_true] at e
        exact hd (h.inj _ _ _ hx _ hy e).1
      · rw [h.φ_eq j (Or.inr (Or.inr b)), φ, ite_eq_left (show (⟨x, s⟩ : ℂ).im = 0 from a)] at e
        exact b (h.ring.inj _ _ _ ⟨lt_of_le_of_ne hr.1 (Ne.symm b), hr.2⟩ 0 (by simp) e.symm).1
      · rw [h.φ_eq l (Or.inr (Or.inr a)), φ, ite_eq_left (show (⟨y, r⟩ : ℂ).im = 0 from b)] at e
        exact a (h.ring.inj _ _ _ ⟨lt_of_le_of_ne hs.1 (Ne.symm a), hs.2⟩ 0 (by simp) e).1
      · rw [h.φ_eq l (Or.inr (Or.inr a)), h.φ_eq j (Or.inr (Or.inr b))] at e
        obtain ⟨-, n, hn⟩ := h.ring.inj _ _ _ ⟨lt_of_le_of_ne hs.1 (Ne.symm a), hs.2⟩ _ hr e
        have e1 : T k c l x = T k c (j + n * M) y := by
          rw [h.T_shift]; have hn' : T k c l x - T k c j y = n := hn; linarith
        obtain ⟨p1, p2⟩ := h.T_le (l := l) (x := x) ⟨hx.1, hx.2.le⟩
        obtain ⟨q1, q2⟩ := h.T_le (l := j + n * M) (x := y) ⟨hy.1, hy.2.le⟩
        have g1 : T k c l x * k < c (l + 1) := by
          have := h.lt l
          rw [T, div_mul_cancel₀ _ h.kR.ne']; nlinarith [hx.1, hx.2]
        have g2 : T k c (j + n * M) y * k < c (j + n * M + 1) := by
          have := h.lt (j + n * M)
          rw [T, div_mul_cancel₀ _ h.kR.ne']; nlinarith [hy.1, hy.2]
        rw [← e1] at q1 g2
        have f1 : c l < c (j + n * M + 1) := by exact_mod_cast p1.trans_lt g2
        have f2 : c (j + n * M) < c (l + 1) := by exact_mod_cast q1.trans_lt g1
        have f1 := h.sel.mono.lt_iff_lt.1 f1
        have f2 := h.sel.mono.lt_iff_lt.1 f2
        exact hd ⟨n, by rw [mul_comm]; omega⟩
    · refine h.In_C hd' (z := H Q k c l ⟨x, s⟩) ?_ ?_
      · rw [(h.H_spec l).1 h1]; exact mem_image_of_mem _ h1
      · rw [e, ← (h.H_spec j).2]; exact mem_image_of_mem _ h2
    · refine h.In_C hd (z := H Q k c j ⟨y, r⟩) ?_ ?_
      · rw [(h.H_spec j).1 h2]; exact mem_image_of_mem _ h2
      · rw [← e, ← (h.H_spec l).2]; exact mem_image_of_mem _ h1
    · refine disjoint_left.1 (h.In_In hd) (?_ : H Q k c l ⟨x, s⟩ ∈ _) ?_
      · rw [← (h.H_spec l).2]; exact mem_image_of_mem _ h1
      · rw [e, ← (h.H_spec j).2]; exact mem_image_of_mem _ h2

theorem Good.H_top (l : ℤ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : H Q k c l ⟨x, 1⟩ = Q (T k c l x) 1 := by
  rw [(h.H_spec l).1 ⟨⟨hx, by simp⟩, by simp⟩, h.φ_eq l (Or.inr (Or.inr one_ne_zero))]

theorem Good.new_inj (θ θ' : ℝ) {s s' : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (hs' : s' ∈ Icc (0:ℝ) 1)
    (e : newRing Q k M c θ s = newRing Q k M c θ' s') : s = s' ∧ ∃ n : ℤ, θ - θ' = n := by
  have hM : (M : ℝ) ≠ 0 := by have := h.sel.pos; exact_mod_cast this.ne'
  obtain ⟨l, x, hx, rfl, h1⟩ := h.new_split θ
  obtain ⟨j, y, hy, rfl, h2⟩ := h.new_split θ'
  rw [h1 s hs, h2 s' hs'] at e
  obtain ⟨⟨n, hn⟩, rfl, h3⟩ := h.H_inj hx hy hs hs' e
  refine ⟨h3, n, ?_⟩
  have : (l : ℝ) - j = M * n := by exact_mod_cast hn
  field_simp; linarith

/-- Every angle lies in a cell. -/
theorem Good.cell_of (θ : ℝ) : ∃ l : ℤ, ∃ x ∈ Icc (0:ℝ) 1, θ = T k c l x := by
  have hk := h.kR
  have hf := Int.floor_le ((θ * k - c 0) / k)
  have hf' := Int.lt_floor_add_one ((θ * k - c 0) / k)
  rw [le_div_iff₀ hk] at hf
  rw [div_lt_iff₀ hk] at hf'
  set n := ⌊(θ * k - c 0) / k⌋
  obtain ⟨l, h1, h2⟩ := Int.exists_greatest_of_bdd (P := fun l : ℤ => (c l : ℝ) ≤ θ * k)
    ⟨0 + (n + 1) * M, fun z hz => by
      by_contra hn
      have : (c (0 + (n + 1) * M) : ℝ) ≤ c z := by exact_mod_cast h.sel.mono.monotone (not_le.1 hn).le
      rw [h.shift] at this; push_cast at this; linarith⟩
    ⟨0 + n * M, by rw [h.shift]; linarith⟩
  have h3 : θ * k < c (l + 1) := by
    by_contra hn
    have := h2 (l + 1) (not_lt.1 hn); omega
  have h4 := h.lt l
  have h5 : (0:ℝ) < c (l + 1) - c l := by linarith
  refine ⟨l, (θ * k - c l) / (c (l + 1) - c l), ⟨div_nonneg (by linarith) h5.le, ?_⟩, ?_⟩
  · rw [div_le_one h5]; linarith
  · rw [T, div_mul_cancel₀ _ h5.ne', add_sub_cancel, mul_div_cancel_right₀ _ hk.ne']

theorem Good.new_ring : Ring (newRing Q k M c) := by
  have hM : (M : ℝ) ≠ 0 := by have := h.sel.pos; exact_mod_cast this.ne'
  refine ⟨h.new_cont, fun θ s => ?_, fun θ => ?_, fun θ s hs => ?_, fun θ θ' s hs s' hs' e =>
    h.new_inj θ θ' ⟨hs.1.le, hs.2⟩ hs' e, fun u hu => ?_⟩
  · unfold newRing
    rw [show (θ + 1) * M = θ * M + (M : ℤ) by ring, Int.floor_add_intCast, Int.fract_add_intCast, h.H_per]
  · obtain ⟨l, x, hx, -, h1⟩ := h.new_split θ
    rw [h1 1 (by simp), h.H_top l ⟨hx.1, hx.2.le⟩, h.ring.top]
  · obtain ⟨l, x, hx, -, h1⟩ := h.new_split θ
    rw [h1 s ⟨hs.1, hs.2.le⟩]
    rcases sq_split (z := ⟨x, s⟩) ⟨⟨hx.1, hx.2.le⟩, ⟨hs.1, hs.2.le⟩⟩ with h2 | h2
    · rw [(h.H_spec l).1 h2]
      unfold φ
      split_ifs
      · exact h.ring.low _ _ (by simp)
      · exact h.ring.low _ _ hs
    · exact mem_ball_zero_iff.1 (h.In_ball l ((h.H_spec l).2 ▸ mem_image_of_mem _ h2))
  · obtain ⟨θ, rfl⟩ := h.ring.onto u hu
    obtain ⟨l, x, hx, e⟩ := h.cell_of θ
    refine ⟨(l + x) / M, ?_⟩
    rw [h.new_eq l hx, cl_eq (by simp), h.H_top l hx, e]

/-- **The ring near to the circle, every point near to its angle.** -/
theorem Good.unpinch {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ W : ℂ ≃ₜ ℂ, W '' closedBall 0 1 = closedBall 0 1 ∧ W '' sphere 0 1 = sphere 0 1 ∧
      ∀ θ, ∀ s ∈ Icc (0:ℝ) 1, ∃ θ', |θ - θ'| ≤ ((m : ℝ) + 1) / k ∧ ∃ r ∈ Icc (1 - ρ) 1,
        W (Q θ s) = (r : ℂ) * Q θ' 1 := by
  obtain ⟨W, h1, h2, h3⟩ := squeeze h.new_ring
    (fun θ θ' e => (h.new_inj θ θ' (by simp) (by simp) e).2) hρ hρ1
  refine ⟨W, h1, h2, fun θ s hs => ?_⟩
  obtain ⟨l, x, hx, rfl⟩ := h.cell_of θ
  obtain ⟨z, hz, e⟩ : ∃ z ∈ sq, H Q k c l z = Q (T k c l x) s := by
    rcases h.cover l hx hs with ⟨z, hz, e⟩ | hi
    · exact ⟨z, hz.1, ((h.H_spec l).1 hz).trans e⟩
    · rw [← (h.H_spec l).2] at hi
      obtain ⟨z, hz, e⟩ := hi
      exact ⟨z, ⟨⟨hz.1.1.le, hz.1.2.le⟩, ⟨hz.2.1.le, hz.2.2.le⟩⟩, e⟩
  refine ⟨T k c l z.re, ?_, 1 - ρ * (1 - z.im), ⟨by nlinarith [hz.2.1], by nlinarith [hz.2.2]⟩, ?_⟩
  · have g1 := h.lt l
    have g2 : (c (l + 1) : ℝ) ≤ c l + 1 + m := by exact_mod_cast h.sel.gap l
    have hk := h.kR
    rw [T, T, ← sub_div, abs_div, abs_of_pos hk, div_le_div_iff_of_pos_right hk, abs_le]
    constructor <;> nlinarith [hx.1, hx.2, hz.1.1, hz.1.2]
  · have h4 := h.new_eq l hz.1 z.im
    rw [cl_eq hz.2, show (⟨z.re, z.im⟩ : ℂ) = z from rfl, e] at h4
    rw [← h4, h3 _ _ hz.2, h.new_eq l hz.1, cl_eq (by simp), h.H_top l hz.1]

#print axioms Good.unpinch
end CriticalFK.P482
