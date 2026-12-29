import CriticalFK.P225Change

/-!
# P225: the regions of the reader

`Wr O` is the component of `H ∩ O` which has the root on its boundary, `Jr O` the inner real points. A path in the closed half-plane
from the root stays in `Wr O ∪ Jr O` as long as it is in `O` (`stay`). `inner`: the closure of `Wr O` in a larger open set.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace CriticalFK.P225

open IGBlueprint IGBlueprint.Lib
open QuantumZipper (Hbar)

theorem half_ball_ne {z : ℂ} (hz : 0 ≤ z.im) {r : ℝ} (hr : 0 < r) : (H ∩ ball z r).Nonempty := by
  refine ⟨z + (r / 2 : ℝ) * Complex.I, ?_, ?_⟩
  · show 0 < (z + (r / 2 : ℝ) * Complex.I).im
    rw [Complex.add_im, Complex.im_ofReal_mul, Complex.I_im, mul_one]; linarith
  · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith

/-- The component at the root. -/
def Wr (O : Set ℂ) : Set ℂ := {z | ∃ S ⊆ H ∩ O, IsPreconnected S ∧ z ∈ S ∧ ∃ r > 0, H ∩ ball 0 r ⊆ S}

/-- Its inner real points. -/
def Jr (O : Set ℂ) : Set ℝ := {x | (x : ℂ) ∈ O ∧ ∃ r > 0, H ∩ ball (x : ℂ) r ⊆ Wr O}

variable {O O' : Set ℂ}

theorem Wr_sub : Wr O ⊆ H ∩ O := fun _ ⟨_, h, _, hz, _⟩ => h hz

theorem Wr_root (hO : IsOpen O) (h0 : (0 : ℂ) ∈ O) : ∃ r > 0, H ∩ ball 0 r ⊆ Wr O := by
  obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.1 hO 0 h0
  exact ⟨r, hr, fun z hz => ⟨H ∩ ball 0 r, inter_subset_inter_right _ h, half_ball_pre 0 r, hz, r, hr, Subset.rfl⟩⟩

theorem Wr_pre (hO : IsOpen O) (h0 : (0 : ℂ) ∈ O) : IsPreconnected (Wr O) := by
  obtain ⟨r, hr, h⟩ := Wr_root hO h0
  obtain ⟨p, hp⟩ := half_ball_ne (z := 0) le_rfl hr
  have e : Wr O = ⋃₀ {S | S ⊆ H ∩ O ∧ IsPreconnected S ∧ p ∈ S ∧ ∃ r > 0, H ∩ ball 0 r ⊆ S} := by
    ext z
    constructor
    · rintro ⟨S, h1, h2, h3, ρ, hρ, h4⟩
      refine ⟨S ∪ H ∩ ball 0 r, ⟨union_subset h1 (h.trans Wr_sub), ?_, Or.inr hp, ρ, hρ, h4.trans subset_union_left⟩, Or.inl h3⟩
      obtain ⟨q, hq⟩ := half_ball_ne (z := 0) le_rfl (lt_min hr hρ)
      exact h2.union q (h4 ⟨hq.1, ball_subset_ball (min_le_right _ _) hq.2⟩) ⟨hq.1, ball_subset_ball (min_le_left _ _) hq.2⟩ (half_ball_pre 0 r)
    · rintro ⟨S, ⟨h1, h2, -, h4⟩, h5⟩; exact ⟨S, h1, h2, h5, h4⟩
  rw [e]
  exact isPreconnected_sUnion p _ (fun S hS => hS.2.2.1) fun S hS => hS.2.1

/-- A connected set of `H ∩ O` which meets the component is in it. -/
theorem Wr_absorb {S : Set ℂ} (hS : S ⊆ H ∩ O) (hp : IsPreconnected S) (hm : (S ∩ Wr O).Nonempty) : S ⊆ Wr O := by
  obtain ⟨z, hz, S', h1, h2, h3, r, hr, h4⟩ := hm
  exact fun y hy => ⟨S ∪ S', union_subset hS h1, hp.union z hz h3 h2, Or.inl hy, r, hr, h4.trans subset_union_right⟩

theorem Wr_open (hO : IsOpen O) : IsOpen (Wr O) := by
  refine Metric.isOpen_iff.2 fun z hz => ?_
  obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.1 (QuantumZipper.isOpen_H.inter hO) z (Wr_sub hz)
  exact ⟨r, hr, Wr_absorb h (convex_ball z r).isPreconnected ⟨z, mem_ball_self hr, hz⟩⟩

theorem ball_real {x y s : ℝ} : (y : ℂ) ∈ ball (x : ℂ) s ↔ y ∈ Ioo (x - s) (x + s) := by
  rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt, mem_Ioo]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- A small ball about a point of the closed half-plane: all of it is in the region, or nothing. -/
theorem ball_cases (hO : IsOpen O) {z : ℂ} (hz : 0 ≤ z.im) (hzO : z ∈ O) : ∃ r > 0, ball z r ⊆ O ∧
    ((ball z r ∩ Hbar ⊆ Wr O ∪ Complex.ofReal '' Jr O ∧ H ∩ ball z r ⊆ Wr O) ∨ Disjoint (ball z r) (Wr O ∪ Complex.ofReal '' Jr O)) := by
  obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.1 hO z hzO
  refine ⟨r, hr, h, ?_⟩
  have h1 : H ∩ ball z r ⊆ H ∩ O := inter_subset_inter_right _ h
  by_cases hm : ((H ∩ ball z r) ∩ Wr O).Nonempty
  · left
    have h2 := Wr_absorb h1 (half_ball_pre z r) hm
    refine ⟨fun y hy => ?_, h2⟩
    rcases (show (0 : ℝ) ≤ y.im from hy.2).eq_or_lt with h3 | h3
    · obtain ⟨ρ, hρ, h4⟩ := Metric.isOpen_iff.1 isOpen_ball y hy.1
      have e : ((y.re : ℝ) : ℂ) = y := Complex.ext rfl (by simp [← h3])
      exact Or.inr ⟨y.re, ⟨by rw [e]; exact h hy.1, ρ, hρ, by rw [e]; exact (inter_subset_inter_right _ h4).trans h2⟩, e⟩
    · exact Or.inl (h2 ⟨h3, hy.1⟩)
  · right
    refine disjoint_left.2 fun y hy hy' => hm ?_
    rcases hy' with hy' | ⟨x, ⟨-, ρ, hρ, h4⟩, rfl⟩
    · exact ⟨y, ⟨(Wr_sub hy').1, hy⟩, hy'⟩
    · obtain ⟨ρ', hρ', h5⟩ := Metric.isOpen_iff.1 isOpen_ball _ hy
      obtain ⟨q, hq⟩ := half_ball_ne (z := (x : ℂ)) (by simp) (lt_min hρ hρ')
      exact ⟨q, ⟨hq.1, h5 (ball_subset_ball (min_le_right _ _) hq.2)⟩, h4 ⟨hq.1, ball_subset_ball (min_le_left _ _) hq.2⟩⟩

theorem Jr_nhd (hO : IsOpen O) : ∀ x ∈ Jr O, ∃ r > 0, H ∩ ball (x : ℂ) r ⊆ Wr O ∧ Ioo (x - r) (x + r) ⊆ Jr O := by
  rintro x hx
  obtain ⟨r, hr, h1, h2⟩ := ball_cases hO (z := (x : ℂ)) (by simp) hx.1
  rcases h2 with h2 | h2
  · refine ⟨r, hr, h2.2, fun y hy => ?_⟩
    rcases h2.1 ⟨ball_real.2 hy, by show (0 : ℝ) ≤ ((y : ℝ) : ℂ).im; simp⟩ with h3 | ⟨y', h3, e⟩
    · have h4 : (0 : ℝ) < ((y : ℝ) : ℂ).im := (Wr_sub h3).1
      simp at h4
    · rwa [← Complex.ofReal_injective e]
  · exact absurd (Or.inr ⟨x, hx, rfl⟩) (disjoint_left.1 h2 (mem_ball_self hr))

theorem Jr_zero (hO : IsOpen O) (h0 : (0 : ℂ) ∈ O) : (0 : ℝ) ∈ Jr O := by
  obtain ⟨r, hr, h⟩ := Wr_root hO h0
  exact ⟨by simpa using h0, r, hr, by simpa using h⟩

/-- **A connected set of the closed half-plane in `O` with the root is in the region.** -/
theorem stay (hO : IsOpen O) {S : Set ℂ} (hS : IsPreconnected S) (hSO : S ⊆ O) (hSH : S ⊆ Hbar) (h0 : (0 : ℂ) ∈ S) :
    S ⊆ Wr O ∪ Complex.ofReal '' Jr O := by
  set Rg := Wr O ∪ Complex.ofReal '' Jr O with hRg
  have hr0 : (0 : ℂ) ∈ Rg := Or.inr ⟨0, Jr_zero hO (hSO h0), Complex.ofReal_zero⟩
  let A : Set ℂ := {z | ∃ r > 0, ball z r ∩ Hbar ⊆ Rg}
  let B : Set ℂ := {z | ∃ r > 0, Disjoint (ball z r) Rg}
  have hA : IsOpen A := Metric.isOpen_iff.2 fun z ⟨r, hr, h⟩ => ⟨r / 2, by linarith, fun y hy => ⟨r / 2, by linarith,
    (inter_subset_inter_left _ (ball_subset_ball' (by linarith [mem_ball.1 hy]))).trans h⟩⟩
  have hB : IsOpen B := Metric.isOpen_iff.2 fun z ⟨r, hr, h⟩ => ⟨r / 2, by linarith, fun y hy => ⟨r / 2, by linarith,
    h.mono_left (ball_subset_ball' (by linarith [mem_ball.1 hy]))⟩⟩
  have hcov : S ⊆ A ∪ B := fun z hz => by
    obtain ⟨r, hr, -, h | h⟩ := ball_cases hO (hSH hz) (hSO hz)
    · exact Or.inl ⟨r, hr, h.1⟩
    · exact Or.inr ⟨r, hr, h⟩
  have hA0 : (0 : ℂ) ∈ A := by
    rcases hcov h0 with h | ⟨r, hr, h⟩
    · exact h
    · exact absurd hr0 (disjoint_left.1 h (mem_ball_self hr))
  intro z hz
  by_contra hn
  have hzB : z ∈ B := by
    rcases hcov hz with ⟨r, hr, h⟩ | h
    · exact absurd (h ⟨mem_ball_self hr, hSH hz⟩) hn
    · exact h
  obtain ⟨y, hy, ⟨r, hr, h1⟩, ⟨r', hr', h2⟩⟩ := hS A B hA hB hcov ⟨0, h0, hA0⟩ ⟨z, hz, hzB⟩
  exact disjoint_left.1 h2 (mem_ball_self hr') (h1 ⟨mem_ball_self hr, hSH hy⟩)

/-- **The closure of the region is in the region of a larger open set.** -/
theorem inner (hO' : IsOpen O') (h : closure O ⊆ O') :
    Wr O ⊆ Wr O' ∧ closure (Wr O) ∩ H ⊆ Wr O' ∧ ∀ x : ℝ, (x : ℂ) ∈ closure (Wr O) → x ∈ Jr O' := by
  have hs : O ⊆ O' := subset_closure.trans h
  have h1 : Wr O ⊆ Wr O' := fun z ⟨S, a, b⟩ => ⟨S, a.trans (inter_subset_inter_right _ hs), b⟩
  have h2 : ∀ z ∈ closure (Wr O), 0 ≤ z.im → ∃ r > 0, H ∩ ball z r ⊆ Wr O' := fun z hz hz' => by
    have hzO : z ∈ O' := h (closure_mono (Wr_sub.trans inter_subset_right) hz)
    obtain ⟨r, hr, -, h3 | h3⟩ := ball_cases hO' hz' hzO
    · exact ⟨r, hr, h3.2⟩
    · obtain ⟨y, hy, hy'⟩ := Metric.mem_closure_iff.1 hz r hr
      exact absurd (Or.inl (h1 hy)) (disjoint_left.1 h3 (by rwa [mem_ball, dist_comm]))
  refine ⟨h1, fun z hz => ?_, fun x hx => ⟨h (closure_mono (Wr_sub.trans inter_subset_right) hx), h2 _ hx (by simp)⟩⟩
  obtain ⟨r, hr, h3⟩ := h2 z hz.1 (show (0 : ℝ) < z.im from hz.2).le
  exact h3 ⟨hz.2, mem_ball_self hr⟩

end CriticalFK.P225
