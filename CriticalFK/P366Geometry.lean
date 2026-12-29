import CriticalFK.S17DefsExtraction
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.Connected

/-! P366: chains of round discs. An invariant which survives both the crossing
and the containment of successive discs replaces the surgery of p.158. -/
noncomputable section
open Set Metric
open scoped ENNReal
namespace CriticalFK.P366

/-- A round circle which reaches a closed disc meets its boundary, or lies in
the disc together with its own disc. -/
theorem circle_dichotomy (c c' : ℂ) {R R' : ℝ} (hR : 0 < R) (q : ℂ)
    (hq : dist q c = R) (hq' : dist q c' ≤ R') :
    (∃ p, dist p c = R ∧ dist p c' = R') ∨ closedBall c R ⊆ closedBall c' R' := by
  by_cases h : ∀ p ∈ sphere c R, dist p c' ≤ R'
  · right
    have hs : sphere c R ⊆ closedBall c' R' := fun p hp => h p hp
    rw [← convexHull_sphere_eq_closedBall c hR.le]
    exact convexHull_min hs (convex_closedBall c' R')
  · left
    push Not at h
    obtain ⟨p, hp, hpR⟩ := h
    have hc : IsPreconnected (sphere c R) := by
      apply isPreconnected_sphere
      rw [Complex.rank_real_complex]
      exact Cardinal.one_lt_two
    obtain ⟨z, hz, hz'⟩ := hc.intermediate_value (f := fun z => dist z c') (a := q) (b := p)
      hq hp (by fun_prop) ⟨hq', hpR.le⟩
    exact ⟨z, hz, hz'⟩

/-- `x` lies in the disc, or its boundary has a point at charge at most `A`. -/
def Near (x : ℂ) (F : ℂ → ℝ≥0∞) (A : ℝ≥0∞) (c : ℂ) (R : ℝ) : Prop :=
  x ∈ closedBall c R ∨ ∃ q, dist q c = R ∧ F q ≤ A

/-- The invariant: every closed disc containing the present disc is near `x`. -/
def Inv (x : ℂ) (F : ℂ → ℝ≥0∞) (A : ℝ≥0∞) (c : ℂ) (R : ℝ) : Prop :=
  ∀ c' R', closedBall c R ⊆ closedBall c' R' → Near x F A c' R'

theorem inv_start {x : ℂ} {F : ℂ → ℝ≥0∞} {A : ℝ≥0∞} {c : ℂ} {R : ℝ}
    (hx : x ∈ closedBall c R) : Inv x F A c R := fun _ _ h => Or.inl (h hx)

theorem inv_step {x : ℂ} {F : ℂ → ℝ≥0∞} {A e W : ℝ≥0∞} {c c₁ : ℂ} {R R₁ : ℝ}
    (hR : 0 < R) (hA : e ≤ A) (h : Inv x F A c R)
    (he : x ∈ closedBall c R → ∀ p, dist p c = R → F p ≤ e)
    (hW : ∀ p q, dist p c = R → dist q c = R → F p ≤ F q + W)
    (q : ℂ) (hq : dist q c = R) (hq₁ : dist q c₁ ≤ R₁) :
    Inv x F (A + W) c₁ R₁ := by
  intro c' R' hsub
  have hall : ∀ p, dist p c = R → F p ≤ A + W := by
    intro p hp
    rcases h c R Subset.rfl with hx | ⟨z, hz, hz'⟩
    · exact ((he hx p hp).trans hA).trans le_self_add
    · exact (hW p z hp hz).trans (add_le_add hz' le_rfl)
  rcases circle_dichotomy c c' hR q hq (hsub hq₁) with ⟨p, hp, hp'⟩ | hs
  · exact Or.inr ⟨p, hp', hall p hp⟩
  · rcases h c' R' hs with hx | ⟨z, hz, hz'⟩
    · exact Or.inl hx
    · exact Or.inr ⟨z, hz, hz'.trans le_self_add⟩

/-- Radial projection to a circle of a point outside it. -/
theorem radial (z c : ℂ) {R : ℝ} (hR : 0 < R) (h : R ≤ dist z c) :
    ∃ q, dist q c = R ∧ dist q z = dist z c - R := by
  have hd : 0 < dist z c := hR.trans_le h
  have hn : ‖z - c‖ = dist z c := (dist_eq_norm z c).symm
  refine ⟨c + ((R / dist z c : ℝ) : ℂ) * (z - c), ?_, ?_⟩
  · rw [dist_eq_norm, add_sub_cancel_left, norm_mul, hn, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), div_mul_cancel₀ _ hd.ne']
  · have : c + ((R / dist z c : ℝ) : ℂ) * (z - c) - z
        = -(((1 - R / dist z c : ℝ) : ℂ) * (z - c)) := by push_cast; ring
    have h1 : R / dist z c ≤ 1 := (div_le_one hd).2 h
    rw [dist_eq_norm, this, norm_neg, norm_mul, hn, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith), sub_mul, div_mul_cancel₀ _ hd.ne', one_mul]

end CriticalFK.P366
