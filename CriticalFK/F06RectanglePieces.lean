import CriticalFK.F06Rectangles
import CriticalFK.F06ArcComposition

/-! # One or two adjacent sides of a rectangle form an arc -/

namespace CriticalFK.F06

open Set MoT.Top.Moore MoT.Pf.S01_M4

def rectCorners (x₀ x₁ y₀ y₁ : ℝ) : Set ℂ :=
  {⟨x₀,y₀⟩,⟨x₁,y₀⟩,⟨x₀,y₁⟩,⟨x₁,y₁⟩}

def rectPieces (x₀ x₁ y₀ y₁ : ℝ) (l r b t : Bool) : Set ℂ :=
  (if l then segment ℝ (⟨x₀,y₀⟩ : ℂ) ⟨x₀,y₁⟩ else ∅) ∪
  (if r then segment ℝ (⟨x₁,y₀⟩ : ℂ) ⟨x₁,y₁⟩ else ∅) ∪
  (if b then segment ℝ (⟨x₀,y₀⟩ : ℂ) ⟨x₁,y₀⟩ else ∅) ∪
  (if t then segment ℝ (⟨x₀,y₁⟩ : ℂ) ⟨x₁,y₁⟩ else ∅)

theorem rectangle_piece_arc {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ < x₁) (hy : y₀ < y₁)
    (l r b t : Bool) (hlr : ¬ (l = true ∧ r = true)) (hbt : ¬ (b = true ∧ t = true))
    (hne : l = true ∨ r = true ∨ b = true ∨ t = true) :
    ∃ p ∈ rectCorners x₀ x₁ y₀ y₁, ∃ q ∈ rectCorners x₀ x₁ y₀ y₁,
      IsArc (rectPieces x₀ x₁ y₀ y₁ l r b t) p q := by
  let a : ℂ := ⟨x₀,y₀⟩
  let c : ℂ := ⟨x₁,y₀⟩
  let d : ℂ := ⟨x₀,y₁⟩
  let e : ℂ := ⟨x₁,y₁⟩
  have hL : IsArc (segment ℝ a d) a d := isArc_segment (by
    intro he; have := congrArg Complex.im he; exact hy.ne this)
  have hR : IsArc (segment ℝ c e) c e := isArc_segment (by
    intro he; have := congrArg Complex.im he; exact hy.ne this)
  have hB : IsArc (segment ℝ a c) a c := isArc_segment (by
    intro he; have := congrArg Complex.re he; exact hx.ne this)
  have hT : IsArc (segment ℝ d e) d e := isArc_segment (by
    intro he; have := congrArg Complex.re he; exact hx.ne this)
  have hLB : segment ℝ a d ∩ segment ℝ a c ⊆ {a} := by
    intro z hz
    exact Complex.ext ((mem_vertical_segment hy).1 hz.1).1
      ((mem_horizontal_segment hx).1 hz.2).1
  have hLT : segment ℝ a d ∩ segment ℝ d e ⊆ {d} := by
    intro z hz
    exact Complex.ext ((mem_vertical_segment hy).1 hz.1).1
      ((mem_horizontal_segment hx).1 hz.2).1
  have hRB : segment ℝ c e ∩ segment ℝ a c ⊆ {c} := by
    intro z hz
    exact Complex.ext ((mem_vertical_segment hy).1 hz.1).1
      ((mem_horizontal_segment hx).1 hz.2).1
  have hRT : segment ℝ c e ∩ segment ℝ d e ⊆ {e} := by
    intro z hz
    exact Complex.ext ((mem_vertical_segment hy).1 hz.1).1
      ((mem_horizontal_segment hx).1 hz.2).1
  have hLB' := arc_union (isArc_symm hL) hB hLB
  have hLT' := arc_union hL hT hLT
  have hRB' := arc_union (isArc_symm hR) (isArc_symm hB) hRB
  have hRT' := arc_union hR (isArc_symm hT) hRT
  have ha : a ∈ rectCorners x₀ x₁ y₀ y₁ := by simp [a,rectCorners]
  have hc : c ∈ rectCorners x₀ x₁ y₀ y₁ := by simp [c,rectCorners]
  have hd : d ∈ rectCorners x₀ x₁ y₀ y₁ := by simp [d,rectCorners]
  have he : e ∈ rectCorners x₀ x₁ y₀ y₁ := by simp [e,rectCorners]
  cases l <;> cases r <;> cases b <;> cases t <;>
    simp_all only [Bool.false_eq_true, and_false, and_true,
      or_false, or_true, not_false_eq_true, not_true_eq_false,
      rectPieces, ite_true, ite_false, empty_union, union_empty]
  all_goals first
    | exact ⟨a,ha,d,hd,hL⟩
    | exact ⟨c,hc,e,he,hR⟩
    | exact ⟨a,ha,c,hc,hB⟩
    | exact ⟨d,hd,e,he,hT⟩
    | exact ⟨d,hd,c,hc,hLB'⟩
    | exact ⟨a,ha,e,he,hLT'⟩
    | exact ⟨e,he,a,ha,hRB'⟩
    | exact ⟨c,hc,d,hd,hRT'⟩

end CriticalFK.F06
