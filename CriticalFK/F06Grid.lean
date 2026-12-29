import CriticalFK.F06StraightEdge

/-! # The concrete finite rectangular grid used on the target sphere -/

namespace CriticalFK.F06.Grid

open Set Function MoT.Top.Moore

abbrev Vertex (n : ℕ) := Fin (n + 1) × Fin (n + 1)
abbrev Edge (n : ℕ) := (Fin n × Fin (n + 1)) ⊕ (Fin (n + 1) × Fin n)
abbrev Cell (n : ℕ) := Fin n × Fin n

def source {n : ℕ} : Edge n → Vertex n
  | .inl (i, j) => (i.castSucc, j)
  | .inr (i, j) => (i, j.castSucc)

def target {n : ℕ} : Edge n → Vertex n
  | .inl (i, j) => (i.succ, j)
  | .inr (i, j) => (i, j.succ)

theorem source_ne_target {n : ℕ} (e : Edge n) : source e ≠ target e := by
  intro he
  rcases e with ⟨i, j⟩ | ⟨i, j⟩
  · have hh := congrArg (fun v : Vertex n => (v.1 : ℕ)) he
    change (i : ℕ) = (i : ℕ) + 1 at hh
    omega
  · have hh := congrArg (fun v : Vertex n => (v.2 : ℕ)) he
    change (j : ℕ) = (j : ℕ) + 1 at hh
    omega

def point {n : ℕ} (a h : ℝ) (v : Vertex n) : ℂ :=
  ⟨a + h * (v.1 : ℕ), a + h * (v.2 : ℕ)⟩

theorem point_injective {n : ℕ} (a : ℝ) {h : ℝ} (hh : h ≠ 0) :
    Injective (point (n := n) a h) := by
  intro v w he
  have h1 := congrArg Complex.re he
  have h2 := congrArg Complex.im he
  change a + h * (v.1 : ℕ) = a + h * (w.1 : ℕ) at h1
  change a + h * (v.2 : ℕ) = a + h * (w.2 : ℕ) at h2
  apply Prod.ext
  · apply Fin.ext
    exact_mod_cast (mul_left_cancel₀ hh (add_left_cancel h1))
  · apply Fin.ext
    exact_mod_cast (mul_left_cancel₀ hh (add_left_cancel h2))

def edgeSet {n : ℕ} (a h : ℝ) (e : Edge n) : Set ℂ :=
  segment ℝ (point a h (source e)) (point a h (target e))

theorem edge_arc {n : ℕ} (a : ℝ) {h : ℝ} (hh : h ≠ 0) (e : Edge n) :
    IsArc (edgeSet a h e) (point a h (source e)) (point a h (target e)) :=
  isArc_segment ((point_injective a hh).ne (source_ne_target e))

/-- The four sides of one square, with horizontal edges followed by vertical edges. -/
def cellEdges {n : ℕ} (c : Cell n) : Set (Edge n) :=
  { .inl (c.1, c.2.castSucc), .inl (c.1, c.2.succ),
    .inr (c.1.castSucc, c.2), .inr (c.1.succ, c.2) }

def cellVertices {n : ℕ} (c : Cell n) : Set (Vertex n) :=
  { (c.1.castSucc, c.2.castSucc), (c.1.succ, c.2.castSucc),
    (c.1.castSucc, c.2.succ), (c.1.succ, c.2.succ) }

def outerVertices {n : ℕ} : Set (Vertex n) :=
  {v | (v.1 : ℕ) = 0 ∨ (v.1 : ℕ) = n ∨ (v.2 : ℕ) = 0 ∨ (v.2 : ℕ) = n}

def outerEdges {n : ℕ} : Set (Edge n) :=
  {e | match e with
    | .inl (_, j) => (j : ℕ) = 0 ∨ (j : ℕ) = n
    | .inr (i, _) => (i : ℕ) = 0 ∨ (i : ℕ) = n}

end CriticalFK.F06.Grid
