import CriticalFK.P25Types
import CriticalFK.P25Rg
import CriticalFK.P201Line

/-! P201: phase systems: the trees of `P25Types` for an arbitrary choice of the heights of the
phases (`P25.Pm` is the case `max (λ - a) (min x (b - λ))`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P201
open CriticalFK.P25
open CriticalFK.P25.Pm (sg triv triv_ok)

/-- A phase system: the two final values, the inner values at which a phase can begin, and the
height of the lines of the phase. -/
structure Ps where
  a : ℝ
  b : ℝ
  X : Set ℝ
  ht : ℝ → ℝ
  d : ℝ
  ha : 0 < a
  hb : 0 < b
  hd : 0 < d
  hX : ∀ x ∈ X, x ∈ Ioo (-a) b
  near : ∀ x ∈ X, ht x - lm4 < x ∧ x < ht x + lm4
  n1 : ∀ x ∈ X, ht x - lm4 ∈ X ∨ ht x - lm4 = -a ∨ ht x - lm4 = b
  n2 : ∀ x ∈ X, ht x + lm4 ∈ X ∨ ht x + lm4 = -a ∨ ht x + lm4 = b
  jump : ∀ x ∈ X, ∀ y ∈ X, (y = ht x - lm4 ∨ y = ht x + lm4) → d ≤ |y - x|

namespace Ps
variable (p : Ps)

def v1 (x : ℝ) : ℝ := p.ht x - lm4
def v2 (x : ℝ) : ℝ := p.ht x + lm4

/-- The boundary values of a node. -/
def yl : Ty → ℝ × ℝ
  | ⟨.P, x⟩ => (x, x)
  | ⟨.A1, x⟩ => (x, p.v1 x)
  | ⟨.A2, x⟩ => (x, p.v2 x)
  | ⟨.B1, x⟩ => (p.v1 x, x)
  | ⟨.B2, x⟩ => (p.v2 x, x)

/-- The type of a child. -/
def stp : Ty → Side → Ty
  | ⟨.P, x⟩, .left => ⟨.A1, x⟩
  | ⟨.P, x⟩, .right => ⟨.B2, x⟩
  | ⟨.A1, x⟩, .left => ⟨.A2, x⟩
  | ⟨.A1, x⟩, .right => ⟨.P, p.v1 x⟩
  | ⟨.A2, x⟩, .left => ⟨.A1, x⟩
  | ⟨.A2, x⟩, .right => ⟨.P, p.v2 x⟩
  | ⟨.B1, x⟩, .left => ⟨.P, p.v1 x⟩
  | ⟨.B1, x⟩, .right => ⟨.B2, x⟩
  | ⟨.B2, x⟩, .left => ⟨.P, p.v2 x⟩
  | ⟨.B2, x⟩, .right => ⟨.B1, x⟩

/-- A final type. -/
def Leaf (t : Ty) : Prop := t.k = .P ∧ (t.x = -p.a ∨ t.x = p.b)

/-- The possible types. -/
def Vt (t : Ty) : Prop := t.x ∈ p.X ∨ (t.k = .P ∧ (t.x = -p.a ∨ t.x = p.b))

variable {p}

theorem X_mem {x : ℝ} (h : x ∈ p.X ∨ x = -p.a ∨ x = p.b) : x ∈ Icc (-p.a) p.b := by
  have := p.ha; have := p.hb
  rcases h with h | rfl | rfl
  · exact Ioo_subset_Icc_self (p.hX _ h)
  · exact ⟨le_rfl, by linarith⟩
  · exact ⟨by linarith, le_rfl⟩

theorem v_mem {x : ℝ} (hx : x ∈ p.X) : p.v1 x ∈ Icc (-p.a) p.b ∧ p.v2 x ∈ Icc (-p.a) p.b :=
  ⟨X_mem (p.n1 x hx), X_mem (p.n2 x hx)⟩

theorem near_ht {x : ℝ} (hx : x ∈ p.X) : p.v1 x < x ∧ x < p.v2 x := p.near x hx

theorem Vt.nonleaf {t : Ty} (h : p.Vt t) (hl : ¬ p.Leaf t) : t.x ∈ p.X := h.resolve_right hl

theorem Vt.stp {t : Ty} (h : p.Vt t) (hl : ¬ p.Leaf t) (s : Side) : p.Vt (p.stp t s) := by
  have hx := h.nonleaf hl
  have h1 := p.n1 _ hx
  have h2 := p.n2 _ hx
  obtain ⟨k, x⟩ := t
  have k1 : p.Vt ⟨.P, p.v1 x⟩ := h1.imp id fun h => ⟨rfl, h⟩
  have k2 : p.Vt ⟨.P, p.v2 x⟩ := h2.imp id fun h => ⟨rfl, h⟩
  rcases k <;> rcases s <;> first | exact k1 | exact k2 | exact Or.inl hx

theorem Vt.abs {t : Ty} (h : p.Vt t) :
    |(p.yl t).1| ≤ max p.a p.b ∧ |(p.yl t).2| ≤ max p.a p.b := by
  have key : ∀ y ∈ Icc (-p.a) p.b, |y| ≤ max p.a p.b := fun y hy =>
    abs_le.2 ⟨by linarith [hy.1, le_max_left p.a p.b], hy.2.trans (le_max_right _ _)⟩
  obtain ⟨k, x⟩ := t
  have h0 : x ∈ Icc (-p.a) p.b := X_mem (h.imp id fun h => h.2)
  rcases k
  · exact ⟨key _ h0, key _ h0⟩
  all_goals
    have hx : x ∈ p.X := h.resolve_right fun h => by simp at h
    have h1 := v_mem hx
  · exact ⟨key _ h0, key _ h1.1⟩
  · exact ⟨key _ h0, key _ h1.2⟩
  · exact ⟨key _ h1.1, key _ h0⟩
  · exact ⟨key _ h1.2, key _ h0⟩

theorem fits {t : Ty} (h : p.Vt t) (hl : ¬ p.Leaf t) : Fits (p.yl t) (p.ht t.x) (sg t.k) := by
  have hx := near_ht (h.nonleaf hl)
  have := lm4_pos
  obtain ⟨k, x⟩ := t
  unfold v1 v2 at hx
  simp only at hx
  rcases k <;> refine ⟨?_, ?_, ?_⟩ <;> simp only [sg, yl, v1, v2, true_or, or_true] <;>
    linarith [hx.1, hx.2]

variable (p) in
/-- The splitting of a type. -/
def St (t : Ty) : Spl := if p.Leaf t then triv (p.yl t) else std (p.yl t) (p.ht t.x) (sg t.k)

variable (p) in
/-- The type of a child, also after the end. -/
def nx (t : Ty) (s : Side) : Ty := if p.Leaf t then t else p.stp t s

theorem St_ok {t : Ty} (h : p.Vt t) : (p.St t).Ok (p.yl t) (max p.a p.b) := by
  unfold St
  split_ifs with hl
  · exact triv_ok h.abs
  · refine std_ok (fits h hl) h.abs ?_
    have key : ∀ y ∈ Icc (-p.a) p.b, |y| ≤ max p.a p.b := fun y hy =>
      abs_le.2 ⟨by linarith [hy.1, le_max_left p.a p.b], hy.2.trans (le_max_right _ _)⟩
    have h1 := v_mem (h.nonleaf hl)
    unfold v1 v2 at h1
    have h2 : sg t.k = 1 ∨ sg t.k = -1 := (fits h hl).sg
    rcases h2 with h2 | h2 <;> rw [h2]
    · rw [one_mul]; exact ⟨key _ h1.1, key _ h1.2⟩
    · rw [neg_one_mul, sub_neg_eq_add, ← sub_eq_add_neg]; exact ⟨key _ h1.2, key _ h1.1⟩

theorem St_lr (t : Ty) (i : Ix) : (p.St t).lr i = p.yl (p.nx t i.1) := by
  unfold St nx
  split_ifs with hl
  · rfl
  · obtain ⟨k, x⟩ := t
    obtain ⟨s, i⟩ := i
    rcases k <;> rcases s <;>
      simp [std, stp, yl, sg, v1, v2, sub_eq_add_neg]

theorem Vt.nx {t : Ty} (h : p.Vt t) (s : Side) : p.Vt (p.nx t s) := by
  unfold Ps.nx; split_ifs with hl
  · exact h
  · exact h.stp hl s


/-- The splitting has no island. -/
theorem std_ni {x : ℝ × ℝ} {s σ : ℝ} (h : Fits x s σ) :
    ∀ᵐ c ∂(std x s σ).law, NI H ((std x s σ).reg c) := by
  filter_upwards [kd_reg h.wl h.wr, ln_good h.wl h.wr] with c h1 h2
  rw [show (std x s σ).reg c = _ from h1]; exact ni_chord h2

theorem triv_reg (x : ℝ × ℝ) (c : Curve) : (triv x).reg c = H := by
  refine Subset.antisymm (iUnion_subset fun i => iUnion_subset fun _ => gd_id.V_sub) ?_
  refine fun z hz => mem_iUnion.2 ⟨(.left, 0), mem_iUnion.2 ⟨?_, ?_⟩⟩
  · show c ∈ (if ((.left, 0) : Ix) = (.left, 0) then univ else ∅ : Set Curve)
    rw [ite_eq_left rfl]; exact mem_univ _
  · show z ∈ V id
    rw [V_id]; exact hz

theorem St_ni {t : Ty} (h : p.Vt t) : ∀ᵐ c ∂(p.St t).law, NI H ((p.St t).reg c) := by
  unfold St
  split_ifs with hl
  · exact ae_of_all _ fun c => by rw [triv_reg]; exact ni_self H
  · exact std_ni (fits h hl)

/-- The system of `P25`. -/
def ofPm (q : Pm) : Ps where
  a := q.a
  b := q.b
  X := Ioo (-q.a) q.b
  ht := q.ht
  d := lm4
  ha := q.ha
  hb := q.hb
  hd := lm4_pos
  hX _ h := h
  near x hx := Pm.near_ht hx
  n1 x _ := by
    have h := (Pm.v_mem (p := q) x).1
    show q.v1 x ∈ Ioo _ _ ∨ q.v1 x = _ ∨ q.v1 x = _
    rcases h.1.eq_or_lt with h1 | h1
    · exact Or.inr (Or.inl h1.symm)
    · rcases h.2.eq_or_lt with h2 | h2
      · exact Or.inr (Or.inr h2)
      · exact Or.inl ⟨h1, h2⟩
  n2 x _ := by
    have h := (Pm.v_mem (p := q) x).2
    show q.v2 x ∈ Ioo _ _ ∨ q.v2 x = _ ∨ q.v2 x = _
    rcases h.1.eq_or_lt with h1 | h1
    · exact Or.inr (Or.inl h1.symm)
    · rcases h.2.eq_or_lt with h2 | h2
      · exact Or.inr (Or.inr h2)
      · exact Or.inl ⟨h1, h2⟩
  jump x hx y hy h := Pm.jump hx hy h

end Ps
end CriticalFK.P201
