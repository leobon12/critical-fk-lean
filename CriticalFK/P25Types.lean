import CriticalFK.P25Std
import CriticalFK.P25Tree

/-! P25, existence: the types of the nodes of the tree for the two values `-a` and `b`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P25

/-- The kinds of nodes: constant value, or the old value on the left or on the right. -/
inductive Kd | P | A1 | A2 | B1 | B2

/-- A type: the kind and the value at the beginning of the phase. -/
structure Ty where
  k : Kd
  x : ℝ

/-- The two values. -/
structure Pm where
  a : ℝ
  b : ℝ
  ha : 0 < a
  hb : 0 < b
  hab : 2 * lm4 ≤ a + b

namespace Pm
variable (p : Pm)

/-- The height of the lines of a phase which begins with the value `x`. -/
def ht (x : ℝ) : ℝ := max (lm4 - p.a) (min x (p.b - lm4))
def v1 (x : ℝ) : ℝ := p.ht x - lm4
def v2 (x : ℝ) : ℝ := p.ht x + lm4

/-- The boundary values of a node. -/
def yl : Ty → ℝ × ℝ
  | ⟨.P, x⟩ => (x, x)
  | ⟨.A1, x⟩ => (x, p.v1 x)
  | ⟨.A2, x⟩ => (x, p.v2 x)
  | ⟨.B1, x⟩ => (p.v1 x, x)
  | ⟨.B2, x⟩ => (p.v2 x, x)

/-- The orientation of the line. -/
def sg : Kd → ℝ
  | .P => 1
  | .A1 => -1
  | .A2 => 1
  | .B1 => 1
  | .B2 => -1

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
def Vt (t : Ty) : Prop := t.x ∈ Icc (-p.a) p.b ∧ (t.k ≠ .P → t.x ∈ Ioo (-p.a) p.b)

variable {p}

theorem ht_mem (x : ℝ) : p.ht x ∈ Icc (lm4 - p.a) (p.b - lm4) := by
  have := p.hab
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

theorem v_mem (x : ℝ) : p.v1 x ∈ Icc (-p.a) p.b ∧ p.v2 x ∈ Icc (-p.a) p.b := by
  have h := ht_mem (p := p) x
  have := lm4_pos
  unfold v1 v2
  exact ⟨⟨by linarith [h.1], by linarith [h.2]⟩, ⟨by linarith [h.1], by linarith [h.2]⟩⟩

theorem near_ht {x : ℝ} (hx : x ∈ Ioo (-p.a) p.b) : p.v1 x < x ∧ x < p.v2 x := by
  have := lm4_pos
  have hab := p.hab
  unfold v1 v2 ht
  constructor
  · rw [sub_lt_iff_lt_add, max_lt_iff]
    exact ⟨by linarith [hx.1], (min_le_left _ _).trans_lt (by linarith)⟩
  · by_cases h : x ≤ p.b - lm4
    · rw [min_eq_left h]; linarith [le_max_right (lm4 - p.a) x]
    · rw [min_eq_right (not_le.1 h).le]; linarith [le_max_right (lm4 - p.a) (p.b - lm4), hx.2]

theorem Vt.nonleaf {t : Ty} (h : p.Vt t) (hl : ¬ p.Leaf t) : t.x ∈ Ioo (-p.a) p.b := by
  by_cases hk : t.k = .P
  · have h1 : t.x ≠ -p.a := fun e => hl ⟨hk, Or.inl e⟩
    have h2 : t.x ≠ p.b := fun e => hl ⟨hk, Or.inr e⟩
    exact ⟨lt_of_le_of_ne h.1.1 h1.symm, lt_of_le_of_ne h.1.2 h2⟩
  · exact h.2 hk

theorem Vt.stp {t : Ty} (h : p.Vt t) (hl : ¬ p.Leaf t) (s : Side) : p.Vt (p.stp t s) := by
  have hx := h.nonleaf hl
  have h1 := v_mem (p := p) t.x
  obtain ⟨k, x⟩ := t
  rcases k <;> rcases s <;>
    first
    | exact ⟨Ioo_subset_Icc_self hx, fun _ => hx⟩
    | exact ⟨h1.1, fun hk => absurd rfl hk⟩
    | exact ⟨h1.2, fun hk => absurd rfl hk⟩

theorem Vt.abs {t : Ty} (h : p.Vt t) :
    |(p.yl t).1| ≤ max p.a p.b ∧ |(p.yl t).2| ≤ max p.a p.b := by
  have key : ∀ y ∈ Icc (-p.a) p.b, |y| ≤ max p.a p.b := fun y hy =>
    abs_le.2 ⟨by linarith [hy.1, le_max_left p.a p.b], hy.2.trans (le_max_right _ _)⟩
  have h1 := v_mem (p := p) t.x
  obtain ⟨k, x⟩ := t
  rcases k
  · exact ⟨key _ h.1, key _ h.1⟩
  · exact ⟨key _ h.1, key _ h1.1⟩
  · exact ⟨key _ h.1, key _ h1.2⟩
  · exact ⟨key _ h1.1, key _ h.1⟩
  · exact ⟨key _ h1.2, key _ h.1⟩

theorem fits {t : Ty} (h : p.Vt t) (hl : ¬ p.Leaf t) : Fits (p.yl t) (p.ht t.x) (sg t.k) := by
  have hx := near_ht (h.nonleaf hl)
  have := lm4_pos
  obtain ⟨k, x⟩ := t
  unfold v1 v2 at hx
  simp only at hx
  rcases k <;> refine ⟨?_, ?_, ?_⟩ <;> simp only [sg, yl, v1, v2, true_or, or_true] <;>
    linarith [hx.1, hx.2]

/-- The trivial splitting of a final cell. -/
def triv (x : ℝ × ℝ) : Spl where
  law := Measure.dirac default
  ok i := if i = (.left, 0) then univ else ∅
  kid _ _ := id
  lr _ := x
  M _ := two x.1 x.2

theorem triv_ok {x : ℝ × ℝ} {B : ℝ} (hx : |x.1| ≤ B ∧ |x.2| ≤ B) : (triv x).Ok x B := by
  have hreg : ∀ c, (triv x).reg c = H := fun c => by
    refine Subset.antisymm (iUnion_subset fun i => iUnion_subset fun _ => gd_id.V_sub) ?_
    refine fun z hz => mem_iUnion.2 ⟨(.left, 0), mem_iUnion.2 ⟨?_, ?_⟩⟩
    · show c ∈ (if ((.left, 0) : Ix) = (.left, 0) then univ else ∅ : Set Curve)
      rw [ite_eq_left rfl]; exact mem_univ _
    · show z ∈ V id
      rw [V_id]; exact hz
  have hpr : IsProbabilityMeasure (Measure.dirac (default : Curve)) := inferInstance
  refine ⟨hpr, fun i => ?_, fun _ z => measurable_const, fun _ _ => gd_id, fun c i j hij hi hj => ?_,
    fun z hz => ae_of_all _ fun c => ?_, fun _ => hx, hx, fun _ => measurable_two _ _,
    ae_of_all _ fun c i _ z _ => rfl, fun Φ => ?_⟩
  · show MeasurableSet (if i = (.left, 0) then univ else ∅ : Set Curve)
    split_ifs
    · exact MeasurableSet.univ
    · exact MeasurableSet.empty
  · have hh : ∀ i, c ∈ (triv x).ok i → i = (.left, 0) := fun i hi => by
      by_contra hne
      have : c ∈ (if i = (.left, 0) then univ else ∅ : Set Curve) := hi
      rw [ite_eq_right hne] at this; exact this
    exact absurd ((hh i hi).trans (hh j hj).symm) hij
  · rw [hreg]; exact hz
  · have e : (fun c => gc ((triv x).reg c) ((triv x).M c) Φ) = fun _ => gc H (two x.1 x.2) Φ :=
      funext fun c => by rw [hreg]; rfl
    rw [e]
    refine ⟨aestronglyMeasurable_const, ?_⟩
    have : IsProbabilityMeasure (triv x).law := hpr
    rw [integral_const, probReal_univ, one_smul]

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
    have h1 := v_mem (p := p) t.x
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
      simp [std, stp, yl, sg, v1, v2, sub_neg_eq_add, sub_eq_add_neg]

theorem Vt.nx {t : Ty} (h : p.Vt t) (s : Side) : p.Vt (p.nx t s) := by
  unfold Pm.nx; split_ifs with hl
  · exact h
  · exact h.stp hl s

end Pm
end CriticalFK.P25
