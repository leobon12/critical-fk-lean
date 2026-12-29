import CriticalFK.P38NodeMeasurable

/-! Jointly measurable nesting in a varying subdomain of one fixed ambient
window. This is the version needed to iterate almost-sure statements in
random cells. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical

namespace CriticalFK.P38
open S10

def ambientState (V : Window) (p : Window × ℝ × Fld V) : List ℕ → Window × ℝ
  | [] => (p.1, p.2.1)
  | i :: s =>
    let q := ambientState V p s
    let A := P202.firstLayer V (q.1, q.2, p.2.2)
    (cell q.1 A i, A.label i)

def ambientLayer (V : Window) (p : Window × ℝ × Fld V) (s : List ℕ) : Layer :=
  P202.firstLayer V ((ambientState V p s).1, (ambientState V p s).2, p.2.2)

def AmbientActive (V : Window) (p : Window × ℝ × Fld V) : List ℕ → Prop
  | [] => True
  | i :: s => AmbientActive V p s ∧ CellIndex (ambientState V p s).1 (ambientLayer V p s) i

theorem ambientState_le (V : Window) (p : Window × ℝ × Fld V) (s : List ℕ) :
    (ambientState V p s).1 ≤ p.1 := by
  induction s with
  | nil => exact le_rfl
  | cons i s ih => exact (P202.cell_le' _ _ _).trans ih

theorem ambientState_spec {V : Window} {p : Window × ℝ × Fld V} (hp : p.1 ≤ V)
    (s : List ℕ) :
    ambientState V p s = nodeState p.1 p.2.1 (restrictField p.1 p.2.2) s := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    have hq := (ambientState_le V p s).trans hp
    have he := P202.firstLayer_of_le
      (p := ((ambientState V p s).1, (ambientState V p s).2, p.2.2)) hq
    simp only [ambientState]
    rw [he]
    simp only [nodeState, ih]
    rw [P202.restrict_restrict hp
      (node_domain_subset_root p.1 p.2.1 (restrictField p.1 p.2.2) s)]
    rw [ih]

theorem ambientLayer_spec {V : Window} {p : Window × ℝ × Fld V} (hp : p.1 ≤ V)
    (s : List ℕ) :
    ambientLayer V p s = nodeLayer p.1 p.2.1 (restrictField p.1 p.2.2) s := by
  unfold ambientLayer nodeLayer
  rw [P202.firstLayer_of_le ((ambientState_le V p s).trans hp), ambientState_spec hp]
  dsimp only
  rw [P202.restrict_restrict hp
    (node_domain_subset_root p.1 p.2.1 (restrictField p.1 p.2.2) s)]

theorem ambientActive_spec {V : Window} {p : Window × ℝ × Fld V} (hp : p.1 ≤ V)
    (s : List ℕ) :
    AmbientActive V p s ↔ ActiveNode p.1 p.2.1 (restrictField p.1 p.2.2) s := by
  induction s with
  | nil => exact Iff.rfl
  | cons i s ih =>
    simp only [AmbientActive, ActiveNode, ih, ambientState_spec hp, ambientLayer_spec hp]

theorem measurable_ambientState (hF : TwoValuedFamilySpec twoValuedFamily)
    (V : Window) (s : List ℕ) : Measurable (fun p => ambientState V p s) := by
  induction s with
  | nil => exact measurable_fst.prodMk measurable_snd.fst
  | cons i s ih =>
    have hm := (P202.measurable_firstLayer hF V).comp
      (ih.fst.prodMk (ih.snd.prodMk measurable_snd.snd))
    exact ((P202.measurable_cell i).comp (ih.fst.prodMk hm)).prodMk
      ((P202.measurable_label_apply i).comp hm)

theorem measurable_ambientLayer (hF : TwoValuedFamilySpec twoValuedFamily)
    (V : Window) (s : List ℕ) : Measurable (fun p => ambientLayer V p s) := by
  have hm := measurable_ambientState hF V s
  exact (P202.measurable_firstLayer hF V).comp
    (hm.fst.prodMk (hm.snd.prodMk measurable_snd.snd))

theorem measurableSet_ambientActive (hF : TwoValuedFamilySpec twoValuedFamily)
    (V : Window) (s : List ℕ) : MeasurableSet {p | AmbientActive V p s} := by
  induction s with
  | nil => exact MeasurableSet.univ
  | cons i s ih =>
    exact ih.inter (((measurable_ambientState hF V s).fst.prodMk
      (measurable_ambientLayer hF V s)) (P202.measurableSet_cellIndex i))

/-- Joint measurability is stated on the domains where restriction is
defined by its actual inclusion map. -/
def MeasurableLocalProperty (R : (U : Window) → ℝ → Fld U → Prop) : Prop :=
  ∀ V : Window, MeasurableSet {p : Window × ℝ × Fld V |
    p.1 ≤ V ∧ R p.1 p.2.1 (restrictField p.1 p.2.2)}

def NodeProperty (R : (U : Window) → ℝ → Fld U → Prop)
    (s : List ℕ) (U : Window) (c : ℝ) (h : Fld U) : Prop :=
  ActiveNode U c h s → R (nodeState U c h s).1 (nodeState U c h s).2
    (restrictField (nodeState U c h s).1 h)

theorem measurable_nodeProperty (hF : TwoValuedFamilySpec twoValuedFamily)
    {R : (U : Window) → ℝ → Fld U → Prop} (hR : MeasurableLocalProperty R)
    (s : List ℕ) : MeasurableLocalProperty (NodeProperty R s) := by
  intro V
  have hm := measurable_ambientState hF V s
  have hh := (hm.fst.prodMk (hm.snd.prodMk measurable_snd.snd)) (hR V)
  have hle : MeasurableSet {p : Window × ℝ × Fld V | p.1 ≤ V} :=
    measurable_fst (Lib.N25_1.measurableSet_le_window V)
  convert hle.inter ((measurableSet_ambientActive hF V s).compl.union hh) using 1
  ext p
  by_cases hp : p.1 ≤ V
  · simp only [mem_ofPred_eq, mem_inter_iff, mem_union, mem_compl_iff, mem_preimage,
      hp, true_and, ambientActive_spec hp, ambientState_spec hp,
      NodeProperty, P202.restrict_restrict hp
        (node_domain_subset_root p.1 p.2.1 (restrictField p.1 p.2.2) s),
      or_iff_not_imp_left, not_not]
    constructor
    · intro hr ha
      exact ⟨(node_domain_subset_root p.1 p.2.1 (restrictField p.1 p.2.2) s).trans hp,
        hr ha⟩
    · intro hr ha
      exact (hr ha).2
  · simp only [mem_ofPred_eq, mem_inter_iff, hp, false_and]

#print axioms ambientState_spec
#print axioms measurable_ambientState
#print axioms measurable_nodeProperty

end CriticalFK.P38
