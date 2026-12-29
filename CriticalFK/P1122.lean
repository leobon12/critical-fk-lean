import CriticalFK.P1122Hits
import CriticalFK.P1122Shrink
import CriticalFK.P1076Plan
import CriticalFK.P207ValidRecords
import CriticalFK.P38AmbientTree

/-! P1122: `P1076.Gap2`. The regular geometry of one side of a random wall is
an event in the completion of every finite measure on wall/field pairs. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open LQGMetric (UMeasurableSet)
open scoped Classical
namespace CriticalFK.P1122
open S10 P801 P1013 P1076

section
variable {α : Type*} [MeasurableSpace α] {S : α → Prop}

theorem u_of {P : α → Prop} (h : MeasurableSet {x | P x}) : UMeasurableSet {x | P x} :=
  .of_measurableSet h

theorem u_imp {P Q : α → Prop} (hP : MeasurableSet {x | P x}) (hQ : UMeasurableSet {x | Q x}) :
    UMeasurableSet {x | P x → Q x} := by
  convert (UMeasurableSet.of_measurableSet hP.compl).union hQ using 1
  ext x; exact imp_iff_not_or

theorem u_all {ι : Sort*} [Countable ι] {P : ι → α → Prop}
    (h : ∀ i, UMeasurableSet {x | P i x}) : UMeasurableSet {x | ∀ i, P i x} := by
  convert UMeasurableSet.iInter h using 1
  ext x; simp only [mem_ofPred_eq, mem_iInter]

theorem u_and {P Q : α → Prop} (hP : UMeasurableSet {x | P x}) (hQ : UMeasurableSet {x | Q x}) :
    UMeasurableSet {x | P x ∧ Q x} := hP.inter hQ
end

/-- The geometric conditions, for any measurable array of windows, heights and
activities whose nonroot active windows are connected. -/
theorem umeas_geo {α : Type*} [MeasurableSpace α] {F : α → Address → Window}
    {ht : α → Address → ℝ} {act : α → Address → Prop}
    (hF : ∀ s, Measurable fun x => F x s) (hh : ∀ s, Measurable fun x => ht x s)
    (ha : ∀ s, MeasurableSet {x | act x s})
    (hc : ∀ x s, s ≠ [] → act x s → IsConnected (points (F x s))) :
    UMeasurableSet {x | Geo (F x) (ht x) (act x)} := by
  have h1 : UMeasurableSet {x | ∀ i s, act x (i :: s) → act x s} :=
    u_all fun i => u_all fun s => u_imp (ha _) (u_of (ha s))
  have h2 : UMeasurableSet {x | ∀ i s, act x (i :: s) →
      closure (fill (F x (i :: s))) ⊆ fill (F x s)} :=
    u_all fun i => u_all fun s => u_imp (ha _) (u_of (measurableSet_inside (hF _) (hF s)))
  have h3 : UMeasurableSet {x | ∀ s i j, act x (i :: s) → act x (j :: s) → i ≠ j →
      Disjoint (closure (fill (F x (i :: s)))) (closure (fill (F x (j :: s))))} :=
    u_all fun s => u_all fun i => u_all fun j => u_imp (ha _) (u_imp (ha _)
      (u_imp (MeasurableSet.const _) (u_of (measurableSet_apart (hF _) (hF _)))))
  have h4 : UMeasurableSet {x | ∀ s, s ≠ [] → act x s → P38.JordanTrace (rim (F x s))} :=
    u_all fun s => u_imp (MeasurableSet.const _) (u_imp (ha s) (umeas_jordanTrace (hF s)))
  have h5 : UMeasurableSet {x | ∀ i s, act x (i :: s) →
      ht x (i :: s) = ht x s - 2 * heightGap ∨ ht x (i :: s) = ht x s + 2 * heightGap} :=
    u_all fun i => u_all fun s => u_imp (ha _) (u_of
      ((measurableSet_eq_fun (hh _) ((hh s).sub_const _)).union
        (measurableSet_eq_fun (hh _) ((hh s).add_const _))))
  have h6 : UMeasurableSet {x | ∀ n : ℕ, {s | s ≠ [] ∧ act x s ∧
      1 / ((n : ℝ) + 1) ≤ Metric.diam (frontier (fill (F x s)))}.Finite} :=
    u_all fun n => u_of (measurableSet_finite fun s => (MeasurableSet.const _).inter
      ((ha s).inter (measurableSet_le measurable_const (measurable_diam_rim (hF s)))))
  have h7 : UMeasurableSet {x | ∀ s, act x s → fill (F x s) ⊆
      closure (⋃ i, ⋃ (_ : act x (i :: s)), fill (F x (i :: s)))} :=
    u_all fun s => u_imp (ha s) (u_of (measurableSet_dense
      (F := fun x (i : ℕ) => F x (i :: s)) (act := fun x (i : ℕ) => act x (i :: s))
      (hF s) (fun i => hF _) (fun i => ha _)))
  have h8 : UMeasurableSet {x | Shrinks (act x) fun s => Metric.diam (fill (F x s))} :=
    umeas_shrinks ha fun s => measurable_diam_fill (hF s)
  have h9 : UMeasurableSet {x | ∀ s, act x s → volume (pt ⁻¹' (fill (F x s) \
      ⋃ i, ⋃ (_ : act x (i :: s)), fill (F x (i :: s)))) = 0} :=
    u_all fun s => u_imp (ha s) (u_of (measurableSet_null
      (F := fun x (i : ℕ) => F x (i :: s)) (act := fun x (i : ℕ) => act x (i :: s))
      (hF s) (fun i => hF _) (fun i => ha _)))
  have hs (σ : ℝ) : UMeasurableSet {x | ∀ s, act x s →
      Set.Infinite {i : ℕ | act x (i :: s) ∧ ht x (i :: s) = ht x s + σ * (2 * heightGap)}} :=
    u_all fun s => u_imp (ha s) (u_of (measurableSet_finite
      (P := fun x (i : ℕ) => act x (i :: s) ∧ ht x (i :: s) = ht x s + σ * (2 * heightGap))
      fun i => (ha _).inter (measurableSet_eq_fun (hh _) ((hh s).add_const _))).compl)
  convert u_and h1 (u_and h2 (u_and h3 (u_and h4 (u_and h5 (u_and h6 (u_and h7
    (u_and h8 (u_and h9 (u_and (hs 1) (hs (-1))))))))))) using 1
  ext x
  constructor
  · intro G
    exact ⟨G.parent, G.inside, G.apart,
      fun s hne hs => (jordan_fill_iff (hc x s hne hs)).1 (G.jordan s hne hs), G.steps,
      fun n => G.finite_large _ Nat.one_div_pos_of_nat, G.dense, G.shrink, G.null,
      fun s hs => G.signs s hs 1 (Or.inl rfl), fun s hs => G.signs s hs (-1) (Or.inr rfl)⟩
  · rintro ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11⟩
    refine ⟨g1, g2, g3, fun s hne hs => (jordan_fill_iff (hc x s hne hs)).2 (g4 s hne hs), g5,
      fun ε hε => ?_, g7, g8, g9, ?_⟩
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      exact (g6 n).subset fun s hs => ⟨hs.1, hs.2.1, hn.le.trans hs.2.2⟩
    · rintro s hs σ (rfl | rfl)
      · exact g10 s hs
      · exact g11 s hs

/-- The measurable code of one side of a wall with its field. -/
def code (s : Side) (x : S10.Wall × PlaneField) : Window × ℝ × Fld ⊤ :=
  (P202.sw s x.1, x.1.datum s, x.2)

theorem measurable_code (s : Side) : Measurable (code s) :=
  ((P202.measurable_sw s).comp measurable_fst).prodMk
    (((P202.measurable_datum s).comp measurable_fst).prodMk measurable_snd)

def CodeGeo (s : Side) (x : S10.Wall × PlaneField) : Prop :=
  Geo (fun a => (P38.ambientState ⊤ (code s x) a).1)
    (fun a => (P38.ambientState ⊤ (code s x) a).2) (P38.AmbientActive ⊤ (code s x))

theorem connected_node (p : Window × ℝ × Fld ⊤) (a : Address) (hne : a ≠ [])
    (ha : P38.AmbientActive ⊤ p a) : IsConnected (points (P38.ambientState ⊤ p a).1) := by
  cases a with
  | nil => exact (hne rfl).elim
  | cons i a =>
    have hi : CellIndex (P38.ambientState ⊤ p a).1 (P38.ambientLayer ⊤ p a) i := ha.2
    change IsConnected (points (cell (P38.ambientState ⊤ p a).1 (P38.ambientLayer ⊤ p a) i))
    rw [P202.points_cell hi]
    exact isConnected_connectedComponentIn_iff.2 hi.1

theorem umeas_codeGeo (hF : TwoValuedFamilySpec twoValuedFamily) (s : Side) :
    UMeasurableSet {x | CodeGeo s x} :=
  umeas_geo (fun a => ((P38.measurable_ambientState hF ⊤ a).comp (measurable_code s)).fst)
    (fun a => ((P38.measurable_ambientState hF ⊤ a).comp (measurable_code s)).snd)
    (fun a => measurable_code s (P38.measurableSet_ambientActive hF ⊤ a))
    (fun x a => connected_node (code s x) a)

theorem sideGeometry_iff {s : Side} {x : S10.Wall × PlaneField} (hW : x.1.Valid) :
    SideGeometry x.1 s (restrictField (sideWindow x.1 s) x.2) ↔ CodeGeo s x := by
  have hc : code s x = (sideWindow x.1 s, x.1.datum s, x.2) := by
    unfold code; rw [P202.sw_eq hW s]
  have hst (a : Address) : (diskHierarchy (sideWindow x.1 s) (x.1.datum s)
      (restrictField (sideWindow x.1 s) x.2)).state a = P38.ambientState ⊤ (code s x) a := by
    rw [hc, P38.ambientState_spec (p := (sideWindow x.1 s, x.1.datum s, x.2)) le_top a]
    exact P38.s43_nodeState _ _ _ a
  have hac : (diskHierarchy (sideWindow x.1 s) (x.1.datum s)
      (restrictField (sideWindow x.1 s) x.2)).active = P38.AmbientActive ⊤ (code s x) := by
    funext a
    apply propext
    rw [hc, P38.ambientActive_spec (p := (sideWindow x.1 s, x.1.datum s, x.2)) le_top a]
    simp only [diskHierarchy, Hierarchy.active, decide_eq_true_eq]
    exact P38.s43_activeNode _ _ _ a
  unfold SideGeometry CodeGeo
  rw [realized_iff (by rw [hac]; trivial) (side_eq_fill hW s)]
  simp only [hst, hac]

/-- **Completion measurability of the side events.** -/
theorem nullSideEvents (hF : TwoValuedFamilySpec twoValuedFamily) : NullSideEvents := by
  intro s
  have hv : UMeasurableSet {x : S10.Wall × PlaneField | x.1.Valid} :=
    P207.uMeasurableSet_valid_wall.preimage measurable_fst
  have hp : MeasurableSet {x : S10.Wall × PlaneField | pole ∈ x.1.loop.trace} :=
    measurable_fst (P209.measurableSet_trace pole)
  have h := hv.compl.union ((UMeasurableSet.of_measurableSet hp).union (umeas_codeGeo hF s))
  have he : sideEvent s = {x : S10.Wall × PlaneField | x.1.Valid}ᶜ ∪
      ({x | pole ∈ x.1.loop.trace} ∪ {x | CodeGeo s x}) := by
    ext x
    by_cases hW : x.1.Valid
    · simp only [sideEvent, mem_ofPred_eq, mem_union, mem_compl_iff, hW, true_implies,
        not_true_eq_false, false_or, sideGeometry_iff hW]
      exact or_iff_not_imp_left.symm
    · simp only [sideEvent, mem_ofPred_eq, mem_union, mem_compl_iff, hW, false_implies,
        not_false_eq_true, true_or]
  rw [he]
  exact h

theorem Gap2_of : CriticalFK.P1076.Gap2 := fun hF => nullSideEvents hF.1

#print axioms Gap2_of
end CriticalFK.P1122
