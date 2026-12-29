import CriticalFK.P1130Residual
import CriticalFK.P1019Rigidity
import CriticalFK.P1074Plan

/-! The common integer shift is read from the recorded candidate mean: in a
contained right cell that mean has boundary height
`nodeHeight - shift * commonPeriod`. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1130
open S10 P801 P38 LQGMetric IGBlueprint.Lib

/-- A measurable integer is selected from countably many measurable
readings; it is the reading wherever that is unique. -/
theorem exists_integer_reading {Ω : Type} [MeasurableSpace Ω] (S : ℤ → Set Ω)
    (hS : ∀ n, MeasurableSet (S n)) :
    ∃ N : Ω → ℤ, Measurable N ∧ ∀ ω n, ω ∈ S n → (∀ m, ω ∈ S m → m = n) → N ω = n := by
  obtain ⟨f, hf⟩ := exists_surjective_nat ℤ
  let p : Ω → ℕ → Prop := fun ω n => ω ∈ S (f n) ∨ ω ∉ ⋃ m, S m
  have hp : ∀ ω, ∃ n, p ω n := by
    intro ω
    by_cases h : ω ∈ ⋃ m, S m
    · obtain ⟨m, hm⟩ := mem_iUnion.1 h
      obtain ⟨n, rfl⟩ := hf m
      exact ⟨n, Or.inl hm⟩
    · exact ⟨0, Or.inr h⟩
  refine ⟨fun ω => f (Nat.find (hp ω)), (measurable_of_countable f).comp
    (measurable_find hp fun n => (hS (f n)).union (MeasurableSet.iUnion hS).compl), ?_⟩
  intro ω n hn hu
  exact hu _ ((Nat.find_spec (hp ω)).resolve_right fun h => h (mem_iUnion.2 ⟨n, hn⟩))

theorem measurable_right_height {Ω : Type} (flags : MeasurableSpace Ω)
    (U V : Window) (h : Ω → Fld U) (k : Ω → Fld V)
    (T R : Ω → Hierarchy) (s t : Address) :
    Measurable[jointCellRecord flags U V h k T R s t] fun ω => nodeHeight (R ω) t := by
  have h1 : Measurable[P1074.stateRecord R t] fun ω => ((R ω).state t, (R ω).2.2 t) :=
    comap_measurable _
  exact (measurable_fst.snd.comp h1).mono
    ((P1074.stateRecord_le_cellRecord V k R t).trans le_sup_right) le_rfl

/-- The right cell is a bounded disk and its field has the recorded height. -/
theorem ae_right_cell (hF : S43.U6_1a) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {V : Window} (hV : S43.BoundedDisk V) {d : ℝ}
    {k : Ω → Fld V} {R : Ω → Hierarchy} (hp : HasFullGibbsLaw P V d k R) (t : Address) :
    ∀ᵐ ω ∂P, (R ω).active t → S43.BoundedDisk (nodeWindow (R ω) t) ∧
      BoundaryHeight (nodeWindow (R ω) t) (nodeHeight (R ω) t)
        (restrictField (nodeWindow (R ω) t) (k ω)) := by
  have hb := s43_ae_node_boundaryHeight hF hV d
  have hd := s43_ae_node_boundedDisk hF hV d
  rw [← P1019.fullGibbs_field_law hF hp] at hb hd
  filter_upwards [P1019.ae_fullGibbs_sample hF hp, ae_of_ae_map hp.1.aemeasurable hb,
    ae_of_ae_map hp.1.aemeasurable hd] with ω hr hb hd ha
  rw [hr] at ha ⊢
  have ha' : ActiveNode V d (k ω) t := by
    simpa only [diskHierarchy, Hierarchy.active, decide_eq_true_eq, s43_activeNode] using ha
  change S43.BoundedDisk (S43.nodeState V d (k ω) t).1 ∧
    BoundaryHeight (S43.nodeState V d (k ω) t).1 (S43.nodeState V d (k ω) t).2
      (restrictField (S43.nodeState V d (k ω) t).1 (k ω))
  rw [s43_nodeState]
  exact ⟨hd t ha', hb t ha'⟩

/-- The left field in a common subwindow has the shifted boundary height. -/
theorem left_boundaryHeight {U V O W : Window} {h : Fld U} {k : Fld V}
    (a : AlignedRealLift U V O h k) (hW : W ≤ O) {b : ℝ}
    (hb : BoundaryHeight W b (restrictField W k)) :
    BoundaryHeight W (b - (a.shift : ℝ) * commonPeriod) (restrictField W h) := by
  have hs := hb.shift (d := -((a.shift : ℝ) * commonPeriod))
  have he : fieldHeightEquiv W (-((a.shift : ℝ) * commonPeriod)) (restrictField W k) =
      restrictField W h := by
    rw [P1019.aligned_restrict a hW]
    apply N25_2.fld_ext
    intro φ
    rw [fieldHeightEquiv_apply, fieldHeightEquiv_apply]
    ring
  rw [he] at hs
  exact hs

theorem shiftReadout (hF : S43.U6_1a) : P1074.ShiftReadout := by
  intro Ω 𝒢 𝒦 flags mΩ P U V O hU hV c d h k T R G hp s t g v hv
  let := hp.probability
  let W : Ω → Window := fun ω => nodeWindow (T ω) s ⊓ nodeWindow (R ω) t
  let b : Ω → ℝ := fun ω => nodeHeight (R ω) t
  let S : ℤ → Set Ω := fun n => {ω | W ω ≤ U ∧
    BoundaryHeight (W ω) (b ω - (n : ℝ) * commonPeriod) (restrictField (W ω) (g ω))}
  have hS : ∀ n, MeasurableSet[jointCellRecord flags U V h k T R s t] (S n) := fun n =>
    (hv.1.om.prodMk (((measurable_right_height flags U V h k T R s t).sub_const _).prodMk
      hv.1.gm)) (measurableLocal_boundaryHeight U)
  obtain ⟨N, hN, hr⟩ := @exists_integer_reading Ω
    (jointCellRecord flags U V h k T R s t) S hS
  refine ⟨N, hN, ?_⟩
  filter_upwards [ae_residual_boundaryHeight hU hv.1, ae_right_cell hF hV hp.right t]
    with ω h1 h2 hE hle a
  obtain ⟨hd, hb⟩ := h2 hE.2.2.1
  have hWe : W ω = nodeWindow (R ω) t := inf_eq_right.mpr hle
  have hWO : W ω ≤ O := hWe.le.trans hE.2.2.2.2
  have hWU : W ω ≤ U := hWO.trans a.left_le
  rw [← hWe] at hd hb
  have hz := h1 hE hd
  have hg : BoundaryHeight (W ω) (b ω - (a.shift : ℝ) * commonPeriod)
      (restrictField (W ω) (g ω)) := by
    have hh := boundaryHeight_sub (left_boundaryHeight a hWO hb) hz
    rw [← restrict_sub hWU, sub_sub_cancel, sub_zero] at hh
    exact hh
  refine hr ω a.shift ⟨hWU, hg⟩ fun m hm => ?_
  have he := hm.2.unique hd hg
  have hc : (m : ℝ) * commonPeriod = (a.shift : ℝ) * commonPeriod := by linarith
  exact_mod_cast mul_right_cancel₀ commonPeriod_pos.ne' hc

theorem Gap3_of : CriticalFK.P1074.Gap3 := shiftReadout

#print axioms Gap3_of

end CriticalFK.P1130
