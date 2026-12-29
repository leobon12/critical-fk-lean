import CriticalFK.P1194Main
import CriticalFK.P202Layers
import CriticalFK.P209Read
import CriticalFK.P201Conn

/-! P1348, 7: in every two-valued coupling the field carries, in each bounded cell, the good
event of `P1194` with the label of the cell. So its traces at the cell are the label. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1348
open S10
open P202 hiding Good

theorem disk_of_bounded {D : Window} (h : IsDirichletDomain D)
    (hb : Bornology.IsBounded (points D)) : S43.BoundedDisk D := by
  rcases h with h | h
  · exact h
  · have h1 : Bornology.IsBounded (univ : Set ℂ) := by
      have h2 := hb.union (P202.bounded_compl (U := D) h)
      rwa [union_compl_self] at h2
    exact (NormedSpace.unbounded_univ ℝ ℂ h1).elim

theorem meas_bdd : MeasurableSet {O : Window | Bornology.IsBounded (points O)} := by
  have e : {O : Window | Bornology.IsBounded (points O)} = ⋃ n : ℕ, {O | O ≤ P201.nball n} := by
    ext O
    simp only [mem_ofPred_eq, mem_iUnion]
    exact P201.bdd_iff
  rw [e]
  exact MeasurableSet.iUnion fun n => Lib.N25_1.measurableSet_le_window _

/-- The good event of the window `D` with height `l`, for a field of a larger window. -/
def Good {U : Window} (D : Window) (l : ℝ) (k : Fld U) : Prop :=
  P1194.CellEvent D l (restrictField D k)

theorem cell_events {W : Window} (hW : IsDirichletDomain W) {c a b : ℝ}
    {P : Measure (Fld W × Layer)} (hP : TwoValuedCoupling W c a b P) :
    ∀ᵐ y ∂P, ∀ i, CellIndex W y.2 i → Bornology.IsBounded (points (cell W y.2 i)) →
      Good (cell W y.2 i) (y.2.label i) y.1 := by
  have := hP.1
  let G : ℕ → Set (Layer × Fld W) := fun i => {q | cell W q.1 i ≤ W ∧
    Good (cell W q.1 i) (q.1.label i) q.2}
  let E : Set (Layer × Fld W) := ⋃ i, {q | CellIndex W q.1 i} ∩
    ({q | Bornology.IsBounded (points (cell W q.1 i))} ∩ (G i)ᶜ)
  have hc : ∀ i, Measurable fun q : Layer × Fld W => cell W q.1 i := fun i =>
    (measurable_cell i).comp ((measurable_const (a := W)).prodMk measurable_fst)
  have hG : ∀ i, MeasurableSet (G i) := fun i =>
    ((hc i).prodMk (((measurable_label_apply i).comp measurable_fst).prodMk measurable_snd))
      (P1194.measurableLocal_cellEvent W)
  have hE : MeasurableSet E := MeasurableSet.iUnion fun i => (meas_index W i).inter
    (((hc i) meas_bdd).inter (hG i).compl)
  have h1 : P (Prod.swap ⁻¹' E) = 0 := by
    rw [← Measure.map_apply measurable_swap hE, ← fibre_joint, Measure.compProd_apply hE,
      lintegral_map (Kernel.measurable_kernel_prodMk_left hE) measurable_snd]
    have hms : Measurable fun x : Fld W × Layer => fibre W P x.2 (Prod.mk x.2 ⁻¹' E) :=
      (Kernel.measurable_kernel_prodMk_left hE).comp measurable_snd
    refine (lintegral_eq_zero_iff hms).2 ?_
    filter_upwards [hP.2.2.1, ae_bounded_trace hW hP,
      fibre_cell (admissible_of_dirichlet hW) hP] with x hx hb hf
    show fibre W P x.2 (Prod.mk x.2 ⁻¹' E) = 0
    rw [preimage_iUnion, measure_iUnion_null_iff]
    intro i
    by_cases hi : CellIndex W x.2 i ∧ Bornology.IsBounded (points (cell W x.2 i))
    · have hD := disk_of_bounded (dirichlet_cell hW hx.2.2.1 hb hi.1) hi.2
      have h2 := P1194.ae_cellEvent hD (x.2.label i)
      rw [← show (fibre W P x.2).map (restrictField (cell W x.2 i)) = _ from hf i hi.1] at h2
      have h3 := ae_of_ae_map
        (Lib.N25_2.measurable_restrictField (cell_le' W x.2 i)).aemeasurable h2
      refine measure_mono_null ?_ (ae_iff.1 h3)
      rintro h ⟨-, -, hh⟩ hk
      exact hh ⟨cell_le' W x.2 i, hk⟩
    · refine measure_mono_null ?_ measure_empty
      rintro h ⟨h2, h3, -⟩
      exact hi ⟨h2, h3⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1] with y hy i hi hb
  by_contra h
  exact hy (mem_iUnion.2 ⟨i, hi, hb, fun h2 => h h2.2⟩)

end CriticalFK.P1348
