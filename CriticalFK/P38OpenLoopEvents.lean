import CriticalFK.P38LocalAgreementClosed
import CriticalFK.P38ShieldEvents

/-! Open events detecting retained loops. These events allow separating-cell
estimates to pass to a weak limit without presuming continuity of restriction. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical ENNReal

namespace CriticalFK.P38
open ST3

theorem filterCollection_empty (A : Set Loop) :
    filterCollection A emptyCollection = emptyCollection := by
  apply collection_ext
  intro a
  simp only [filterCollection_multiplicity, emptyCollection, ite_self]

theorem isOpen_exists_loop {A : Set Loop} (hA : IsOpen A) :
    IsOpen {Γ : LoopCollection |
      ∃ a : NonconstantLoop, Γ.multiplicity a ≠ 0 ∧ a.val ∈ A} := by
  have hc := (isClosed_filterCollection_agreement hA).preimage
    (continuous_id.prodMk (continuous_const (y := emptyCollection)))
  change IsClosed {Γ : LoopCollection |
    filterCollection A Γ = filterCollection A emptyCollection} at hc
  rw [filterCollection_empty] at hc
  have he : {Γ : LoopCollection |
      ∃ a : NonconstantLoop, Γ.multiplicity a ≠ 0 ∧ a.val ∈ A} =
      {Γ | filterCollection A Γ = emptyCollection}ᶜ := by
    ext Γ
    simp only [mem_setOf_eq, mem_compl_iff, filterCollection_eq_empty_iff, not_forall]
    tauto
  rw [he]
  exact hc.isOpen_compl

theorem isOpen_trace_hits {U : Set Sphere} (hU : IsOpen U) :
    IsOpen {a : Loop | ∃ x ∈ a.trace, x ∈ U} := by
  apply Metric.isOpen_iff.2
  rintro a ⟨x, hx, hxU⟩
  obtain ⟨t, rfl⟩ := hx
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hU _ hxU
  refine ⟨δ, hδ, ?_⟩
  intro b hb
  have hd : P12.frechet (Quot.out a) (Quot.out b) < δ := by
    change dist a b < δ
    simpa only [Metric.mem_ball, dist_comm] using hb
  obtain ⟨e, he⟩ := P12.frechet_exists_lt hd
  refine ⟨(Quot.out b) (e t), mem_range_self _, hball ?_⟩
  rw [Metric.mem_ball, dist_comm]
  exact (ContinuousMap.dist_apply_le_dist
    (f := Quot.out a) (g := P12.reparam (Quot.out b) e) t).trans_lt he

theorem isOpen_large_loop_outside_closed (δ : ℝ) {C : Set Sphere} (hC : IsClosed C) :
    IsOpen {Γ : LoopCollection | ∃ a : NonconstantLoop,
      Γ.multiplicity a ≠ 0 ∧ δ < a.val.diameter ∧ ¬ a.val.trace ⊆ C} := by
  have he : {a : Loop | δ < a.diameter ∧ ¬ a.trace ⊆ C} =
      {a | δ < a.diameter} ∩ {a | ∃ x ∈ a.trace, x ∈ Cᶜ} := by
    ext a
    simp only [mem_setOf_eq, mem_inter_iff, mem_compl_iff, not_subset]
  apply isOpen_exists_loop (A := {a : Loop | δ < a.diameter ∧ ¬ a.trace ⊆ C})
  rw [he]
  exact (isOpen_lt continuous_const P13.diameter_continuous).inter
    (isOpen_trace_hits hC.isOpen_compl)

#print axioms isOpen_large_loop_outside_closed

end CriticalFK.P38
