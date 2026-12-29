import CriticalFK.P170Nest
import CriticalFK.S49DefsCut

/-! P938, 3: a Borel choice of a point on a loop around 0: the first point of the positive half line on the loop. -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology Metric IGBlueprint
namespace CriticalFK.P938
open S49 ST3

def hits (L : Loop) : Set ℝ := {s | 0 ≤ s ∧ pt (s : ℂ) ∈ L.trace}
def rootOf (L : Loop) : ℂ := ((sInf (hits L) : ℝ) : ℂ)

theorem continuous_ray : Continuous fun s : ℝ => pt (s : ℂ) := OnePoint.continuous_coe.comp Complex.continuous_ofReal

theorem isClosed_hits (L : Loop) : IsClosed (hits L) :=
  isClosed_Ici.inter ((P170.trace_isClosed L).preimage continuous_ray)

theorem measurableSet_meet (c : ℝ) : MeasurableSet {L : Loop | ∃ s ∈ hits L, s ≤ c} := by
  have hK : IsCompact ((fun s : ℝ => pt (s : ℂ)) '' Icc 0 c) := isCompact_Icc.image continuous_ray
  have e : {L : Loop | ∃ s ∈ hits L, s ≤ c} = {L : Loop | Disjoint L.trace ((fun s : ℝ => pt (s : ℂ)) '' Icc 0 c)}ᶜ := by
    ext L
    simp only [mem_ofPred_eq, mem_compl_iff, not_disjoint_iff]
    constructor
    · rintro ⟨s, hs, hc⟩; exact ⟨_, hs.2, s, ⟨hs.1, hc⟩, rfl⟩
    · rintro ⟨_, h, s, hs, rfl⟩; exact ⟨s, ⟨hs.1, h⟩, hs.2⟩
  rw [e]
  exact (P170.isOpen_miss hK).measurableSet.compl

theorem measurable_rootOf : Measurable rootOf := by
  refine Complex.measurable_ofReal.comp (measurable_of_Iic fun c => ?_)
  have hN : MeasurableSet {L : Loop | (hits L).Nonempty} := by
    have : {L : Loop | (hits L).Nonempty} = ⋃ n : ℕ, {L : Loop | ∃ s ∈ hits L, s ≤ n} := by
      ext L
      simp only [mem_ofPred_eq, mem_iUnion]
      exact ⟨fun ⟨s, hs⟩ => (exists_nat_ge s).imp fun n hn => ⟨s, hs, hn⟩, fun ⟨_, s, hs, _⟩ => ⟨s, hs⟩⟩
    rw [this]; exact MeasurableSet.iUnion fun n => measurableSet_meet n
  have e : (fun L => sInf (hits L)) ⁻¹' Iic c =
      ({L : Loop | (hits L).Nonempty} ∩ {L | ∃ s ∈ hits L, s ≤ c}) ∪ ({L : Loop | (hits L).Nonempty}ᶜ ∩ {_L | 0 ≤ c}) := by
    ext L
    have bdd : BddBelow (hits L) := ⟨0, fun s hs => hs.1⟩
    by_cases h : (hits L).Nonempty
    · simp only [mem_preimage, mem_Iic, mem_union, mem_inter_iff, mem_ofPred_eq, mem_compl_iff, h, true_and, not_true, false_and, or_false]
      exact ⟨fun hc => ⟨_, (isClosed_hits L).csInf_mem h bdd, hc⟩, fun ⟨s, hs, hc⟩ => (csInf_le bdd hs).trans hc⟩
    · simp only [mem_preimage, mem_Iic, mem_union, mem_inter_iff, mem_ofPred_eq, mem_compl_iff, h, false_and, not_false_iff, true_and, false_or]
      rw [not_nonempty_iff_eq_empty.1 h, Real.sInf_empty]
  rw [e]
  exact (hN.inter (measurableSet_meet c)).union (hN.compl.inter (MeasurableSet.const _))

theorem rootOf_mem {L : Loop} (hp : pole ∉ L.trace) (h0 : S08.surroundsZero L) : rootOf L ∈ flat L.trace := by
  have hne : (hits L).Nonempty := by
    by_contra hn
    set A : Set Sph := (fun s : ℝ => pt (s : ℂ)) '' Ici 0 with hA
    have hAc : IsPreconnected A := isPreconnected_Ici.image _ continuous_ray.continuousOn
    have hcl : pole ∈ closure A := by
      have h1 : Tendsto (fun s : ℝ => pt (s : ℂ)) atTop (𝓝 pole) := by
        have h2 : Tendsto (fun s : ℝ => (s : ℂ)) atTop (coclosedCompact ℂ) := by
          rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
          simpa only [Complex.norm_real, Real.norm_eq_abs] using tendsto_abs_atTop_atTop
        exact OnePoint.tendsto_coe_infty.comp h2
      exact mem_closure_of_tendsto h1 ((eventually_ge_atTop 0).mono fun s hs => mem_image_of_mem _ hs)
    have hB : IsPreconnected (insert pole A) :=
      hAc.subset_closure (subset_insert _ _) (insert_subset hcl subset_closure)
    have hoff : insert pole A ⊆ L.traceᶜ := by
      rintro z (rfl | ⟨s, hs, rfl⟩)
      · exact hp
      · exact fun h => hn ⟨s, hs, h⟩
    refine h0 (Or.inr ?_)
    exact hB.subset_connectedComponentIn (mem_insert _ _) hoff (Or.inr ⟨0, self_mem_Ici, by simp; rfl⟩)
  exact ((isClosed_hits L).csInf_mem hne ⟨0, fun s hs => hs.1⟩).2

end CriticalFK.P938
