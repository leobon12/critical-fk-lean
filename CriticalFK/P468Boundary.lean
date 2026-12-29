import CriticalFK.P291Good
import MoT.S34J1A

/-! P468: two critical boundary charts give covariance in every real Möbius chart. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal Classical
namespace CriticalFK.P468
open P291 MoT.S34J1 QuantumZipper.CA

theorem critical_boundary_restrict {h : HField} {I J : Set ℝ}
    (hI : IsOpen I) (hJ : IsOpen J) (hIJ : I ⊆ J) (H : CG J h) :
    S04.boundaryCritical hWin I h = (S04.boundaryCritical hWin J h).restrict I := by
  have hv := P62.Boundary.limit_restrict le_rfl (flat hI) hIJ (H.spec hJ) H.event
  rw [P62.Boundary.restrict_self] at hv
  exact crit_eq hI hv

theorem critical_boundary_union {h : HField} {I J : Set ℝ}
    (hI : IsOpen I) (hJ : IsOpen J) (hu : I ∪ J = univ)
    (H : CG I h) (K : CG J h) : CG univ h := by
  have hg n := edge_union hI hJ hu (H.good n) (K.good n)
  refine ⟨hg, ?_⟩
  obtain ⟨μ, hμ⟩ := H.lim
  obtain ⟨ν, hν⟩ := K.lim
  have hv := P62.Boundary.glue_limits (U := hWin) isOpen_univ
    (W := fun _ => hWin) (J := fun n : ℕ => if n = 0 then I else J)
    (fun _ => le_rfl) (fun n => ?_) (fun x _ => ?_)
    (fun n => (sq_mem n).2) (h := h) (μ := fun n => if n = 0 then μ else ν)
    (fun n => ⟨(hg n).lim, (hg n).bands⟩) (fun i n => ?_) (fun i => ?_)
  · exact ⟨_, hv⟩
  · by_cases hn : n = 0 <;> simp only [hn, ite_true, ite_false]
    exacts [flat hI, flat hJ]
  · rcases (hu ▸ mem_univ x : x ∈ I ∪ J) with hx | hx
    exacts [mem_iUnion.2 ⟨0, by simpa using hx⟩,
      mem_iUnion.2 ⟨1, by simpa using hx⟩]
  · rw [P62.Boundary.restrict_self]
    by_cases hi : i = 0 <;> simp only [hi, ite_true, ite_false]
    exacts [H.event n, K.event n]
  · rw [P62.Boundary.restrict_self]
    by_cases hi : i = 0 <;> simp only [hi, ite_true, ite_false]
    exacts [hμ, hν]

def CriticalBoundaryFull1 (h : HField) : Prop :=
  CG univ h ∧ ∀ x, S04.boundaryCritical hWin univ h {x} = 0

def CriticalBoundaryFull2 (h : HField) : Prop :=
  CriticalBoundaryFull1 h ∧ CriticalBoundaryFull1 (turned 2 h)

theorem critical_boundary_mob {h : HField} (H : CriticalBoundaryFull2 h)
    {p q r s : ℝ} (hd : 0 < p * s - q * r) :
    CriticalBoundaryFull1 (chg 2 hWin (realMobius p q r s) h) ∧
      S04.boundaryCritical hWin univ (chg 2 hWin (realMobius p q r s) h) =
        (S04.boundaryCritical hWin univ h).map (lineMob s (-q) (-r) p) := by
  set h' := chg 2 hWin (realMobius p q r s) h
  have hI : IsOpen {x : ℝ | r * x + s ≠ 0} := isOpen_ne_fun (by fun_prop) continuous_const
  have hK : IsOpen {x : ℝ | p * x + q ≠ 0} := isOpen_ne_fun (by fun_prop) continuous_const
  obtain ⟨a1, a2⟩ := cg_chart (flat isOpen_univ) H.1.1 (edgeChart_mob hd)
  have hd' : 0 < -r * q - -s * p := by linarith
  obtain ⟨b1, b2⟩ := cg_chart (flat isOpen_univ) H.2.1 (edgeChart_mob hd')
  rw [← chg_turned hd h] at b1 b2
  have hu : {x : ℝ | r * x + s ≠ 0} ∪ {x | p * x + q ≠ 0} = univ := by
    refine eq_univ_of_forall fun x => ?_
    by_contra hx
    simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hx
    have : p * s - q * r = 0 := by linear_combination p * hx.1 - r * hx.2
    exact hd.ne' this
  have hE := critical_boundary_union hI hK hu a1 b1
  have r1 : ∀ B ⊆ {x : ℝ | r * x + s ≠ 0}, MeasurableSet B →
      S04.boundaryCritical hWin univ h' B =
        S04.boundaryCritical hWin univ h (lineMob p q r s '' B) := by
    intro B hB hm
    rw [← a2 B hB hm, critical_boundary_restrict hI isOpen_univ (subset_univ _) hE,
      Measure.restrict_eq_self _ hB]
  have r2 : ∀ B ⊆ {x : ℝ | p * x + q ≠ 0}, MeasurableSet B →
      S04.boundaryCritical hWin univ h' B =
        S04.boundaryCritical hWin univ (turned 2 h) (lineMob (-r) (-s) p q '' B) := by
    intro B hB hm
    rw [← b2 B hB hm, critical_boundary_restrict hK isOpen_univ (subset_univ _) hE,
      Measure.restrict_eq_self _ hB]
  have h0 : ∀ x, S04.boundaryCritical hWin univ h' {x} = 0 := by
    intro x
    rcases (hu ▸ mem_univ x : x ∈ {x : ℝ | r * x + s ≠ 0} ∪ {x | p * x + q ≠ 0}) with hx | hx
    · rw [r1 _ (singleton_subset_iff.2 hx) (measurableSet_singleton x), image_singleton]
      exact H.1.2 _
    · rw [r2 _ (singleton_subset_iff.2 hx) (measurableSet_singleton x), image_singleton]
      exact H.2.2 _
  have hrs : r ≠ 0 ∨ s ≠ 0 := by
    by_contra hc
    push Not at hc
    rw [hc.1, hc.2] at hd; simp at hd
  have hrp : -r ≠ 0 ∨ p ≠ 0 := by
    by_contra hc
    push Not at hc
    rw [neg_eq_zero.1 hc.1, hc.2] at hd; simp at hd
  refine ⟨⟨hE, h0⟩, Measure.ext fun B hB => ?_⟩
  rw [Measure.map_apply (lineMob_meas _ _ _ _) hB,
    ← measure_inter_conull (null_root h0 hrs),
    r1 _ inter_subset_right (hB.inter hI.measurableSet), image_mob hd,
    measure_inter_conull (null_root H.1.2 hrp)]

theorem critical_boundary_full_chart {h : HField} (H : CriticalBoundaryFull2 h)
    {p q r s : ℝ} (hd : 0 < p * s - q * r) :
    CriticalBoundaryFull2 (chg 2 hWin (realMobius p q r s) h) := by
  refine ⟨(critical_boundary_mob H hd).1, ?_⟩
  unfold turned
  rw [chg_mob_mob hd (by norm_num)]
  exact (critical_boundary_mob H (by linarith)).1

#print axioms critical_boundary_full_chart
end CriticalFK.P468
