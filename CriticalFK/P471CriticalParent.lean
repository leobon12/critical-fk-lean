import CriticalFK.P471CriticalCollar
import CriticalFK.P471SequenceLaw
import CriticalFK.P100Good
import CriticalFK.P88Main
import CriticalFK.P114Shift
import CriticalFK.P131Finite

/-! The original critical disk supplies the boundary measure used on a collar. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P471
open S04 S05

theorem parentHalf_eq (d : MarkedD) :
    parentHalf d = MoT.Anc6.ofStrip 2 d.1.1.1 :=
  (P100.read_unit 2 d.1.1).symm

theorem diskLaw_half (s : ℝ) :
    (diskLaw 2 s).map (fun D => MoT.Anc6.ofStrip 2 D.1) = diskHalfLaw 2 s := by
  have hm : Measurable (fun D : DiskState => MoT.Anc6.ofStrip 2 D.1) :=
    (P91.measurable_ofStrip 2).comp measurable_fst
  rw [diskLaw, Measure.map_map hm (P88.measurable_state 2 s)]
  rfl

theorem K_fst {s : ℝ} (hs : 0 < s) : (K 2 s).map Prod.fst = diskLaw 2 s := by
  change (sampledRootLaw 2 s).map Prod.fst = _
  rw [P91.sampled_eq]
  exact P91.graph_fst _ ((P149.critical_boundary_good hs).mono fun D hD =>
    P91.lenOf_one hs id measurable_id hD)

theorem K_parent_cg {s : ℝ} (hs : 0 < s) :
    ∀ᵐ d ∂K 2 s, P291.CG {0}ᶜ (MoT.Anc6.ofStrip 2 d.1.1) := by
  have he := P291.cg_ae (S34J1.flat isOpen_compl_singleton) (P88.half_edge_law 2 s)
  rw [← diskLaw_half s] at he
  have hd := ae_of_ae_map ((P91.measurable_ofStrip 2).comp measurable_fst).aemeasurable he
  rw [← K_fst hs] at hd
  exact ae_of_ae_map measurable_fst.aemeasurable hd

theorem diskLaw_canonical (s : ℝ) :
    ∀ᵐ D ∂diskLaw 2 s, D = diskState 2 D.1 := by
  apply (ae_map_iff (P88.measurable_state 2 s).aemeasurable
    (measurableSet_eq_fun measurable_id
      ((P101.measurable_diskState 2).comp measurable_fst))).2
  exact Eventually.of_forall fun _ => rfl

theorem stored_boundary {s : ℝ} (hs : 0 < s) {D : DiskState}
    (hD : D = diskState 2 D.1) (hL : CircleLength D.2.2 s) :
    (D.2.2 : Measure ℂ) = P104.LM 2 (MoT.Anc6.ofStrip 2 D.1) := by
  have he : D.2.2 = finiteVersion (P104.LM 2 (MoT.Anc6.ofStrip 2 D.1)) := by
    conv_lhs => rw [hD]
    exact P91.lengthState_eq 2 D.1
  rw [he] at hL ⊢
  by_cases hfin : IsFiniteMeasure (P104.LM 2 (MoT.Anc6.ofStrip 2 D.1))
  · exact P91.finiteVersion_coe _
  · have hz : finiteVersion (P104.LM 2 (MoT.Anc6.ofStrip 2 D.1)) = 0 := by
      unfold finiteVersion; exact dite_eq_right hfin
    have hm := hL.2.1
    rw [hz] at hm
    exact False.elim ((ENNReal.ofReal_pos.2 hs).ne' hm.symm)

/-- All field assumptions for critical collar transport, on the rooted disk law. -/
theorem K_parent_boundary {s : ℝ} (hs : 0 < s) :
    ∀ᵐ d ∂K 2 s, P291.CG {0}ᶜ (MoT.Anc6.ofStrip 2 d.1.1) ∧
      (d.1.2.2 : Measure ℂ) = P104.LM 2 (MoT.Anc6.ofStrip 2 d.1.1) ∧
      CircleLength d.1.2.2 s ∧ d.2 ∈ boundaryCircle := by
  have hc := diskLaw_canonical s
  rw [← K_fst hs] at hc
  filter_upwards [K_parent_cg hs, ae_of_ae_map measurable_fst.aemeasurable hc,
    P91.sampled_good hs (P149.critical_boundary_good hs)] with d hg hd hL
  exact ⟨hg, stored_boundary hs hd hL.1, hL⟩

theorem label_avoids {s u : ℝ} (hs : 0 < s) (hu : u ∈ Ioo (0 : ℝ) 1)
    {ν : Measure ℂ} (H : CircleLength ν s) (a : ℂ) :
    ∀ᵐ x ∂lengthProbability ν, boundaryLabel ν x u ≠ a := by
  have hn : ∀ᵐ x ∂lengthProbability ν, x ≠ boundaryLabel ν a (1 - u) := by
    rw [ae_iff]
    simp only [not_not, Set.ofPred_eq_eq_singleton, lengthProbability,
      Measure.smul_apply, smul_eq_mul, H.2.2.1, mul_zero]
  filter_upwards [P91.lengthProbability_circle H, hn] with x hx hn he
  apply hn
  rw [← he, P114.label_back hs H hx hu]

theorem K_target_avoids {s u : ℝ} (hs : 0 < s) (hu : u ∈ Ioo (0 : ℝ) 1)
    (a : ℂ) :
    ∀ᵐ d ∂K 2 s, boundaryLabel d.1.2.2 d.2 u ≠ a := by
  change ∀ᵐ d ∂sampledRootLaw 2 s, _
  rw [P91.sampled_eq]
  apply P91.ae_graph (P91.lenOf id measurable_id)
    (measurableSet_eq_fun (P91.measurable_mark u).snd measurable_const).compl
  exact (P149.critical_boundary_good hs).mono fun D hD => label_avoids hs hu hD a

#print axioms K_parent_boundary
end CriticalFK.P471
