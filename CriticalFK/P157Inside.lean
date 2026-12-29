import CriticalFK.P157Found
import CriticalFK.P170Maps
import CriticalFK.P38NestedContainment
import IGBlueprint.Lib.N25_6LandExt

/-! P157: the loops of nested CLE4 in the unit disk lie in the open disk. -/
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal Classical
namespace CriticalFK.P157
open S07 ST3

lemma disk_compl : IsClosed (disk 1)ᶜ ∧ IsConnected (disk 1)ᶜ :=
  have h := IGBlueprint.Lib.N25_6Land.compl_ball (x := 0) one_pos
  ⟨h.1, h.2.1⟩

lemma inner_disk {a : Loop} (h : a.trace ⊆ disk 1) : loopInterior a ⊆ disk 1 := by
  intro z hz
  by_contra hn
  refine hz (Or.inr ?_)
  exact disk_compl.2.isPreconnected.subset_connectedComponentIn (by rintro ⟨x, -, h⟩; exact OnePoint.coe_ne_infty x h)
    (compl_subset_compl.2 h) hn

lemma measurable_insideLoop : MeasurableSet {a : NonconstantLoop | a.1.trace ⊆ disk 1} := by
  have h := (P170.isOpen_miss disk_compl.1.isCompact).measurableSet.preimage
    (measurable_subtype_coe : Measurable fun a : NonconstantLoop => a.1)
  convert h using 1
  ext a
  exact (disjoint_compl_right_iff_subset).symm

lemma measurable_inside : MeasurableSet {Γ : LoopCollection | Inside Γ} := by
  have hE := P140.LoopEnumeration_exists_of
  have e : {Γ : LoopCollection | Inside Γ} = ⋂ n : ℕ, (fun Γ => loopEnumerator Γ n) ⁻¹'
      (some '' {p : NonconstantLoop × ℕ | p.1.1.trace ⊆ disk 1}ᶜ)ᶜ := by
    ext Γ
    simp only [mem_iInter, mem_preimage, mem_compl_iff]
    constructor
    · rintro h n ⟨p, hp, hn⟩
      exact hp (h ⟨p, ((hE.2 Γ).1 p).2 ⟨n, hn.symm⟩⟩)
    · intro h i
      by_contra hn
      obtain ⟨n, hi⟩ := ((hE.2 Γ).1 i.1).1 i.2
      exact h n ⟨i.1, hn, hi.symm⟩
  rw [e]
  refine .iInter fun n => ?_
  have h1 : MeasurableSet {p : NonconstantLoop × ℕ | p.1.1.trace ⊆ disk 1}ᶜ :=
    (measurable_insideLoop.preimage measurable_fst).compl
  exact ((measurable_pi_apply n).comp hE.1) (MeasurableSet.compl (by
    exact MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨_, h1, rfl⟩)))

theorem nested_inside (hTV : S10.U6_1a) {ν : ProbabilityMeasure LoopCollection}
    (h : IsNestedCLE4In (disk 1) ν) :
    ∀ᵐ Γ ∂(ν : Measure LoopCollection), Inside Γ := by
  obtain ⟨W, hW, hWU, F, hF, hmap, hAE⟩ := h
  rw [← hmap, ae_map_iff hF measurable_inside]
  filter_upwards [hAE, P38.ae_childClosureInside hTV.1 hW 0] with J hJ hI
  obtain ⟨⟨e, he⟩, -⟩ := P38.s43_readout_iff.1 hJ.1
  intro i
  have htr := he (e.symm i)
  rw [e.apply_symm_apply] at htr
  generalize e.symm i = v at htr
  obtain ⟨s, hs, ha⟩ := v
  cases s with
  | nil => exact (hs rfl).elim
  | cons n r =>
    rw [htr]
    have hsub : IGBlueprint.onSphere (P38.nodeState W 0 J r).1 ⊆ disk 1 := by
      rw [← hWU]
      exact Set.image_mono (P38.node_domain_subset_root W 0 J r)
    exact frontier_subset_closure.trans ((hI r n ha).trans hsub)

end CriticalFK.P157
