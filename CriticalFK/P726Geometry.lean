import CriticalFK.P626Plan
import CriticalFK.P38DiskLaw
import CriticalFK.P157Inside
import CriticalFK.P201Loops

/-! P726: the nested loops of the unit disk are simple and lie inside the open disk
(`CriticalFK.P626.Gap8`). The law `nest` is the validated S43 law (`P38.NestedDisk_of`);
containment comes from compact containment of every cell in its parent. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal Classical

namespace CriticalFK.P726
open S49 ST3

theorem nestP_spec (h : S43.U6_1a) : S43.IsNestedCLE4In (S43.disk 1) S49.nestP :=
  Classical.epsilon_spec
    ((P38.NestedDisk_of h).1 (P38.roundWindow 1) (P38.roundWindow_boundedDisk one_pos)).exists

/-- Every loop of an exact readout lies in the open root domain. -/
theorem readout_inside {U : Window} {c : ℝ} {k : Fld U} {Γ : LoopCollection}
    (hc : P38.ChildClosureInside U c k) (hr : S43.IsNestedReadout U c k Γ)
    (i : Occurrence Γ) : (occurrenceLoop i).trace ⊆ onSphere U := by
  obtain ⟨e, he⟩ := hr
  obtain ⟨⟨s, hs, ha⟩, rfl⟩ := e.surjective i
  rw [(he _).2]
  cases s with
  | nil => exact (hs rfl).elim
  | cons n s =>
    rw [P38.s43_nodeState]
    exact frontier_subset_closure.trans ((hc s n ((P38.s43_activeNode U c k _).1 ha)).trans
      (image_mono (P38.node_domain_subset_root U c k s)))

/-- One full event: simple disjoint loops, all inside the open unit disk. -/
theorem nest_geometry (h : S43.U6_1a) :
    ∀ᵐ Γ ∂nest, Γ.IsSimpleDisjoint ∧
      ∀ i : Occurrence Γ, (occurrenceLoop i).trace ⊆ S43.disk 1 := by
  obtain ⟨F, hF, he, hr⟩ := P38.s43_disk_witness (W := P38.roundWindow 1) (nestP_spec h)
  have hi := P38.ae_childClosureInside h.1 (P38.roundWindow_boundedDisk one_pos) 0
  have hn : NullMeasurableSet {Γ : LoopCollection | Γ.IsSimpleDisjoint ∧
      ∀ i : Occurrence Γ, (occurrenceLoop i).trace ⊆ S43.disk 1} nest :=
    (P38.null_simpleDisjoint nest inferInstance).inter
      P157.measurable_inside.nullMeasurableSet
  have hN : nest = (gffLaw (P38.roundWindow 1) (fun _ => 0)).map F := he.symm
  rw [hN] at hn ⊢
  rw [ae_iff]
  change ((gffLaw (P38.roundWindow 1) (fun _ => 0)).map F) {Γ : LoopCollection | Γ.IsSimpleDisjoint ∧
      ∀ i : Occurrence Γ, (occurrenceLoop i).trace ⊆ S43.disk 1}ᶜ = 0
  rw [Measure.map_apply₀ hF hn.compl]
  refine ae_iff.1 ?_
  filter_upwards [hr, hi] with k hk hc
  exact ⟨hk.2, readout_inside hc hk.1⟩

/-- A loop which surrounds 0 does not hit 0. -/
theorem zero_notMem_trace {L : Loop} (h : S08.surroundsZero L) :
    (OnePoint.some (0 : ℂ) : Sphere) ∉ L.trace := fun h0 => h (Or.inl h0)

theorem trace_punctured {L : Loop} (hd : L.trace ⊆ S43.disk 1)
    (h : S08.surroundsZero L) : L.trace ⊆ pt '' points pWin := by
  intro x hx
  obtain ⟨z, hz, rfl⟩ := hd hx
  refine ⟨z, ?_, rfl⟩
  have h0 : z ≠ 0 := by
    rintro rfl
    exact zero_notMem_trace h hx
  have hz1 : ‖z‖ < 1 := by simpa using hz
  rw [P615.points_ringWin]
  exact ⟨norm_pos_iff.2 h0, hz1⟩

/-- The target, without hypotheses: `S43.U6_1a` is `P201.U6_1a_new`. The premise
`E2_loops` of `Gap8` is not needed. -/
theorem Gap8_of : CriticalFK.P626.Gap8 := by
  intro _
  filter_upwards [nest_geometry P201.U6_1a_new] with Γ hΓ
  exact ⟨hΓ.1.1, fun i hi => trace_punctured (hΓ.2 i) hi⟩

end CriticalFK.P726

#print axioms CriticalFK.P726.Gap8_of
