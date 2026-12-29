import CriticalFK.P906Plan
import CriticalFK.P612ShiftLoops

/-! P906: canonical chart readouts and composition of occurrence equivalences. -/
set_option autoImplicit false
noncomputable section
open Set Topology IGBlueprint MoT
open scoped Classical
namespace CriticalFK.P906
open S49 ST3 P622

theorem chartLoops_of : ChartLoops := by
  intro v c
  refine ⟨(P613.inner_data v.hole c.inner).2, ?_⟩
  obtain ⟨a, ha, _, _, hl, _⟩ := v.hole.outer
  rw [c.radiusZero, norm_zero] at ha hl
  have he := (P613.outer_chart_unique (Or.inr rfl) v.hole.simple
    v.hole.sub v.hole.around ha c.outer).2
  exact P612.loopsBy_congr (P612.atInfinity_eqOn (he.mono subset_union_left)) hl

theorem composition_of : Composition := by
  intro Γ Γ' Δ I f g U V e M b hb hsub hf hg hv
  obtain ⟨a, ha⟩ := hf
  obtain ⟨d, hd⟩ := hg
  let all : {i : Occurrence Δ // (occurrenceLoop i).trace ⊆ univ} ≃ Occurrence Δ :=
    { toFun := Subtype.val
      invFun := fun i => ⟨i, subset_univ _⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let a' := a.trans all
  let bs := b.subtypeEquiv (p := fun i => (occurrenceLoop i).trace ⊆ V)
    (q := fun i => (occurrenceLoop i).trace ⊆ U) hsub
  refine ⟨a'.symm.trans (d.trans bs.symm), ?_⟩
  intro i
  let j := a'.symm i
  have haj : (a j).val = i := a'.apply_symm_apply i
  have htrace : (occurrenceLoop i).trace = atInfinity f '' (occurrenceLoop j).trace := by
    rw [← haj]
    exact (ha j).2.2
  have hb' : (occurrenceLoop (d j).val).trace =
      M '' (occurrenceLoop ((a'.symm.trans (d.trans bs.symm)) i).val).trace := by
    simpa [bs, j] using hb (b.symm (d j).val)
  have hsupp : flat (occurrenceLoop j).trace ⊆ ring 0 := by
    intro w hw
    obtain ⟨z, hz, he⟩ := (hd j).2.1 hw
    exact OnePoint.coe_injective he ▸ hz
  have hcore : (occurrenceLoop j).trace = pt '' flat (occurrenceLoop j).trace := by
    apply Subset.antisymm
    · intro z hz
      obtain ⟨w, _, rfl⟩ := (hd j).2.1 hz
      exact ⟨w, hz, rfl⟩
    · rintro _ ⟨w, hw, rfl⟩
      exact hw
  apply M.injective.image_injective
  rw [← hb', (hd j).2.2]
  change atInfinity g '' (occurrenceLoop j).trace =
    M '' (S08.closureExtension e '' flat (occurrenceLoop i).trace)
  rw [htrace, P612.flat_atInfinity_image, image_image, image_image]
  conv_lhs => rw [hcore, image_image]
  apply image_congr
  intro w hw
  change pt (g w) = M (S08.closureExtension e (f w))
  rw [hv w (hsupp hw), M.apply_symm_apply]

#print axioms chartLoops_of
#print axioms composition_of
end CriticalFK.P906
