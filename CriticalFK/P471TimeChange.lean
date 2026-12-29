import CriticalFK.P471Prefix
import Mathlib.Order.Hom.Set
import Mathlib.Topology.Order.MonotoneContinuity

/-! The inverse of a continuous increasing prefix clock. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped NNReal
namespace CriticalFK.P471

variable {φ : ℝ≥0 → ℝ≥0} {S : ℝ≥0}

def prefixIso (hc : ContinuousOn φ (Icc 0 S)) (hm : StrictMonoOn φ (Icc 0 S))
    (h0 : φ 0 = 0) : Icc (0 : ℝ≥0) S ≃o Icc (0 : ℝ≥0) (φ S) :=
  (hm.orderIso φ (Icc 0 S)).trans
    (Set.orderIsoOfEq _ _ (prefix_image hc hm h0 rfl))

theorem prefixIso_val (hc : ContinuousOn φ (Icc 0 S)) (hm : StrictMonoOn φ (Icc 0 S))
    (h0 : φ 0 = 0) (r : Icc (0 : ℝ≥0) S) :
    ((prefixIso hc hm h0 r : Icc (0 : ℝ≥0) (φ S)) : ℝ≥0) = φ r := rfl

/-- Both directions of the stopped clock, extended arbitrarily outside the intervals. -/
theorem prefix_inverse (hc : ContinuousOn φ (Icc 0 S)) (hm : StrictMonoOn φ (Icc 0 S))
    (h0 : φ 0 = 0) : ∃ ψ : ℝ≥0 → ℝ≥0,
    ContinuousOn ψ (Icc 0 (φ S)) ∧ StrictMonoOn ψ (Icc 0 (φ S)) ∧ ψ 0 = 0 ∧
    ψ (φ S) = S ∧ (∀ r ≤ S, ψ (φ r) = r) ∧
    (∀ t ≤ φ S, ψ t ≤ S ∧ φ (ψ t) = t) := by
  let e := prefixIso hc hm h0
  let ψ : ℝ≥0 → ℝ≥0 := fun t => if ht : t ≤ φ S then (e.symm ⟨t, zero_le, ht⟩).val else 0
  have hv (t : Icc (0 : ℝ≥0) (φ S)) : ψ t = (e.symm t).val := by
    dsimp only [ψ]; rw [dif_pos t.property.2]
  have hleft (r : Icc (0 : ℝ≥0) S) : ψ (φ r) = r := by
    rw [← prefixIso_val hc hm h0 r]
    change ψ (e r).val = r.val
    rw [hv, e.symm_apply_apply]
  have hright (t : Icc (0 : ℝ≥0) (φ S)) : φ (ψ t) = t := by
    rw [hv, ← prefixIso_val hc hm h0 (e.symm t)]
    exact congrArg Subtype.val (e.apply_symm_apply t)
  refine ⟨ψ, ?_, ?_, ?_, hleft ⟨S, zero_le, le_rfl⟩,
    fun r hr => hleft ⟨r, zero_le, hr⟩, fun t ht => ⟨?_, hright ⟨t, zero_le, ht⟩⟩⟩
  · rw [continuousOn_iff_continuous_restrict]
    have he : Continuous fun t : Icc (0 : ℝ≥0) (φ S) => (e.symm t).val :=
      continuous_subtype_val.comp e.symm.continuous
    exact he.congr fun t => (hv t).symm
  · intro a ha b hb hab
    rw [hv ⟨a, ha⟩, hv ⟨b, hb⟩]
    exact e.symm.strictMono (show (⟨a, ha⟩ : Icc (0 : ℝ≥0) (φ S)) < ⟨b, hb⟩ from hab)
  · simpa only [h0] using hleft ⟨0, le_rfl, zero_le⟩
  · rw [hv ⟨t, zero_le, ht⟩]
    exact (e.symm ⟨t, zero_le, ht⟩).property.2

#print axioms prefix_inverse
end CriticalFK.P471
