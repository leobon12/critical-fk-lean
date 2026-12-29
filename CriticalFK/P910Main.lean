import CriticalFK.P910AreaStep
import CriticalFK.P910Branch
import CriticalFK.P910Consistent
import CriticalFK.P910LawStep
import CriticalFK.P910Root
import CriticalFK.P910Split
import CriticalFK.P658Plan

/-! P910: the refinement of a raw coupling (`P658.Gap4`), from the law of the physical route on one disk. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P910
open S48 P658

theorem rootBound_of (h : RootTransfer) : RootBound := by
  intro κ δ η hδ hη
  filter_upwards [core_fix κ hδ hη, eventually_ge_atTop 2] with k h1 h2 w
  have hk : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  let B : Set (S08.Filling × S08.SideLengths × List F14.Step) :=
    {y | y ∈ core k κ ∧ δ * k ≤ y.2.1.left ∧ δ * k ≤ y.2.1.right}
  have hB := h k B η h2 (fun y hy => ?_) (fun b hb => ?_) w
  · refine (measure_mono_ae ?_).trans hB
    filter_upwards [fanLaw_perimeter k] with x hx hh
    obtain ⟨J, hJ, c, hc, hr, ⟨E, r, τ, ps, a1, a2, a3⟩, a4⟩ := hh
    have e : (look (seeded J x.2) c).1.1 = k := (congrArg Sigma.fst (root_filling hc)).trans hx
    have a4' : δ * ((look (seeded J x.2) c).1.1 : ℝ) ≤ (look (seeded J x.2) c).2.2.1.left ∧
      δ * ((look (seeded J x.2) c).1.1 : ℝ) ≤ (look (seeded J x.2) c).2.2.1.right := a4
    rw [e] at a3 a4'
    exact ⟨J, hJ, c, hc, hr, E, r, τ, ps, a1, a2, a3, a4'⟩
  · have := mul_pos hδ hk
    exact ⟨by exact_mod_cast this.trans_le hy.2.1, by exact_mod_cast this.trans_le hy.2.2⟩
  · by_cases hb' : δ * k ≤ (b.left : ℝ) ∧ δ * k ≤ (b.right : ℝ)
    · refine (measure_mono ?_).trans (h1 b hb hb'.1 hb'.2)
      rintro x ⟨v, ps, a1, a2⟩
      exact ⟨v, ps, a1, a2.1⟩
    · refine (le_of_eq (measure_mono_null (t := ∅) ?_ measure_empty)).trans zero_le
      rintro x ⟨v, ps, a1, a2⟩
      exact hb' a2.2

/-- First a subsequence for the areas, then one of it for the consistency. -/
theorem refine_of (hA : AreaRefine) (hC : ConsistentRefine) : RefineCoupling := by
  intro Ω Z _ _ _ _ T Φ hΦ d k w Q hw hQ hraw
  obtain ⟨s, hs, h1⟩ := hA Ω Z T Φ hΦ _ d k w Q _ _ hw (joint_of hQ) hraw
  obtain ⟨t, ht, h2⟩ := hC Ω Z T Φ hΦ _ d (k ∘ s) (w ∘ s) Q _ _ (approaches_sub hw hs) (joint_sub (joint_of hQ) s)
    (hraw.mono fun z hz => raw_sub hz hs)
  have hreg : ∀ᵐ z ∂Q, Regular Φ z.2 := by
    have h := FanRegular_of Ω Z T Φ hΦ
    rw [← hQ.2.2] at h
    exact ae_of_ae_map measurable_snd.aemeasurable h
  refine ⟨s ∘ t, hs.comp ht, ?_⟩
  filter_upwards [hraw, h1, h2, hreg] with z z1 z2 z3 z4
  exact ⟨raw_sub z1 (hs.comp ht), z4, fun a ha => areaConvergence_sub (z2 a ha) ht, z3⟩

/-- **`P658.Gap4`**; the only input which is not proved in the files `P910*` is the law of the physical route (P800, P959). -/
theorem Gap4_from (hR : CriticalFK.P800.PhysicalRouteLaw) : CriticalFK.P658.Gap4 := by
  intro hBranch _ _ _ _
  exact refine_of (AreaRefine_of (Branching_of hBranch) DiskLaw_of)
    (ConsistentRefine_of (Branching_of hBranch) (rootBound_of (transfer_of hR)))

#print axioms Gap4_from
end CriticalFK.P910
