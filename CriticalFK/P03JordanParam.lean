import CriticalFK.P03EssentialSimple
import IGBlueprint.Lib.N30_1Arc
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! A simple closed interval traversal has a prescribed Schoenflies extension.
The parametrization is retained, so its metric length is unchanged. -/
noncomputable section
open Set Filter Topology unitInterval
open scoped Real Classical
open QuantumZipper.CA.Topo
namespace CriticalFK.P03

theorem simple_loop_schoenflies (c : C(I, ℂ)) (hc : c 0 = c 1)
    (hi : InjOn c (Iio (1 : I))) :
    ∃ G : ℂ ≃ₜ ℂ, ∀ t : I, G (circleLoop 1 t) = c t := by
  let p : Path (c 0) (c 0) := ⟨c, rfl, hc.symm⟩
  let l : AddCircle (1 : ℝ) → ℂ := AddCircle.liftIco 1 0 p.extend
  have hl : Continuous l := AddCircle.liftIco_zero_continuous
    (by simpa only [Path.extend_zero, Path.extend_one]) p.continuous_extend.continuousOn
  have hli : Function.Injective l := by
    intro a b hab
    let s := AddCircle.equivIco (1 : ℝ) 0 a
    let t := AddCircle.equivIco (1 : ℝ) 0 b
    have hs : (s : ℝ) ∈ Ico (0 : ℝ) 1 := by simpa using s.2
    have ht : (t : ℝ) ∈ Ico (0 : ℝ) 1 := by simpa using t.2
    have he : c ⟨s, hs.1, hs.2.le⟩ = c ⟨t, ht.1, ht.2.le⟩ := by
      change p.extend s = p.extend t at hab
      rw [Path.extend_apply p ⟨hs.1, hs.2.le⟩,
        Path.extend_apply p ⟨ht.1, ht.2.le⟩] at hab
      exact hab
    have he' := hi hs.2 ht.2 he
    have heR : (s : ℝ) = t := congrArg (fun u : I => (u : ℝ)) he'
    exact (AddCircle.equivIco (1 : ℝ) 0).injective (Subtype.ext heR)
  have hlt (t : I) : l (t : ℝ) = c t := by
    by_cases ht : t = 1
    · subst t
      change l ((1 : ℝ) : AddCircle (1 : ℝ)) = c 1
      rw [AddCircle.coe_period]
      have he := AddCircle.liftIco_zero_coe_apply (f := p.extend)
        (show (0 : ℝ) ∈ Ico (0 : ℝ) 1 by norm_num)
      rw [Path.extend_zero] at he
      exact he.trans hc
    · rw [show l (t : ℝ) = p.extend t from
        AddCircle.liftIco_zero_coe_apply ⟨t.2.1, lt_of_le_of_ne t.2.2
          (fun h => ht (Subtype.ext h))⟩]
      exact Path.extend_apply p t.2
  let e : AddCircle (1 : ℝ) ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
  let F : Circle → ℂ := l ∘ e.symm
  have hF : Continuous F := hl.comp e.symm.continuous
  let γ : ℂ → ℂ := fun z => if hz : z ∈ Submonoid.unitSphere ℂ then F ⟨z, hz⟩ else 0
  have hγ (z : ℂ) (hz : z ∈ Metric.sphere (0 : ℂ) 1) :
      γ z = F ⟨z, hz⟩ := by
    exact dif_pos (show z ∈ Submonoid.unitSphere ℂ from hz)
  have hγc : ContinuousOn γ (Metric.sphere (0 : ℂ) 1) := by
    rw [continuousOn_iff_continuous_restrict]
    have hF' : Continuous (fun z : Metric.sphere (0 : ℂ) 1 =>
        F ⟨z, z.2⟩) :=
      hF.comp (continuous_subtype_val.subtype_mk _)
    exact hF'.congr (fun z => (hγ z z.2).symm)
  have hγi : InjOn γ (Metric.sphere (0 : ℂ) 1) := by
    intro z hz w hw he
    rw [hγ z hz, hγ w hw] at he
    exact congrArg Subtype.val (e.symm.injective (hli he))
  obtain ⟨G, hG, _⟩ := IGBlueprint.Lib.N30_1Arc.exists_homeo_param hγc hγi
  refine ⟨G, fun t => ?_⟩
  have he (t : I) : (e (t : ℝ) : ℂ) = circleLoop 1 t := by
    simp [e, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk,
      Circle.coe_exp, circleLoop, circleMap]
  have hmem : circleLoop 1 t ∈ Metric.sphere (0 : ℂ) 1 := by
    rw [← he]
    exact (e (t : ℝ)).property
  rw [hG _ hmem, hγ _ hmem]
  have hsub : (⟨circleLoop 1 t, hmem⟩ : Circle) = e (t : ℝ) :=
    Subtype.ext (he t).symm
  rw [hsub]
  change l (e.symm (e (t : ℝ))) = c t
  rw [e.symm_apply_apply, hlt]

end CriticalFK.P03
