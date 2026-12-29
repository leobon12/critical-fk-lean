import CriticalFK.P54EndArea
import CriticalFK.P48ChartBasics

/-! Cofinite plane charts for a fixed Möbius change of sphere coordinates. -/
noncomputable section
open MeasureTheory Set Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P54
open S01 ST2

def mobiusExcluded (f : Sphere ≃ₜ Sphere) : Set Sphere := {pole, pt 0, pt 1, f pole}

theorem mobiusExcluded_finite (f : Sphere ≃ₜ Sphere) : (mobiusExcluded f).Finite := by
  simp [mobiusExcluded]

def mobiusSource (f : Sphere ≃ₜ Sphere) : Window :=
  ⟨pt ⁻¹' (mobiusExcluded f)ᶜ,
    (mobiusExcluded_finite f).isClosed.isOpen_compl.preimage OnePoint.continuous_coe⟩

def mobiusTarget (f : Sphere ≃ₜ Sphere) : Window :=
  ⟨(fun z => f (pt z)) ⁻¹' (mobiusExcluded f)ᶜ,
    (mobiusExcluded_finite f).isClosed.isOpen_compl.preimage
      (f.continuous.comp OnePoint.continuous_coe)⟩

theorem mobiusSource_cofinite (f : Sphere ≃ₜ Sphere) :
    (points (mobiusSource f))ᶜ.Finite := by
  change (pt ⁻¹' (mobiusExcluded f)ᶜ)ᶜ.Finite
  rw [← preimage_compl, compl_compl]
  exact (mobiusExcluded_finite f).preimage OnePoint.coe_injective.injOn

theorem mobiusTarget_cofinite (f : Sphere ≃ₜ Sphere) :
    (points (mobiusTarget f))ᶜ.Finite := by
  change ((fun z => f (pt z)) ⁻¹' (mobiusExcluded f)ᶜ)ᶜ.Finite
  rw [← preimage_compl, compl_compl]
  exact (mobiusExcluded_finite f).preimage (f.injective.comp OnePoint.coe_injective).injOn

theorem mobiusSource_sampled (f : Sphere ≃ₜ Sphere) : mobiusSource f ≤ sampledPlaneWindow := by
  intro z hz
  change z ∈ points sampledPlaneWindow
  rw [sampledWindow_points]
  change pt z ∉ mobiusExcluded f at hz
  simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff]
  rintro (rfl | rfl) <;> exact hz (by simp [mobiusExcluded])

theorem mobiusTarget_finite {f : Sphere ≃ₜ Sphere} {z : ℂ}
    (hz : z ∈ points (mobiusTarget f)) : f (pt z) ≠ pole :=
  fun he => hz (by change f (pt z) ∈ mobiusExcluded f; rw [he]; simp [mobiusExcluded])

theorem mobiusRead_point {f : Sphere ≃ₜ Sphere} {z : ℂ}
    (hz : z ∈ points (mobiusTarget f)) :
    pt (chartRead f false false z) = f (pt z) :=
  P48.chartPoint_coordinate false (mobiusTarget_finite hz)

theorem mobiusRead_conf (f : Sphere ≃ₜ Sphere) (hf : IsMobius f) :
    MoT.ConfOnto (chartRead f false false) (mobiusTarget f) (mobiusSource f) := by
  obtain ⟨a, b, c, d, hd, he⟩ := hf
  have he' : (f : Sphere → Sphere) = fractional a b c d := funext he
  obtain ⟨A, B, C, D, hdet, hr, hdom⟩ := P48.mobius_charts a b c d hd false false
  rw [← he'] at hr hdom
  have hsub : mobiusTarget f ≤ P10.mobiusWindow C D := by
    intro z hz
    have hm : z ∈ chartDomain f false false := mobiusTarget_finite hz
    rwa [hdom] at hm
  refine ⟨?_, ⟨?_, ?_, ?_⟩⟩
  · rw [hr]
    exact (P10.mobiusLocal_conf A B C D hdet).diff.mono hsub
  · intro z hz
    change pt (chartRead f false false z) ∉ mobiusExcluded f
    rw [mobiusRead_point hz]
    exact hz
  · intro z hz w hw heq
    apply OnePoint.coe_injective
    apply f.injective
    change f (pt z) = f (pt w)
    rw [← mobiusRead_point hz, ← mobiusRead_point hw, heq]
  · intro w hw
    have hi : f.symm (pt w) ≠ pole := by
      intro hi
      have heq := congrArg f hi
      rw [f.apply_symm_apply] at heq
      exact hw (by rw [heq]; simp [mobiusExcluded])
    let z := chartCoordinate false (f.symm (pt w))
    have hz : pt z = f.symm (pt w) := P48.chartPoint_coordinate false hi
    have hzV : z ∈ points (mobiusTarget f) := by
      change f (pt z) ∉ mobiusExcluded f
      rwa [hz, f.apply_symm_apply]
    refine ⟨z, hzV, ?_⟩
    apply OnePoint.coe_injective
    change pt (chartRead f false false z) = pt w
    rw [mobiusRead_point hzV, hz, f.apply_symm_apply]

theorem mobiusRead_field (f : Sphere ≃ₜ Sphere) (hf : IsMobius f) (H : HMinusOne) :
    restrictField (mobiusTarget f) (localField 2 (recoordinate 2 H f)) =
      MoT.chg 2 (mobiusTarget f) (chartRead f false false)
        (restrictField (mobiusSource f) (localField 2 H)) := by
  have hc := (mobiusRead_conf f hf).conf
  have h := recoordinate_spec 2 H f hf _ _ _ hc (fun _ hz => (mobiusRead_point hz).symm)
  apply P11.pullAdd_of_relation hc (hc.corr_cont 2)
  have hQ : MoT.Q 2 = 2 := by norm_num [MoT.Q, QuantumZipper.Qc]
  have hcorr : MoT.corr 2 (chartRead f false false) =
      (fun z => 2 * Real.log ‖deriv (chartRead f false false) z‖) := by
    funext z
    simp only [MoT.corr, hQ]
  rw [hcorr]
  exact h

theorem measurable_mobiusRead (f : Sphere ≃ₜ Sphere) (hf : IsMobius f) :
    Measurable (chartRead f false false) := by
  obtain ⟨a, b, c, d, hd, he⟩ := hf
  have he' : (f : Sphere → Sphere) = fractional a b c d := funext he
  rw [he']
  obtain ⟨A, B, C, D, _, hr, _⟩ := P48.mobius_charts a b c d hd false false
  rw [hr]
  exact (measurable_const.mul measurable_id |>.add_const B).div
    (measurable_const.mul measurable_id |>.add_const D)

end CriticalFK.P54
