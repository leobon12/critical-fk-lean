import CriticalFK.P637Charts
import CriticalFK.P636Core
import CriticalFK.P432Nest
import MoT.SRO5A
import MoT.S15A4I

/-! P637: two charts of a Jordan disk with the same ordered marks represent
the same bead. -/

set_option autoImplicit false
noncomputable section
open Set IGBlueprint MoT MoT.Anc MoT.Anc6
open scoped Classical

namespace CriticalFK.P637

theorem same_domain_fields {x : ST2.State} {f g : SphereMap}
    {U : Region} {a b : Sph} {u v : HField}
    (hf : ChordChart f U a b) (hg : ChordChart g U a b)
    (ha : a ∉ U) (hi : InjOn g (closure half))
    (hu : S50.SurfaceIn x f u) (hv : S50.SurfaceIn x g v) :
    ∃ d : ℝ, 0 < d ∧ u = chg 2 hWin (mulChart d) v ∧
      ∀ z ∈ H, f (pt z) = g (pt (d * z)) := by
  obtain ⟨M, hM, hMh⟩ := P636.exists_toPole a
  have hMU : pole ∉ M '' U := by
    rintro ⟨z, hz, he⟩
    exact ha (M.injective (he.trans hM.symm) ▸ hz)
  have hF : ChordChart (M ∘ f) (M '' U) (M a) (M b) :=
    ⟨P642.half_post hf.1 hMh, congrArg M hf.2.1, congrArg M hf.2.2⟩
  have hG : ChordChart (M ∘ g) (M '' U) (M a) (M b) :=
    ⟨P642.half_post hg.1 hMh, congrArg M hg.2.1, congrArg M hg.2.2⟩
  have hI : InjOn (M ∘ g) (closure half) := fun z hz w hw he =>
    hi hz hw (M.injective he)
  have h0 : (M ∘ f) (pt 0) = (M ∘ g) (realPt 0) := by
    rw [P432.real_zero, hF.2.1, hG.2.1]
  have h1 : (M ∘ f) pole = (M ∘ g) pole := hF.2.2.trans hG.2.2.symm
  obtain ⟨d, hd, he, _⟩ := P432.chart_marks hF hG hMU hI h0 h1
  have he' : ∀ z ∈ H, f (pt z) = g (pt (d * z)) := by
    intro z hz
    apply M.injective
    simpa only [Complex.ofReal_zero, add_zero, Function.comp_apply] using he z hz
  have hs : ∀ z ∈ H, ∃ w ∈ H, f (pt z) = g (pt w) := by
    intro z hz
    refine ⟨d * z, ?_, he' z hz⟩
    exact (conf_mul_half hd).maps hz
  obtain ⟨κ, hκ, hrel, hfield⟩ := surface_transition hv hu hs
  refine ⟨d, hd, hfield.trans ?_, he'⟩
  apply SRO5.chg_congr 2
  intro z hz
  apply OnePoint.coe_injective
  exact hi (subset_closure ⟨κ z, hκ.maps hz, rfl⟩)
    (subset_closure ⟨d * z, (conf_mul_half hd).maps hz, rfl⟩)
    ((hrel z hz).trans (he' z hz))

theorem same_domain_bead {x : ST2.State} {f g : SphereMap}
    {U : Region} {a b : Sph} {u v : HField}
    (hf : ChordChart f U a b) (hg : ChordChart g U a b)
    (ha : a ∉ U) (hi : InjOn g (closure half))
    (hu : S50.SurfaceIn x f u) (hv : S50.SurfaceIn x g v) :
    Bead.of 2 u = Bead.of 2 v := by
  obtain ⟨d, hd, rfl, _⟩ := same_domain_fields hf hg ha hi hu hv
  exact S15A4.bead_dil hd _

end CriticalFK.P637
