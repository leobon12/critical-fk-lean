import CriticalFK.P988Law

/-! P988: chart regularity passes from the tree to the canonical surfaces. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P988
open P609 P25 P25.Tr

theorem gd_congr {f g : SphereMap} (hg : Gd g)
    (he : EqOn f g (closure half)) : Gd f where
  cont := hg.cont.congr he
  inj := fun x hx y hy hxy => hg.inj hx hy ((he hx).symm.trans (hxy.trans (he hy)))
  maps := by
    intro x hx
    rw [he (subset_closure hx)]
    exact hg.maps hx
  diff := hg.diff.congr fun z hz => congrArg value (he (subset_closure ⟨z, hz, rfl⟩))

theorem sameChart_gd {v : S44.Node} {ν : Nd} {ω : Om} (hv : SameChart v ν ω) :
    Gd v.chart := by
  obtain ⟨-, a, ha, he⟩ := hv
  exact gd_congr (((ok1 (show Kn.Vk .root from trivial)).gd ν ω).comp (gd_dil ha)) he

theorem dilation_half {a : ℝ} (ha : 0 < a) : dilation a '' half = half := by
  rw [(gd_dil ha).pt_V, V_dil ha]
  rfl

theorem sameChart_image {v : S44.Node} {ν : Nd} {ω : Om} (hv : SameChart v ν ω) :
    v.chart '' half = Tr0.ch ν ω '' half := by
  obtain ⟨-, a, ha, he⟩ := hv
  rw [(he.mono subset_closure).image_eq, image_comp, dilation_half ha]

theorem charts (hn : SameNodes) : Charts := by
  obtain ⟨N, hN⟩ := exists_ker (show Kn.Vk .root from trivial) one_pos'
  apply to_duo hN
  filter_upwards [hn N hN] with z hz
  constructor
  · intro s σ v hv
    by_cases hσ : σ = []
    · subst σ
      simp only [S44.bead, Option.some.injEq] at hv
      subst v
      exact gd_id
    · obtain ⟨ν, -, hν⟩ := hz.1 s σ v hσ hv
      exact sameChart_gd hν
  · intro s σ v hv
    obtain ⟨ν, -, hν⟩ := hz.2.1 s σ v hv
    exact sameChart_gd hν

end CriticalFK.P988

#print axioms CriticalFK.P988.charts
#print axioms CriticalFK.P988.sameChart_image
