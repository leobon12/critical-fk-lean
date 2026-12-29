import CriticalFK.F01ChartNeighborhood

/-! Joining rectangles vertically, by interchanging the two topological
parameter axes. The parameter homeomorphism need not be holomorphic. -/
noncomputable section
open Set Metric Topology
open IGBlueprint (Sph)

namespace CriticalFK.F01

def swapPlane : ℂ ≃ₜ ℂ :=
  (Complex.equivRealProdCLM.toHomeomorph.trans (Homeomorph.prodComm ℝ ℝ)).trans
    Complex.equivRealProdCLM.toHomeomorph.symm

theorem swapPlane_apply (z : ℂ) : swapPlane z = (⟨z.im, z.re⟩ : ℂ) := rfl

theorem swapPlane_involutive : Function.Involutive swapPlane := fun _ => rfl

theorem swapPlane_closedRect (a b c d : ℝ) :
    swapPlane '' closedRect a b c d = closedRect c d a b := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨hw.2.2.1, hw.2.2.2, hw.1, hw.2.1⟩
  · intro hz
    exact ⟨swapPlane z, ⟨hz.2.2.1, hz.2.2.2, hz.1, hz.2.1⟩, swapPlane_involutive z⟩

theorem diskParameter_swap_rectangle {X : Type*} [TopologicalSpace X]
    (T : X ≃ₜ Sph) (a b c d : ℝ) :
    diskParameter (T.trans swapPlane.onePointCongr) '' closedRect c d a b =
      diskParameter T '' closedRect a b c d := by
  rw [← swapPlane_closedRect a b c d]
  exact diskParameter_change_image T swapPlane _

namespace ComplexAtlas
variable {X : Type*} [TopologicalSpace X] (A : ComplexAtlas X)

theorem join_rectangle_neighborhoods_vertical (T : X ≃ₜ Sph) {a b c d m : ℝ}
    (hab : a < b) (hcm : c < m) (hmd : m < d)
    (hbottom : A.HasChartNeighborhood (diskParameter T '' closedRect a b c m))
    (htop : A.HasChartNeighborhood (diskParameter T '' closedRect a b m d)) :
    A.HasChartNeighborhood (diskParameter T '' closedRect a b c d) := by
  have hb : A.HasChartNeighborhood
      (diskParameter (T.trans swapPlane.onePointCongr) '' closedRect c m a b) := by
    rwa [diskParameter_swap_rectangle]
  have ht : A.HasChartNeighborhood
      (diskParameter (T.trans swapPlane.onePointCongr) '' closedRect m d a b) := by
    rwa [diskParameter_swap_rectangle]
  have h := A.join_rectangle_neighborhoods (T.trans swapPlane.onePointCongr) hcm hmd hab hb ht
  rwa [diskParameter_swap_rectangle] at h

end ComplexAtlas
end CriticalFK.F01
