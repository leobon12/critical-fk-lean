import CriticalFK.F01PeripheralCells
import CriticalFK.F01SymmetricCharts

/-! Inside the original half of a double, cell transitions are exactly
transitions between the original holomorphic disk coordinates. -/
noncomputable section
open Set Metric Filter Topology
open IGBlueprint (Sph pt value)

namespace CriticalFK.F01

theorem cell_spherical_inverse {X : Type*} [TopologicalSpace X]
    (v : ℂ → X) (F : X → ℂ) (W : Set ℂ)
    (b : OpenPartialHomeomorph X ℂ) (G : OpenPartialHomeomorph Sph Sph)
    (hbs : b.source = v '' (ball (0 : ℂ) 1 ∩ W)) (hbt : b.target = ball 0 1)
    (hb : ∀ x, b x = F x) (hGs : G.source = doubleSource W)
    (hG : ∀ x, G x = doubledMap (F ∘ v) x) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ∃ t ∈ ball (0 : ℂ) 1 ∩ W, G.symm (pt z) = pt t ∧ v t = b.symm z := by
  have hzt : z ∈ b.target := hbt ▸ hz
  obtain ⟨t, ht, hvt⟩ := hbs ▸ b.map_target hzt
  have hpt : pt t ∈ G.source := by
    rw [hGs]
    change diskFold (pt t) ∈ W
    rw [diskFold_pt (ball_subset_closedBall ht.1)]
    exact ht.2
  have he : G (pt t) = pt z := by
    rw [hG, doubledMap_pt _ (ball_subset_closedBall ht.1)]
    change pt (F (v t)) = pt z
    rw [hvt, ← hb, b.right_inv hzt]
  exact ⟨t, ht, by rw [← he, G.left_inv hpt], hvt⟩

namespace ComplexAtlas
variable {X : Type*} [TopologicalSpace X] (A : ComplexAtlas X)

theorem cell_transition_inner (v : ℂ → X) (F F' : X → ℂ) (W W' : Set ℂ)
    (b : OpenPartialHomeomorph X ℂ) (hbhol : A.IsHolomorphicChart b)
    (hbs : b.source = v '' (ball (0 : ℂ) 1 ∩ W)) (hbt : b.target = ball 0 1)
    (hb : ∀ x, b x = F x)
    (G G' : OpenPartialHomeomorph Sph Sph)
    (hGs : G.source = doubleSource W) (hGs' : G'.source = doubleSource W')
    (hG : ∀ x, G x = doubledMap (F ∘ v) x) (hG' : ∀ x, G' x = doubledMap (F' ∘ v) x)
    (hF' : A.IsHolomorphicOn F' (v '' (ball (0 : ℂ) 1 ∩ W')))
    {z : ℂ} (hzU : pt z ∈ G.target ∩ G.symm ⁻¹' G'.source) (hz : ‖z‖ < 1) :
    DifferentiableAt ℂ (fun w => value (G' (G.symm (pt w)))) z := by
  have hzB : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hz
  obtain ⟨t, ht, hti, htv⟩ := cell_spherical_inverse v F W b G hbs hbt hb hGs hG hzB
  have htW' : t ∈ W' := by
    have hx := hzU.2
    change G.symm (pt z) ∈ G'.source at hx
    rw [hti, hGs'] at hx
    change diskFold (pt t) ∈ W' at hx
    rwa [diskFold_pt (ball_subset_closedBall ht.1)] at hx
  have hx : b.symm z ∈ v '' (ball (0 : ℂ) 1 ∩ W') := ⟨t, ⟨ht.1, htW'⟩, htv⟩
  have hd := hF'.2 b hbhol z (hbt ▸ hzB) hx
  apply hd.congr_of_eventuallyEq
  filter_upwards [isOpen_ball.mem_nhds hzB] with w hw
  obtain ⟨u, hu, hui, huv⟩ := cell_spherical_inverse v F W b G hbs hbt hb hGs hG hw
  rw [hui, hG', doubledMap_pt _ (ball_subset_closedBall hu.1)]
  change F' (v u) = F' (b.symm w)
  rw [huv]

end ComplexAtlas
end CriticalFK.F01
