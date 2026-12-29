import CriticalFK.P615Plane
import CriticalFK.P612DiskMatch
import CriticalFK.P613NestedGeometry

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory IGBlueprint MoT
open scoped Classical
namespace CriticalFK.P1104
open S49 ST3 InteractingSLE.WangWu

/-- A connected complement cannot contain a point enclosed by a loop
whose trace lies in the compact set. -/
theorem interior_subset_compact {L : Loop} (hs : L.IsSimple)
    (hp : pole ∉ L.trace) {K : Set ℂ} (hc : IsCompact K)
    (hconn : IsPreconnected Kᶜ) (hsub : flat L.trace ⊆ K) :
    flat (loopInterior L) ⊆ K := by
  rw [P613.flat_inner_eq hs hp]
  have hout : Kᶜ ⊆ jordanOut (flat L.trace) :=
    InteractingSLE.Foundations.ThetaCurve.subset_jordanOut_of_not_isBounded
      hconn (fun z hz h => hz (hsub h)) (by
        intro hb
        have h := hc.isBounded.union hb
        rw [union_compl_self] at h
        exact NormedSpace.unbounded_univ ℂ ℂ h)
  intro z hz
  by_contra hn
  exact (hout hn).2 hz.2

/-- A spherical embedding of the closed half-plane into the closed root
 disk contains every point enclosed by a loop in its image. -/
theorem marked_in_chart {F : SphereMap}
    (hc : ContinuousOn F (closure half)) (hi : InjOn F (closure half))
    (hm : MapsTo F (closure half) (closure disc))
    {L : Loop} (hs : L.IsSimple) (h0 : S08.surroundsZero L)
    (hsub : L.trace ⊆ F '' closure half) : pt 0 ∈ F '' closure half := by
  have hI : Complex.I ∈ H := by change 0 < Complex.I.im; simp
  let Hc := P612.rootChart Complex.I hI
  let E : SphereMap := F ∘ Hc
  have hH : Hc '' (pt '' closedBall (0 : ℂ) 1) = closure half := by
    rw [← Lib.N77_2Fin.closure_disc_eq]
    exact P612.rootChart_closed hI
  have hHm : MapsTo Hc (pt '' closedBall (0 : ℂ) 1) (closure half) :=
    image_subset_iff.1 hH.le
  have hEm : MapsTo E (pt '' closedBall (0 : ℂ) 1)
      (pt '' closedBall (0 : ℂ) 1) := by
    intro z hz
    rw [← Lib.N77_2Fin.closure_disc_eq]
    exact hm (hHm hz)
  have hEc : ContinuousOn E (pt '' closedBall (0 : ℂ) 1) :=
    hc.comp Hc.continuous.continuousOn hHm
  have he (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1) :
      pt (localCoord E z) = E (pt z) := by
    obtain ⟨w, -, hw⟩ := hEm (mem_image_of_mem pt hz)
    change pt (value (E (pt z))) = E (pt z)
    rw [← hw]
    rfl
  have hpc := P612.plane_cont_of_sphere hEm hEc
  have hpi : InjOn (localCoord E) (closedBall (0 : ℂ) 1) := by
    intro z hz w hw heq
    apply OnePoint.coe_injective
    apply Hc.injective
    apply hi (hHm (mem_image_of_mem pt hz)) (hHm (mem_image_of_mem pt hw))
    change E (pt z) = E (pt w)
    rw [← he z hz, ← he w hw, heq]
  have himage : F '' closure half =
      pt '' (localCoord E '' closedBall (0 : ℂ) 1) := by
    rw [← hH, ← image_comp]
    change E '' (pt '' closedBall (0 : ℂ) 1) = _
    rw [← image_comp, ← image_comp]
    exact image_congr fun z hz => (he z hz).symm
  have hp : pole ∉ L.trace := fun hz =>
    OnePoint.infty_notMem_image_coe (himage ▸ hsub hz)
  have hflat : flat L.trace ⊆ localCoord E '' closedBall (0 : ℂ) 1 := by
    intro z hz
    obtain ⟨w, hw, heq⟩ := himage ▸ hsub hz
    exact OnePoint.coe_injective heq ▸ hw
  have h := interior_subset_compact hs hp
    ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hpc)
    (P615.cell_compl hpc hpi).1 hflat h0
  rw [himage]
  exact mem_image_of_mem pt h

end CriticalFK.P1104
#print axioms CriticalFK.P1104.marked_in_chart
