import CriticalFK.P1075Defs
import CriticalFK.P202Separate
import CriticalFK.P202Loops

noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology Metric LQGMetric
open IGBlueprint hiding Wall
open scoped ENNReal Classical
namespace CriticalFK.P1075
open S10 P1013 P202 P209

/-- Only a wall through the pole needs a second wall for this argument. -/
def PoleHasNeighbour (Q : Measure WallSample) : Prop :=
  ∀ᵐ y ∂Q, ∀ W, Occurs y.2 W → pole ∈ W.loop.trace →
    ∃ V, Occurs y.2 V ∧ V.loop ≠ W.loop

/-- A neighbouring side carpet cannot contain a loop running to infinity
when that carpet has a bounded planar trace. -/
theorem no_pole_of_neighbour {p : Bool} {Q : Measure WallSample}
    (hQ : PreliminaryCoupling p Q) (hsecond : PoleHasNeighbour Q)
    (hbounded : ∀ s, ∀ᵐ x ∂wallCampbell Q, pole ∉ x.2.loop.trace →
      Bornology.IsBounded (sideLayer x s).trace) :
    ∀ᵐ x ∂wallCampbell Q, pole ∉ x.2.loop.trace := by
  refine P1013.ae_wallCampbell_iff.2 ?_
  have hl := P1013.ae_wallCampbell_iff.1 (hbounded .left)
  have hr := P1013.ae_wallCampbell_iff.1 (hbounded .right)
  have hc := P1013.ae_wallCampbell_iff.1 hQ.2.2.2.2.2.2.2.2.1
  filter_upwards [hQ.2.2.1, hc, hsecond, hl, hr] with y hv hcar hsec h1 h2 W hW hpW
  have hS := hv.1
  obtain ⟨V, hV, hVW⟩ := hsec W hW hpW
  have hWv := valid_of hS hW
  have hVv := valid_of hS hV
  obtain ⟨s, hs⟩ := exists_side hWv (trace_connected hVv).isPreconnected (disj_of hS hV hW hVW)
  obtain ⟨X, t, hX, hXs, hc⟩ := exists_neighbour hS hW hV hs
  have hXv := valid_of hS hX
  have hpX : pole ∉ X.loop.trace := fun h => (side_disj hWv s).le_bot ⟨hXs h, hpW⟩
  have hbd : Bornology.IsBounded (sideLayer (y, X) t).trace := by cases t; exacts [h1 X hX hpX, h2 X hX hpX]
  have hcar := hcar X hX t
  have h3 := trace_sub_sideCarpet hS hc
  -- the loop off infinity lies in a compact part of the plane
  obtain ⟨r, hr⟩ := hbd.subset_closedBall 0
  have hK : IsClosed (pt '' closedBall (0 : ℂ) r) := ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed
  have hsub : W.loop.trace \ {pole} ⊆ pt '' closedBall (0 : ℂ) r := by
    rintro x ⟨hx, hxp⟩
    have h4 : x ∈ pt '' (sideLayer (y, X) t).trace := by rw [hcar]; exact ⟨h3 hx, hxp⟩
    exact image_mono hr h4
  -- infinity would be isolated on the loop
  have hpO : pole ∉ pt '' closedBall (0 : ℂ) r := by rintro ⟨z, -, hz⟩; exact OnePoint.coe_ne_infty z hz
  have h5 := isPreconnected_iff_subset_of_disjoint_closed.1 (trace_connected hWv).isPreconnected {pole} _
    isClosed_singleton hK (fun x hx => by
      by_cases h : x = pole
      · exact Or.inl h
      · exact Or.inr (hsub ⟨hx, h⟩)) (by
      rw [eq_empty_iff_forall_notMem]
      rintro x ⟨-, h, h'⟩
      rw [mem_singleton_iff] at h
      exact hpO (h ▸ h'))
  rcases h5 with h5 | h5
  · exact (simple_trace_nontrivial hWv.1).not_subset_singleton h5
  · exact hpO (h5 hpW)


#print axioms no_pole_of_neighbour
end CriticalFK.P1075
