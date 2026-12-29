import CriticalFK.P1091
import CriticalFK.P204LoopRegularity

/-! P1305: every loop of a preliminary witness with the full Gibbs hierarchy is small, without the
disk clause of U6.1c: only the first layer of the side is needed, and `P204.first_bound` is closed. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric LQGMetric
open IGBlueprint hiding Wall
open scoped ENNReal

namespace CriticalFK.P1305
open S10 P202 P801 P1013 P1091

/-- The first layer of a Dirichlet domain is small. -/
theorem ae_first_small {V : Window} (hV : IsDirichletDomain V) (c : ℝ) :
    ∀ᵐ h ∂gffLaw V (fun _ => c), SmallCarpet V (tv V c h).trace := by
  have : IsProbabilityMeasure (gffLaw V fun _ => c) := prob_gff hV c
  obtain ⟨C, β, hC, hβ, hb⟩ := P204.first_bound
  exact small_of_hits (F := fun h => (tv V c h).trace)
    (fun O hO => (P204.closed_tv_map hV c).1 (measurable_layer_hit hO)) hC hβ
    fun z δ R hδ hR hB => hb hV c hδ hR hB

theorem ae_side_small (h1 : S43.U6_1a) {p : Bool} {Q : Measure WallSample}
    (hQ : PreliminaryCoupling p Q) {L : PalmSample → PlaneField} (hm : Measurable L)
    (he : ∀ᵐ x ∂wallCampbell Q, L x = liftAtWall x.1.1 x.2) (s : Side) :
    ∀ᵐ x ∂wallCampbell Q, pole ∉ x.2.loop.trace →
      SmallCarpet (sideWindow x.2 s) (sideLayer x s).trace := by
  have h2 := side_transfer hQ hm he s (measurableSet_ev h1 s) fun W hW hp μ _ hμ => by
    have h3 := ae_first_small (side_dirichlet hW hp s) (W.datum s)
    rw [← hμ] at h3
    filter_upwards [ae_of_ae_map (Lib.N2_3R.measurable_restrictField le_top).aemeasurable h3] with k hk
    refine ev_of_small hW ?_
    rw [lay_eq hW]
    exact hk
  filter_upwards [h2, ae_counted_valid hQ] with x hx hv hp
  have h3 := small_of_ev hv (hx hp)
  rwa [lay_eq hv] at h3

/-- `P1091.Gap3_of` with one premise less. -/
theorem small_loops (hF : S43.U6_1a) {p : Bool} {Q : Measure WallSample}
    (hQ : PreliminaryCoupling p Q) (hG : FullSphereGibbs Q) :
    ∀ᵐ x ∂Q, ∀ W, Occurs x.2 W → SmallCarpet ⊤ (pt ⁻¹' W.loop.trace) := by
  obtain ⟨hH, L, hm, he, -⟩ := hG
  have hc := (P208.ae_wallCampbell_iff Q _).1 hQ.2.2.2.2.2.2.2.2.1
  have hl := (P208.ae_wallCampbell_iff Q _).1 (ae_side_small hF hQ hm he .left)
  have hr := (P208.ae_wallCampbell_iff Q _).1 (ae_side_small hF hQ hm he .right)
  filter_upwards [hQ.2.2.1, hc, hl, hr, hH] with y hv hc hl hr hh
  obtain ⟨h, -, hh⟩ := hh
  intro W hW
  have hS := hv.1
  have hWv := valid_of hS hW
  obtain ⟨s, hs⟩ : ∃ s, pole ∉ W.side s := by
    by_contra hn
    push Not at hn
    exact (P209.wall_sides hWv).disj.le_bot ⟨hn .left, hn .right⟩
  obtain ⟨V, hV, hVs⟩ := exists_inside hS hh hW s
  obtain ⟨X, t, hX, hXs, hd⟩ := exists_neighbour hS hW hV hVs
  have hXp : pole ∉ X.loop.trace := fun hp => hs (hXs hp)
  refine small_of_neighbour (x := (y, X)) (t := t) (valid_of hS hX) (P209.isClosed_trace _) hd.2.1
    (trace_sub_sideCarpet hS hd) (hc X hX t) ?_
  cases t with
  | left => exact hl X hX hXp
  | right => exact hr X hX hXp

end CriticalFK.P1305
