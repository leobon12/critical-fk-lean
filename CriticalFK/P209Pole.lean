import CriticalFK.P202Loops
import CriticalFK.P202Separate
import CriticalFK.P209Half

/-! P209: a property of the field on a side which holds under the prescription holds at almost every wall;
and almost surely no wall runs through infinity. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric LQGMetric
open IGBlueprint hiding Wall
open scoped ENNReal

namespace CriticalFK.P209
open S10 P202

/-- **From the fibre to the walls.** -/
theorem side_transfer (hb : U6_1b) (p : Bool) (s : Side) {R : Set (Wall × PlaneField)} (hR : MeasurableSet R)
    (h : ∀ W : Wall, W.Valid → pole ∉ W.loop.trace → ∀ Q : Measure PlaneField, IsProbabilityMeasure Q →
      Q.map (restrictField (sideWindow W s)) = gffLaw (sideWindow W s) (fun _ => W.datum s) → ∀ᵐ k ∂Q, (W, k) ∈ R) :
    ∀ᵐ x ∂cam p, pole ∉ x.2.loop.trace → (x.2, liftAtWall x.1.1 x.2) ∈ R := by
  refine ae_cam_of hb p fun E hE hfin => ?_
  have := jl_finite hfin
  have h2 : ∀ᵐ x ∂jl p E, pole ∈ x.1.loop.trace ∨ x ∈ R := by
    rw [← lk_joint p E]
    refine Measure.ae_compProd_of_ae_ae ((measurable_fst (P209.measurableSet_trace pole)).union hR) ?_
    filter_upwards [side_law hb p hE hfin s] with W hW
    by_cases hp : pole ∈ W.loop.trace
    · exact ae_of_all _ fun _ => Or.inl hp
    · filter_upwards [h W hW.1 hp _ inferInstance hW.2] with k hk using Or.inr hk
  filter_upwards [ae_of_ae_map (aem_pair hb p).restrict h2] with x hx hp using hx.resolve_left hp

/-- The layer of a side is bounded, at every wall off infinity. -/
theorem ae_side_bounded (ha : U6_1a) (hb : U6_1b) (p : Bool) (s : Side) :
    ∀ᵐ x ∂cam p, pole ∉ x.2.loop.trace → Bornology.IsBounded (sideLayer x s).trace := by
  let N : ℕ → Set (Wall × PlaneField) := fun n => {x | ((lay s x).trace ∩ (closedBall 0 n)ᶜ).Nonempty}ᶜ
  have hN : MeasurableSet (⋃ n, N n) := MeasurableSet.iUnion fun n =>
    (measurable_lay ha s (measurable_layer_hit isClosed_closedBall.isOpen_compl)).compl
  have hiff : ∀ x, x ∈ ⋃ n, N n ↔ Bornology.IsBounded (lay s x).trace := by
    intro x
    simp only [N, mem_iUnion, mem_compl_iff, mem_ofPred_eq, not_nonempty_iff_eq_empty, ← sdiff_eq, sdiff_eq_empty]
    constructor
    · rintro ⟨n, hn⟩; exact isBounded_closedBall.subset hn
    · intro h
      obtain ⟨r, hr⟩ := h.subset_closedBall 0
      obtain ⟨n, hn⟩ := exists_nat_ge r
      exact ⟨n, hr.trans (closedBall_subset_closedBall hn)⟩
  have h1 := side_transfer hb p s hN fun W hW hp Q hQ hQs => by
    have hD := side_dirichlet hW hp s
    have h2 := ae_bounded_trace hD (pair_coupling ha hD (W.datum s))
    unfold pairLaw at h2
    have h3 := ae_of_ae_map (measurable_pair ha hD (W.datum s)).aemeasurable h2
    rw [← hQs] at h3
    have h4 := ae_of_ae_map (Lib.N2_3R.measurable_restrictField le_top).aemeasurable h3
    filter_upwards [h4] with k hk
    rw [hiff, lay_eq hW]; exact hk
  filter_upwards [h1, ae_valid hb p] with x hx hv hp
  have h2 := (hiff _).1 (hx hp)
  rwa [lay_eq hv.1] at h2

/-- **Almost surely no wall runs through infinity.** -/
theorem ae_no_pole (ha : U6_1a) (hb : U6_1b) (p : Bool) : ∀ᵐ x ∂cam p, pole ∉ x.2.loop.trace := by
  refine (P208.ae_wallCampbell_iff _ fun x => pole ∉ x.2.loop.trace).2 ?_
  have hl := (P208.ae_wallCampbell_iff _ _).1 (ae_side_bounded ha hb p .left)
  have hr := (P208.ae_wallCampbell_iff _ _).1 (ae_side_bounded ha hb p .right)
  filter_upwards [ae_fine ha hb p, hl, hr] with y hy h1 h2 W hW hpW
  obtain ⟨V, hV, hVW⟩ := hy.second W hW
  have hWv := valid_of hy.valid hW
  have hVv := valid_of hy.valid hV
  obtain ⟨s, hs⟩ := exists_side hWv (trace_connected hVv).isPreconnected (disj_of hy.valid hV hW hVW)
  obtain ⟨X, t, hX, hXs, hc⟩ := exists_neighbour hy.valid hW hV hs
  have hXv := valid_of hy.valid hX
  have hpX : pole ∉ X.loop.trace := fun h => (side_disj hWv s).le_bot ⟨hXs h, hpW⟩
  have hbd : Bornology.IsBounded (sideLayer (y, X) t).trace := by cases t; exacts [h1 X hX hpX, h2 X hX hpX]
  have hcar := hy.carpet X hX t
  have h3 := trace_sub_sideCarpet hy.valid hc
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

end CriticalFK.P209
