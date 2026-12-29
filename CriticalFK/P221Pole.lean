import CriticalFK.P209Pole
import CriticalFK.P201Loops

/-! Pole avoidance uses only the preliminary Palm prescription. The Gaussian
family input is the proved replacement, not the retired S10.U6_1a. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P221
open S10 P202 P209

theorem measurable_side_layer (s : Side) : Measurable (P202.lay s) :=
  (measurable_firstLayer P201.U6_1a_new.1 ⊤).comp
    (((measurable_sw s).comp measurable_fst).prodMk
      (((measurable_datum s).comp measurable_fst).prodMk measurable_snd))

theorem side_layer_bounded_of (hb : U6_1b) (p : Bool) (s : Side) :
    ∀ᵐ x ∂wallCampbell (preliminaryLaw p), pole ∉ x.2.loop.trace →
      Bornology.IsBounded (sideLayer x s).trace := by
  let N : ℕ → Set (S10.Wall × PlaneField) := fun n =>
    {x | ((P202.lay s x).trace ∩ (closedBall 0 n)ᶜ).Nonempty}ᶜ
  have hN : MeasurableSet (⋃ n, N n) := MeasurableSet.iUnion fun n =>
    (measurable_side_layer s (measurable_layer_hit isClosed_closedBall.isOpen_compl)).compl
  have hiff : ∀ x, x ∈ ⋃ n, N n ↔ Bornology.IsBounded (P202.lay s x).trace := by
    intro x
    simp only [N, mem_iUnion, mem_compl_iff, mem_ofPred_eq,
      not_nonempty_iff_eq_empty, ← sdiff_eq, sdiff_eq_empty]
    constructor
    · rintro ⟨n, hn⟩; exact isBounded_closedBall.subset hn
    · intro h
      obtain ⟨r, hr⟩ := h.subset_closedBall 0
      obtain ⟨n, hn⟩ := exists_nat_ge r
      exact ⟨n, hr.trans (closedBall_subset_closedBall hn)⟩
  have h1 := side_transfer hb p s hN fun W hW hp Q _ hQs => by
    have hD := side_dirichlet hW hp s
    have hg := heightGap_pos
    have hF := P201.U6_1a_new.1.1 (sideWindow W s) hD (W.datum s)
      (2 * heightGap) (2 * heightGap) (by linarith) (by linarith) (by linarith)
    have h2 := ae_bounded_trace hD hF.2
    have h3 := ae_of_ae_map (measurable_id.prodMk hF.1).aemeasurable h2
    rw [← hQs] at h3
    have h4 := ae_of_ae_map (Lib.N2_3R.measurable_restrictField le_top).aemeasurable h3
    filter_upwards [h4] with k hk
    rw [hiff, P202.lay_eq hW]; exact hk
  filter_upwards [h1, ae_valid hb p] with x hx hv hp
  have h2 := (hiff _).1 (hx hp)
  rwa [P202.lay_eq hv.1] at h2

theorem walls_avoid_pole_of (hb : U6_1b) (p : Bool) :
    ∀ᵐ x ∂wallCampbell (preliminaryLaw p), pole ∉ x.2.loop.trace := by
  refine (P208.ae_wallCampbell_iff _ fun x => pole ∉ x.2.loop.trace).2 ?_
  have hl := (P208.ae_wallCampbell_iff _ _).1 (side_layer_bounded_of hb p .left)
  have hr := (P208.ae_wallCampbell_iff _ _).1 (side_layer_bounded_of hb p .right)
  have hc := (P208.ae_wallCampbell_iff _ _).1 (hb p).1.2.2.2.2.2.2.2.2.1
  have hsec := (P208.ae_wallCampbell_iff _ _).1 (ae_second hb p)
  filter_upwards [(hb p).1.2.2.1, hc, hsec, hl, hr]
    with y hv hcar hsecond h1 h2 W hW hpW
  obtain ⟨V, hV, hVW⟩ := (hsecond W hW).2
  have hWv := valid_of hv.1 hW
  have hVv := valid_of hv.1 hV
  obtain ⟨s, hs⟩ := exists_side hWv (trace_connected hVv).isPreconnected
    (disj_of hv.1 hV hW hVW)
  obtain ⟨X, t, hX, hXs, hc⟩ := exists_neighbour hv.1 hW hV hs
  have hpX : pole ∉ X.loop.trace := fun h => (side_disj hWv s).le_bot ⟨hXs h, hpW⟩
  have hbd : Bornology.IsBounded (sideLayer (y, X) t).trace := by
    cases t; exacts [h1 X hX hpX, h2 X hX hpX]
  have h3 := trace_sub_sideCarpet hv.1 hc
  obtain ⟨r, hr⟩ := hbd.subset_closedBall 0
  have hK : IsClosed (pt '' closedBall (0 : ℂ) r) :=
    ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed
  have hsub : W.loop.trace \ {pole} ⊆ pt '' closedBall (0 : ℂ) r := by
    rintro x ⟨hx, hxp⟩
    have h4 : x ∈ pt '' (sideLayer (y, X) t).trace := by
      rw [hcar X hX t]; exact ⟨h3 hx, hxp⟩
    exact image_mono hr h4
  have hpO : pole ∉ pt '' closedBall (0 : ℂ) r := by
    rintro ⟨z, _, hz⟩; exact OnePoint.coe_ne_infty z hz
  have h5 := isPreconnected_iff_subset_of_disjoint_closed.1
    (trace_connected hWv).isPreconnected {pole} _ isClosed_singleton hK
    (fun x hx => by
      by_cases h : x = pole
      · exact Or.inl h
      · exact Or.inr (hsub ⟨hx, h⟩)) (by
        rw [eq_empty_iff_forall_notMem]
        rintro x ⟨_, h, h'⟩
        rw [mem_singleton_iff] at h
        exact hpO (h ▸ h'))
  rcases h5 with h5 | h5
  · exact (simple_trace_nontrivial hWv.1).not_subset_singleton h5
  · exact hpO (h5 hpW)

end CriticalFK.P221
