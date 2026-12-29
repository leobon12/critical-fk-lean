import CriticalFK.P209Pole
import CriticalFK.P201Core

/-! P644: copies of lemmas of `P202Layers`, `P209Pole` with the first two clauses of U6.1a only (`P201.TV`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric LQGMetric
open IGBlueprint hiding Wall
open scoped ENNReal Classical

namespace CriticalFK.P644
open S10 P202 P209

theorem tv_map (h1 : P201.TV) {V : Window} (hV : IsDirichletDomain V) (c : ℝ) :
    TwoValuedMap V c (2 * heightGap) (2 * heightGap) (tv V c) := by
  have h := heightGap_pos'
  exact h1.1.1 V hV c _ _ (by linarith) (by linarith) (by linarith)

theorem pair_coupling (h1 : P201.TV) {V : Window} (hV : IsDirichletDomain V) (c : ℝ) :
    TwoValuedCoupling V c (2 * heightGap) (2 * heightGap) (pairLaw V c) := (tv_map h1 hV c).2

section
variable (h1 : P201.TV) {V : Window} (hV : IsDirichletDomain V) (c : ℝ)
include h1 hV

theorem measurable_tv : Measurable (tv V c) := (tv_map h1 hV c).1

theorem measurable_pair : Measurable fun h : Fld V => (h, tv V c h) := measurable_id.prodMk (measurable_tv h1 hV c)

theorem ae_good [IsProbabilityMeasure (pairLaw V c)] :
    ∀ᵐ x ∂pairLaw V c, Good V c (fibre V (pairLaw V c) x.2) x.2 := by
  have hP := pair_coupling h1 hV c
  filter_upwards [hP.2.2.1, ae_bounded_trace hV hP, fibre_cell (admissible_of_dirichlet hV) hP] with x hx hb hf
  exact ⟨hx.1.2.1, fun i hi => dirichlet_cell hV hx.2.2.1 hb hi, hf⟩

theorem joint_apply [IsProbabilityMeasure (pairLaw V c)] {E : Set (Layer × Fld V)} (hE : MeasurableSet E) :
    (gffLaw V fun _ => c) {h | (tv V c h, h) ∈ E} =
      ∫⁻ x, fibre V (pairLaw V c) x.2 (Prod.mk x.2 ⁻¹' E) ∂pairLaw V c := by
  have hm := measurable_pair h1 hV c
  have e1 : (gffLaw V fun _ => c) {h | (tv V c h, h) ∈ E} = ((pairLaw V c).map Prod.swap) E := by
    rw [Measure.map_apply measurable_swap hE, pairLaw, Measure.map_apply hm (measurable_swap hE)]
    rfl
  rw [e1, ← fibre_joint, Measure.compProd_apply hE,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hE) measurable_snd]

theorem prob_pair : IsProbabilityMeasure (pairLaw V c) := (pair_coupling h1 hV c).1
end

theorem measurable_lay (h1 : P201.TV) (s : Side) : Measurable (lay s) :=
  (measurable_firstLayer h1.1 ⊤).comp (((measurable_sw s).comp measurable_fst).prodMk
    (((measurable_datum s).comp measurable_fst).prodMk measurable_snd))

/-- What is needed from one sample. -/
structure Basic (p : Bool) (y : WallSample) : Prop where
  valid : ValidSystem p y.2
  carpet : ∀ W, Occurs y.2 W → ∀ s, pt '' (sideLayer (y, W) s).trace = sideCarpet y.2 W s \ {pole}
  second : ∀ W, Occurs y.2 W → ∃ V, Occurs y.2 V ∧ V.loop ≠ W.loop

theorem ae_basic (hb : U6_1b) (p : Bool) : ∀ᵐ y ∂preliminaryLaw p, Basic p y := by
  have hc := (P208.ae_wallCampbell_iff _ _).1 (hb p).1.2.2.2.2.2.2.2.2.1
  have h2 := (P208.ae_wallCampbell_iff _ _).1 (ae_second hb p)
  filter_upwards [(hb p).1.2.2.1, hc, h2] with y a b e
  exact ⟨a.1, b, fun W hW => (e W hW).2⟩

/-- The layer of a side is bounded, at every wall off infinity. -/
theorem ae_side_bounded (ha : P201.TV) (hb : U6_1b) (p : Bool) (s : Side) :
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
theorem ae_no_pole (ha : P201.TV) (hb : U6_1b) (p : Bool) : ∀ᵐ x ∂cam p, pole ∉ x.2.loop.trace := by
  refine (P208.ae_wallCampbell_iff _ fun x => pole ∉ x.2.loop.trace).2 ?_
  have hl := (P208.ae_wallCampbell_iff _ _).1 (ae_side_bounded ha hb p .left)
  have hr := (P208.ae_wallCampbell_iff _ _).1 (ae_side_bounded ha hb p .right)
  filter_upwards [ae_basic hb p, hl, hr] with y hy h1 h2 W hW hpW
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

end CriticalFK.P644
