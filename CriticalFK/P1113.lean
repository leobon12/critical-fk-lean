import CriticalFK.P1075Plan
import CriticalFK.P202SideSmall
import CriticalFK.P202SideWindow

/-! P1113: the two-valued layer of a side is bounded, at almost every wall off infinity,
for an arbitrary preliminary witness. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric LQGMetric
open IGBlueprint hiding Wall
open scoped ENNReal

namespace CriticalFK.P1113
open S10 P1013 P202

/-- It suffices to argue over sets of walls of finite mass. -/
theorem ae_of_windows {p : Bool} {Q : Measure WallSample} (hQ : PreliminaryCoupling p Q) {R : PalmSample → Prop}
    (h : ∀ E : Set Wall, MeasurableSet E → wallCampbell Q (Prod.snd ⁻¹' E) < ∞ → ∀ᵐ x ∂wallWindow Q E, R x) :
    ∀ᵐ x ∂wallCampbell Q, R x := by
  have hs : SigmaFinite ((wallCampbell Q).map Prod.snd) := hQ.2.2.2.2.2.2.2.2.2
  have hu : ⋃ k, (Prod.snd ⁻¹' spanningSets ((wallCampbell Q).map Prod.snd) k : Set PalmSample) = univ := by
    rw [← preimage_iUnion, iUnion_spanningSets, preimage_univ]
  rw [← Measure.restrict_univ (μ := wallCampbell Q), ← hu]
  refine (ae_restrict_iUnion_iff _ _).2 fun k => h _ (measurableSet_spanningSets _ k) ?_
  rw [← Measure.map_apply measurable_snd (measurableSet_spanningSets _ k)]
  exact measure_spanningSets_lt_top _ k

/-- One side of the conditional product law. -/
theorem side_of_pair {W : Wall} (hW : W.Valid) (hp : pole ∉ W.loop.trace) {μ : Measure PlaneField}
    (h : μ.map (fun h => (restrictField (sideWindow W .left) h, restrictField (sideWindow W .right) h)) =
      (gffLaw (sideWindow W .left) (fun _ => W.datum .left)).prod
        (gffLaw (sideWindow W .right) (fun _ => W.datum .right))) (s : Side) :
    μ.map (restrictField (sideWindow W s)) = gffLaw (sideWindow W s) (fun _ => W.datum s) := by
  have hr (t : Side) : Measurable (restrictField (sideWindow W t) : PlaneField → _) :=
    Lib.N2_3R.measurable_restrictField le_top
  have := prob_gff (side_dirichlet hW hp .left) (W.datum .left)
  have := prob_gff (side_dirichlet hW hp .right) (W.datum .right)
  cases s
  · have h1 := congrArg (Measure.map Prod.fst) h
    rw [Measure.map_map measurable_fst ((hr .left).prodMk (hr .right)), Measure.map_fst_prod, measure_univ,
      one_smul] at h1
    exact h1
  · have h1 := congrArg (Measure.map Prod.snd) h
    rw [Measure.map_map measurable_snd ((hr .left).prodMk (hr .right)), Measure.map_snd_prod, measure_univ,
      one_smul] at h1
    exact h1

/-- **From the fibre to the walls**, for any preliminary witness. -/
theorem side_transfer {p : Bool} {Q : Measure WallSample} (hQ : PreliminaryCoupling p Q)
    {L : PalmSample → PlaneField} (hm : Measurable L)
    (he : ∀ᵐ x ∂wallCampbell Q, L x = liftAtWall x.1.1 x.2) (hK : P1075.SideKernels Q L) (s : Side)
    {R : Set (Wall × PlaneField)} (hR : MeasurableSet R)
    (h : ∀ W : Wall, W.Valid → pole ∉ W.loop.trace → ∀ μ : Measure PlaneField, IsProbabilityMeasure μ →
      μ.map (restrictField (sideWindow W s)) = gffLaw (sideWindow W s) (fun _ => W.datum s) → ∀ᵐ k ∂μ, (W, k) ∈ R) :
    ∀ᵐ x ∂wallCampbell Q, pole ∉ x.2.loop.trace → (x.2, liftAtWall x.1.1 x.2) ∈ R := by
  refine ae_of_windows hQ fun E hE hfin => ?_
  obtain ⟨K, hKm, hj, hK⟩ := hK E hE hfin
  have : IsFiniteMeasure (wallWindow Q E) := ⟨by
    change (wallCampbell Q).restrict (Prod.snd ⁻¹' E) univ < ∞
    rwa [Measure.restrict_apply_univ]⟩
  have h2 : ∀ᵐ x ∂(wallWindow Q E).map (fun x => (x.2, L x)), pole ∈ x.1.loop.trace ∨ x ∈ R := by
    rw [← hj]
    refine Measure.ae_compProd_of_ae_ae ((measurable_fst (P209.measurableSet_trace pole)).union hR) ?_
    filter_upwards [hK] with W hW
    by_cases hp : pole ∈ W.loop.trace
    · exact ae_of_all _ fun _ => Or.inl hp
    · filter_upwards [h W hW.1 hp _ inferInstance (side_of_pair hW.1 hp hW.2 s)] with k hk using Or.inr hk
  have he' : ∀ᵐ x ∂wallWindow Q E, L x = liftAtWall x.1.1 x.2 := ae_restrict_of_ae he
  filter_upwards [ae_of_ae_map (measurable_snd.prodMk hm).aemeasurable h2, he'] with x hx hxe hp
  rw [← hxe]
  exact hx.resolve_left hp

/-- **P1075.Gap2.** The layer of a side is bounded, at almost every wall off infinity. -/
theorem Gap2_of : P1075.Gap2 := by
  intro ha p Q hQ L hm he hK s
  let N : ℕ → Set (Wall × PlaneField) := fun n => {x | ((lay s x).trace ∩ (closedBall 0 n)ᶜ).Nonempty}ᶜ
  have hlay : Measurable (lay s) := (measurable_firstLayer ha.1 ⊤).comp
    (((measurable_sw s).comp measurable_fst).prodMk (((measurable_datum s).comp measurable_fst).prodMk measurable_snd))
  have hN : MeasurableSet (⋃ n, N n) := MeasurableSet.iUnion fun n =>
    (hlay (measurable_layer_hit isClosed_closedBall.isOpen_compl)).compl
  have hiff : ∀ x, x ∈ ⋃ n, N n ↔ Bornology.IsBounded (lay s x).trace := by
    intro x
    simp only [N, mem_iUnion, mem_compl_iff, mem_ofPred_eq, not_nonempty_iff_eq_empty, ← sdiff_eq, sdiff_eq_empty]
    constructor
    · rintro ⟨n, hn⟩; exact isBounded_closedBall.subset hn
    · intro h
      obtain ⟨r, hr⟩ := h.subset_closedBall 0
      obtain ⟨n, hn⟩ := exists_nat_ge r
      exact ⟨n, hr.trans (closedBall_subset_closedBall hn)⟩
  have h1 := side_transfer hQ hm he hK s hN fun W hW hp μ hμ hμs => by
    have hD := side_dirichlet hW hp s
    have hg := heightGap_pos'
    have hT := (ha.2.1 _ hD (W.datum s) (2 * heightGap) (2 * heightGap) (by linarith) (by linarith) (by linarith)).1
    have h2 := ae_bounded_trace hD hT.2
    have h3 := ae_of_ae_map (measurable_id.prodMk hT.1).aemeasurable h2
    rw [← hμs] at h3
    have h4 := ae_of_ae_map (Lib.N2_3R.measurable_restrictField le_top).aemeasurable h3
    filter_upwards [h4] with k hk
    rw [hiff, lay_eq hW]; exact hk
  filter_upwards [h1, ae_counted_valid hQ] with x hx hv hp
  have h2 := (hiff _).1 (hx hp)
  rwa [lay_eq hv] at h2

end CriticalFK.P1113

#print axioms CriticalFK.P1113.Gap2_of
