import CriticalFK.P204LayerEstimate

/-! Transfer of P202's small-carpet event using the closed two-valued family.
The geometric and area-estimate lemmas are reused from P202 unchanged. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric LQGMetric
open IGBlueprint hiding Wall
open scoped ENNReal
namespace CriticalFK.P204
open S10 P202

theorem measurable_lay (s : Side) : Measurable (lay s) :=
  (measurable_firstLayer P201.U6_1a_new.1 ⊤).comp (((measurable_sw s).comp measurable_fst).prodMk
    (((measurable_datum s).comp measurable_fst).prodMk measurable_snd))

theorem measurable_ar (s : Side) (F : Finset (ℕ × ℕ)) (n : ℕ) : Measurable (ar s F n) := by
  have h2 := meas_hit_joint (Ω := Wall × PlaneField) (F := fun x => (lay s x).trace)
    (fun O hO => measurable_lay s (measurable_layer_hit hO)) ((2 : ℝ) ^ (-(n : ℤ)))
  exact measurable_measure_prodMk_left ((measurable_snd (isCompact_kb F).isClosed.measurableSet).inter h2)

theorem measurableSet_ev (s : Side) (α : ℝ) : MeasurableSet {x | Ev s α x} := by
  have e : {x | Ev s α x} = ⋂ F : Finset (ℕ × ℕ), ({x : Wall × PlaneField | kb F ⊆ points (sw s x.1)}ᶜ ∪
      ⋃ N : ℕ, ⋂ n : ℕ, ⋂ (_ : N ≤ n), {x | ar s F n x ≤ ENNReal.ofReal (1 * Real.rpow 2 (-(n : ℝ) * (α / 2)))}) := by
    ext x
    simp only [mem_iInter, mem_union, mem_iUnion, mem_compl_iff, mem_ofPred_eq, Ev]
    exact forall_congr' fun F => imp_iff_not_or
  rw [e]
  refine MeasurableSet.iInter fun F => MeasurableSet.union ?_ ?_
  · exact (measurable_fst (measurableSet_sub_sw s (isCompact_kb F))).compl
  · exact MeasurableSet.iUnion fun N => MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
      measurableSet_le (measurable_ar s F n) measurable_const

theorem fibre_ev (s : Side) {C α : ℝ} (hC : 0 < C) (hα : 0 < α)
    (hb : ∀ {V : Window}, IsDirichletDomain V → ∀ (c : ℝ) {z : ℂ} {ρ R : ℝ}, 0 < ρ → ρ ≤ R → closedBall z R ⊆ points V →
      (gffLaw V fun _ => c) {h | ((tv V c h).trace ∩ ball z ρ).Nonempty} ≤ ENNReal.ofReal (C * (ρ / R) ^ α))
    {W : Wall} (hW : W.Valid) (hp : pole ∉ W.loop.trace) {Q : Measure PlaneField} [IsProbabilityMeasure Q]
    (hQ : Q.map (restrictField (sideWindow W s)) = gffLaw (sideWindow W s) fun _ => W.datum s) :
    ∀ᵐ h ∂Q, Ev s α (W, h) := by
  set V := sideWindow W s with hV
  have hD : IsDirichletDomain V := side_dirichlet hW hp s
  have hm : ∀ O : Set ℂ, IsOpen O → MeasurableSet {h : PlaneField | ((lay s (W, h)).trace ∩ O).Nonempty} := fun O hO =>
    (measurable_lay s |>.comp measurable_prodMk_left) (measurable_layer_hit hO)
  have hbd : ∀ (z : ℂ) (δ R : ℝ), 0 < δ → δ ≤ R → closedBall z R ⊆ points V →
      Q {h | ((lay s (W, h)).trace ∩ ball z δ).Nonempty} ≤ ENNReal.ofReal (C * (δ / R) ^ α) := by
    intro z δ R hδ hR hB
    refine le_trans (le_of_eq ?_) (hb hD (W.datum s) hδ hR hB)
    have hset : MeasurableSet {h : Fld V | ((tv V (W.datum s) h).trace ∩ ball z δ).Nonempty} :=
      (closed_tv_map hD _).1 (measurable_layer_hit isOpen_ball)
    rw [← hQ, Measure.map_apply (Lib.N2_3R.measurable_restrictField le_top) hset]
    refine congrArg Q (Set.ext fun h => ?_)
    show ((lay s (W, h)).trace ∩ ball z δ).Nonempty ↔ ((tv V (W.datum s) (restrictField V h)).trace ∩ ball z δ).Nonempty
    rw [lay_eq hW]
  refine ae_all_iff.2 fun F => ?_
  by_cases hF : kb F ⊆ points (sw s W)
  swap
  · exact ae_of_all _ fun h h' => absurd h' hF
  have hF' := hF
  rw [sw_eq hW] at hF'
  obtain ⟨R, hR, hsub⟩ := (isCompact_kb F).exists_cthickening_subset_open V.isOpen hF'
  obtain ⟨N', hN'⟩ := exists_small_scale hR
  filter_upwards [small_one hm hC hα hbd (isCompact_kb F).cthickening hsub] with h ⟨N, hN⟩ _
  refine ⟨max N N', fun n hn => (measure_mono ?_).trans (hN n ((le_max_left _ _).trans hn))⟩
  rintro z ⟨hz, w, hw, hwz⟩
  rw [mem_ball] at hwz
  exact ⟨w, ⟨hw, mem_cthickening_of_dist_le w z R _ hz (hwz.le.trans (hN' n ((le_max_right _ _).trans hn)))⟩,
    by rw [dist_comm]; exact hwz⟩

theorem ae_side_small (hb : U6_1b) (p : Bool) (s : Side) :
    ∀ᵐ x ∂cam p, pole ∉ x.2.loop.trace → SmallCarpet (sideWindow x.2 s) (sideLayer x s).trace := by
  obtain ⟨C, α, hC, hα, hbd⟩ := first_bound
  refine ae_cam_of hb p fun E hE hfin => ?_
  have := jl_finite hfin
  have h2 : ∀ᵐ x ∂jl p E, pole ∈ x.1.loop.trace ∨ Ev s α x := by
    rw [← lk_joint p E]
    refine Measure.ae_compProd_of_ae_ae ((measurable_fst (P209.measurableSet_trace pole)).union (measurableSet_ev s α)) ?_
    filter_upwards [side_law hb p hE hfin s] with W hW
    by_cases hp : pole ∈ W.loop.trace
    · exact ae_of_all _ fun _ => Or.inl hp
    · filter_upwards [fibre_ev s hC hα hbd hW.1 hp hW.2] with h hh using Or.inr hh
  filter_upwards [ae_of_ae_map (aem_pair hb p).restrict h2, ae_restrict_of_ae (P209.ae_valid hb p)] with x hx hv hp
  have h3 := small_of_ev hα hv.1 (hx.resolve_left hp)
  rwa [lay_eq hv.1] at h3

/-- The loop regularity input, without the superseded U6_1a package. -/
theorem loopRegularity_of (hb : U6_1b) : U6_1c_loops := by
  intro p
  have hc := (P208.ae_wallCampbell_iff _ _).1 (hb p).1.2.2.2.2.2.2.2.2.1
  have hl := (P208.ae_wallCampbell_iff _ _).1 (ae_side_small hb p .left)
  have hr := (P208.ae_wallCampbell_iff _ _).1 (ae_side_small hb p .right)
  have h2 := (P208.ae_wallCampbell_iff _ _).1 (ae_second hb p)
  have hf : ∀ᵐ y ∂preliminaryLaw p, Fine p y := by
    filter_upwards [(hb p).1.2.2.1, hc, hl, hr, h2] with y a b c d e
    exact ⟨a.1, b, fun W hW hp s => by cases s; exacts [c W hW hp, d W hW hp],
      fun W hW => (e W hW).2⟩
  exact (ae_wall_regular hb p).and <|
    (P208.ae_wallCampbell_iff _ fun x => SmallCarpet ⊤ (pt ⁻¹' x.2.loop.trace)).2 <|
      hf.mono fun _ hy _ hW => hy.loop hW

end CriticalFK.P204
