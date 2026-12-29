import CriticalFK.P202SideLaw
import CriticalFK.P202Small

/-! P202: the first carpet on each side of almost every wall which avoids infinity is small. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric LQGMetric
open IGBlueprint hiding Wall
open scoped ENNReal

namespace CriticalFK.P202
open S10

/-- The layer of a side, as a function of the wall and of the field. -/
def lay (s : Side) (x : Wall × PlaneField) : Layer := firstLayer ⊤ (sw s x.1, x.1.datum s, x.2)

theorem lay_eq {s : Side} {W : Wall} (hW : W.Valid) (h : PlaneField) :
    lay s (W, h) = tv (sideWindow W s) (W.datum s) (restrictField (sideWindow W s) h) := by
  unfold lay
  rw [firstLayer_of_le (U := ⊤) (p := (sw s W, W.datum s, h)) le_top]
  show twoValued (sw s W) _ _ _ (restrictField (sw s W) h) = _
  rw [sw_eq hW]

theorem measurable_lay (h1 : U6_1a) (s : Side) : Measurable (lay s) :=
  (measurable_firstLayer h1.1 ⊤).comp (((measurable_sw s).comp measurable_fst).prodMk
    (((measurable_datum s).comp measurable_fst).prodMk measurable_snd))

/-- The area of the points of `kb F` near the layer. -/
def ar (s : Side) (F : Finset (ℕ × ℕ)) (n : ℕ) (x : Wall × PlaneField) : ℝ≥0∞ :=
  volume {z : ℂ | z ∈ kb F ∧ ((lay s x).trace ∩ ball z ((2 : ℝ) ^ (-(n : ℤ)))).Nonempty}

theorem measurable_ar (h1 : U6_1a) (s : Side) (F : Finset (ℕ × ℕ)) (n : ℕ) : Measurable (ar s F n) := by
  have h2 := meas_hit_joint (Ω := Wall × PlaneField) (F := fun x => (lay s x).trace)
    (fun O hO => measurable_lay h1 s (measurable_layer_hit hO)) ((2 : ℝ) ^ (-(n : ℤ)))
  exact measurable_measure_prodMk_left ((measurable_snd (isCompact_kb F).isClosed.measurableSet).inter h2)

/-- The event of small carpets, through countably many conditions. -/
def Ev (s : Side) (α : ℝ) (x : Wall × PlaneField) : Prop :=
  ∀ F : Finset (ℕ × ℕ), kb F ⊆ points (sw s x.1) → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ar s F n x ≤ ENNReal.ofReal (1 * Real.rpow 2 (-(n : ℝ) * (α / 2)))

theorem measurableSet_ev (h1 : U6_1a) (s : Side) (α : ℝ) : MeasurableSet {x | Ev s α x} := by
  have e : {x | Ev s α x} = ⋂ F : Finset (ℕ × ℕ), ({x : Wall × PlaneField | kb F ⊆ points (sw s x.1)}ᶜ ∪
      ⋃ N : ℕ, ⋂ n : ℕ, ⋂ (_ : N ≤ n), {x | ar s F n x ≤ ENNReal.ofReal (1 * Real.rpow 2 (-(n : ℝ) * (α / 2)))}) := by
    ext x
    simp only [mem_iInter, mem_union, mem_iUnion, mem_compl_iff, mem_ofPred_eq, Ev]
    exact forall_congr' fun F => imp_iff_not_or
  rw [e]
  refine MeasurableSet.iInter fun F => MeasurableSet.union ?_ ?_
  · exact (measurable_fst (measurableSet_sub_sw s (isCompact_kb F))).compl
  · exact MeasurableSet.iUnion fun N => MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
      measurableSet_le (measurable_ar h1 s F n) measurable_const

theorem exists_small_scale {R : ℝ} (hR : 0 < R) : ∃ N : ℕ, ∀ n ≥ N, (2 : ℝ) ^ (-(n : ℤ)) ≤ R := by
  have ht : Tendsto (fun n : ℕ => ((1 : ℝ) / 2) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨N, h⟩ := eventually_atTop.1 (ht.eventually (Iic_mem_nhds hR))
  refine ⟨N, fun n hn => ?_⟩
  have := h n hn
  rwa [zpow_neg, zpow_natCast, ← inv_pow, ← one_div]

/-- The event gives a small carpet. -/
theorem small_of_ev {s : Side} {α : ℝ} (hα : 0 < α) {W : Wall} (hW : W.Valid) {h : PlaneField} (hE : Ev s α (W, h)) :
    SmallCarpet (sideWindow W s) (lay s (W, h)).trace := by
  intro K hK hKV
  obtain ⟨F, hF, hFV⟩ := exists_fb hK (sideWindow W s).isOpen hKV
  obtain ⟨N, hN⟩ := hE F (by rw [sw_eq hW]; exact hFV)
  obtain ⟨R, hR, hsub⟩ := hK.exists_cthickening_subset_open (fb F).isOpen hF
  obtain ⟨N', hN'⟩ := exists_small_scale hR
  refine ⟨1, α / 2, one_pos, half_pos hα, max N N', fun n hn => ?_⟩
  refine (measure_mono ?_).trans (hN n ((le_max_left _ _).trans hn))
  rintro z ⟨w, ⟨hw, hwK⟩, hz⟩
  refine ⟨fb_sub_kb F (hsub ?_), w, hw, by rw [mem_ball, dist_comm]; exact hz⟩
  exact mem_cthickening_of_dist_le z w R K hwK (hz.le.trans (hN' n ((le_max_right _ _).trans hn)))

/-- The event for the conditional law. -/
theorem fibre_ev (h1 : U6_1a) (s : Side) {C α : ℝ} (hC : 0 < C) (hα : 0 < α)
    (hb : ∀ {V : Window}, IsDirichletDomain V → ∀ (c : ℝ) {z : ℂ} {ρ R : ℝ}, 0 < ρ → ρ ≤ R → closedBall z R ⊆ points V →
      (gffLaw V fun _ => c) {h | ((tv V c h).trace ∩ ball z ρ).Nonempty} ≤ ENNReal.ofReal (C * (ρ / R) ^ α))
    {W : Wall} (hW : W.Valid) (hp : pole ∉ W.loop.trace) {Q : Measure PlaneField} [IsProbabilityMeasure Q]
    (hQ : Q.map (restrictField (sideWindow W s)) = gffLaw (sideWindow W s) fun _ => W.datum s) :
    ∀ᵐ h ∂Q, Ev s α (W, h) := by
  set V := sideWindow W s with hV
  have hD : IsDirichletDomain V := side_dirichlet hW hp s
  have hm : ∀ O : Set ℂ, IsOpen O → MeasurableSet {h : PlaneField | ((lay s (W, h)).trace ∩ O).Nonempty} := fun O hO =>
    (measurable_lay h1 s |>.comp measurable_prodMk_left) (measurable_layer_hit hO)
  have hbd : ∀ (z : ℂ) (δ R : ℝ), 0 < δ → δ ≤ R → closedBall z R ⊆ points V →
      Q {h | ((lay s (W, h)).trace ∩ ball z δ).Nonempty} ≤ ENNReal.ofReal (C * (δ / R) ^ α) := by
    intro z δ R hδ hR hB
    refine le_trans (le_of_eq ?_) (hb hD (W.datum s) hδ hR hB)
    have hset : MeasurableSet {h : Fld V | ((tv V (W.datum s) h).trace ∩ ball z δ).Nonempty} :=
      measurable_tv h1 hD _ (measurable_layer_hit isOpen_ball)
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

/-- **The side carpets are small**, for almost every wall which avoids infinity. -/
theorem ae_side_small (h1 : U6_1a) (hb : U6_1b) (p : Bool) (s : Side) :
    ∀ᵐ x ∂cam p, pole ∉ x.2.loop.trace → SmallCarpet (sideWindow x.2 s) (sideLayer x s).trace := by
  obtain ⟨C, α, hC, hα, hbd⟩ := first_bound h1
  refine ae_cam_of hb p fun E hE hfin => ?_
  have := jl_finite hfin
  have h2 : ∀ᵐ x ∂jl p E, pole ∈ x.1.loop.trace ∨ Ev s α x := by
    rw [← lk_joint p E]
    refine Measure.ae_compProd_of_ae_ae ((measurable_fst (P209.measurableSet_trace pole)).union (measurableSet_ev h1 s α)) ?_
    filter_upwards [side_law hb p hE hfin s] with W hW
    by_cases hp : pole ∈ W.loop.trace
    · exact ae_of_all _ fun _ => Or.inl hp
    · filter_upwards [fibre_ev h1 s hC hα hbd hW.1 hp hW.2] with h hh using Or.inr hh
  filter_upwards [ae_of_ae_map (aem_pair hb p).restrict h2, ae_restrict_of_ae (P209.ae_valid hb p)] with x hx hv hp
  have h3 := small_of_ev hα hv.1 (hx.resolve_left hp)
  rwa [lay_eq hv.1] at h3

end CriticalFK.P202
