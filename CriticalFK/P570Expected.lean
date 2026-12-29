import CriticalFK.P570Lower

/-! (9.10), p.168, on the actual maps: the expectation. The constant is β/(32 K₀), fixed before the tolerance. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P570
open I01

/-- A lower bound on a set of good samples, up to events of vanishing probability. -/
theorem expected_lower {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] {E E' : Set X}
    (hEm : MeasurableSet E') (hE' : 0 < μ E') (hhalf : μ E / 2 ≤ μ E') (Bad : ℕ → Set X)
    (hBad : Tendsto (fun N => μ (Bad N)) atTop (𝓝 0)) (H : ℕ → Set X)
    (hHm : ∀ N, MeasurableSet (H N)) (hH : Tendsto (fun N => μ (H N)ᶜ) atTop (𝓝 0)) (f : ℕ → X → ℝ≥0∞) (c : ℕ → ℝ≥0∞)
    (hf : ∀ N, ∀ᵐ ω ∂μ, ω ∈ E' → ω ∉ Bad N → 4 * c N ≤ f N ω) :
    ∀ᶠ N in atTop, c N * μ E ≤ ∫⁻ ω in H N, f N ω ∂μ := by
  have hlim : Tendsto (fun N => μ (H N ∩ (toMeasurable μ (Bad N))ᶜ)ᶜ) atTop (𝓝 0) := by
    have h := hH.add hBad
    rw [add_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le) fun N => ?_
    rw [compl_inter, compl_compl]
    exact (measure_union_le _ _).trans (by rw [measure_toMeasurable])
  filter_upwards [P375.eventually_half_mass μ E' _ hE' hlim] with N hN
  have hsub : E' ∩ (H N ∩ (toMeasurable μ (Bad N))ᶜ) ⊆ H N := fun ω hω => hω.2.1
  have h4 : (4 : ℝ≥0∞) * (4⁻¹ * μ E) = μ E := by
    rw [← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  have hq : 4⁻¹ * μ E ≤ μ (E' ∩ (H N ∩ (toMeasurable μ (Bad N))ᶜ)) := by
    refine le_trans (le_of_eq ?_) ((ENNReal.div_le_div_right hhalf 2).trans hN)
    rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ← mul_assoc, ← ENNReal.mul_inv (by simp) (by simp)]
    norm_num
  calc c N * μ E = 4 * c N * (4⁻¹ * μ E) := by rw [mul_right_comm, h4, mul_comm]
    _ ≤ 4 * c N * μ (E' ∩ (H N ∩ (toMeasurable μ (Bad N))ᶜ)) := mul_le_mul' le_rfl hq
    _ = ∫⁻ _ in E' ∩ (H N ∩ (toMeasurable μ (Bad N))ᶜ), 4 * c N ∂μ := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ ω in E' ∩ (H N ∩ (toMeasurable μ (Bad N))ᶜ), f N ω ∂μ := by
        refine setLIntegral_mono_ae' (hEm.inter ((hHm N).inter (measurableSet_toMeasurable _ _).compl)) ?_
        exact (hf N).mono fun ω h hω => h hω.1 fun hb => hω.2.2 (subset_toMeasurable _ _ hb)
    _ ≤ _ := lintegral_mono_set hsub

variable {Ω : Type} [MeasurableSpace Ω] {x : OrdinaryData Ω} {ξ : Ioi (0:ℝ)} {D : ST2.DGMetric} {η₀ : ℝ}

theorem visits_expected (k : Known x ξ D η₀) (H : ℕ → Set (OrdinaryProposalSample Ω))
    (hHm : ∀ N, MeasurableSet (H N)) (hH : Tendsto (fun N => ordinaryProposalLaw x (H N)ᶜ) atTop (𝓝 0)) :
    ∀ᶠ N : ℕ in atTop, ENNReal.ofReal ((modification x ξ D).2.density / (32 * (modification x ξ D).1.diameter) *
      (visitWitness x ξ D η₀).A * N) * ordinaryProposalLaw x (visitFamily x ξ D η₀).event ≤
        ∫⁻ ω in H N, (visitFamily x ξ D η₀).inputWeight N ω ∂ordinaryProposalLaw x := by
  have := k.prob
  have hA := k.safe.2.2.2.2.2.2.2.2.2.1
  have hEm : MeasurableSet (visitFamily x ξ D η₀).event := by
    rw [event_eq]; exact measurableCore_measurable _ _
  have hγm : Measurable[_, borel _] (path x ξ D η₀) :=
    (geodesic_measurable x ξ D _ _ _).comp (measurable_fst.comp measurable_fst)
  obtain ⟨r, hr, E', hE'E, hE'm, hhalf, hshort⟩ := short_near (ordinaryProposalLaw x) hγm hEm
    (a := (visitWitness x ξ D η₀).A / 2) (b := 3 * (visitWitness x ξ D η₀).A / 4)
    (δ := (visitWitness x ξ D η₀).A / 8) (by
      filter_upwards [k.geod] with ω hω hE
      rw [event_eq] at hE
      have hE' := measurableCore_subset _ _ hE
      refine (arc_injOn (hω hE').1).mono ((window_sub k.safe hE').trans (Icc_subset_Icc ?_ ?_))
      · exact div_nonneg ENNReal.toReal_nonneg (by norm_num)
      · have : (0:ℝ) ≤ ((visitWitness x ξ D η₀).length (visitMetric x ξ D ω)).toReal := ENNReal.toReal_nonneg
        linarith) (by linarith) k.pos
  have hpos' : 0 < ordinaryProposalLaw x E' := (ENNReal.half_pos k.pos.ne').trans_le hhalf
  have hcov := k.covers.2.2.2.2.2.2 _ (coverSet_free (x := x) (ξ := ξ) (D := D) (η₀ := η₀) k.safe hr)
  let Bad : ℕ → Set (OrdinaryProposalSample Ω) := fun N => ((visitErrors x ξ D η₀).2 N)ᶜ ∪
    {ω | ¬ ∀ z ∈ coverSet x ξ D η₀ r, (modification x ξ D).2.density * N ≤
      ((((modification x ξ D).2.codes N).filter (fun c => ω ∈ goodShell x (modification x ξ D).1
        (modification x ξ D).2 c ∧ z ∈ S15.shellHole shellGeometry (actualShell c))).card : ℝ)}
  have hBad : Tendsto (fun N => ordinaryProposalLaw x (Bad N)) atTop (𝓝 0) := by
    have h := k.errors.2.2.2.1.add hcov
    rw [add_zero] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le)
      fun N => measure_union_le _ _
  refine expected_lower _ hE'm hpos' hhalf Bad hBad H hHm hH _ _ fun N => ?_
  filter_upwards [weight_lower k N (r := r)] with ω hω hE hB
  have hB' := not_or.1 hB
  refine le_trans (le_of_eq ?_) (hω (hE'E hE) (not_not.1 hB'.1) (not_not.1 hB'.2) (hshort ω hE))
  rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  have : (modification x ξ D).1.diameter ≠ 0 := k.valid.1.2.2.2.2.1.ne'
  field_simp
  ring

/-- (9.10) for the actual visits. -/
theorem E9_10_actual_of (h6 : CriticalFK.I01.L9_6_actual) (hj : CriticalFK.I01.U9_5c_joint_actual)
    (hv : CriticalFK.I01.Visits_actual) (ha : CriticalFK.I01.U9_5a_actual) : CriticalFK.I01.E9_10_actual := by
  intro ξ D hD Ω _ _ x hu h0 h1 hg
  obtain ⟨hV, hC⟩ := h6 ξ D hD Ω x hu h0 h1 hg
  refine ⟨(modification x.val ξ D).2.density / (32 * (modification x.val ξ D).1.diameter),
    div_pos hC.1 (mul_pos (by norm_num) hV.1.2.2.2.2.1), fun η hη H hHm hH _ _ => ?_⟩
  rw [law_eq, A_eq]
  rw [law_eq] at hH
  exact visits_expected (known h6 hj hv ha ξ D hD Ω x hu h0 h1 hg η hη) H hHm hH

end CriticalFK.P570
