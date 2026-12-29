import CriticalFK.P202Loops
import CriticalFK.P209Half
import CriticalFK.P200Removal

/-! P209: the conditional law of the lift given the wall depends only on the physical wall, not on the root:
off the loop it is given by the prescription on both sides, and the loop carries nothing. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric LQGMetric
open IGBlueprint hiding Wall
open InteractingSLE.GFF (testIncl coe_testIncl)
open scoped ENNReal Classical

namespace CriticalFK.P209
open S10 P202

/-- The value of the prescription on two tests, one on each side. -/
def duo (W : Wall) (φ ψ : ℂ → ℝ) : ℂ :=
  charGaussian (W.datum .left * (∫ z, φ z) + W.datum .right * ∫ z, ψ z)
    (greenCov (points (sideWindow W .left)) φ φ + greenCov (points (sideWindow W .right)) ψ ψ)

/-- The countable family of tests used. -/
def τ (F : Finset (ℕ × ℕ)) (j : ℕ × ℕ) : PlaneTest := testIncl (fb F) ⊤ (distGen (fb F) j)

/-- Approximation of a test on one side by the countable family. -/
theorem exists_approx {W : Wall} (hW : W.Valid) (s : Side) (φ : PlaneTest)
    (hφ : tsupport (φ : ℂ → ℝ) ⊆ points (sideWindow W s)) :
    ∃ (F : Finset (ℕ × ℕ)) (j : ℕ → ℕ × ℕ), (∀ i, tsupport (τ F (j i) : ℂ → ℝ) ⊆ points (sideWindow W s)) ∧
      Tendsto (fun i => τ F (j i)) atTop (𝓝 φ) ∧
      Tendsto (fun i => ∫ z, τ F (j i) z) atTop (𝓝 (∫ z, φ z)) ∧
      Tendsto (fun i => greenCov (points (sideWindow W s)) (τ F (j i)) (τ F (j i))) atTop
        (𝓝 (greenCov (points (sideWindow W s)) φ φ)) := by
  set V := sideWindow W s with hV
  have hVa : ZBAdmissible V := P209.sideWindow_adm hW s
  obtain ⟨F, hF, hFV⟩ := exists_fb φ.hasCompactSupport.isCompact V.isOpen hφ
  have hle : fb F ≤ V := (fb_sub_kb F).trans hFV
  let φ' : Test (fb F) := ⟨φ, φ.contDiff, φ.hasCompactSupport, hF⟩
  obtain ⟨φV, hφV⟩ : ∃ φV : Test V, (φV : ℂ → ℝ) = φ := ⟨⟨φ, φ.contDiff, φ.hasCompactSupport, hφ⟩, rfl⟩
  obtain ⟨j, hj⟩ := Lib.N27_1Fin.exists_seq_test φ'
  obtain ⟨ψ, hψe⟩ : ∃ ψ : ℕ → Test V, ψ = fun i => testIncl (fb F) V (distGen (fb F) (j i)) := ⟨_, rfl⟩
  have hψ : Tendsto ψ atTop (𝓝 φV) := by
    have h3 := ((testIncl (fb F) V).continuous.tendsto φ').comp hj
    have e : testIncl (fb F) V φ' = φV := TestFunction.ext fun z => by rw [coe_testIncl hle, hφV]; rfl
    rw [e] at h3
    rw [hψe]; exact h3
  have hco : ∀ i, (τ F (j i) : ℂ → ℝ) = ψ i := fun i => by
    rw [hψe]
    show (testIncl (fb F) ⊤ (distGen (fb F) (j i)) : ℂ → ℝ) = testIncl (fb F) V (distGen (fb F) (j i))
    rw [coe_testIncl le_top, coe_testIncl hle]
  refine ⟨F, j, fun i => by rw [hco]; exact (ψ i).tsupport_subset, ?_, ?_, ?_⟩
  · have h3 := ((testIncl (fb F) ⊤).continuous.tendsto φ').comp hj
    have e : testIncl (fb F) ⊤ φ' = φ := TestFunction.ext fun z => by rw [coe_testIncl le_top]; rfl
    rwa [e] at h3
  · have h6 : Tendsto (fun i => ∫ z, (1 : ℝ) * ψ i z) atTop (𝓝 (∫ z, (1 : ℝ) * φV z)) := by
      simp only [← Lib.N25_2.regular_apply (locInt_const (1 : ℝ) (points V))]
      exact ((regular V fun _ => (1 : ℝ)).continuous.tendsto φV).comp hψ
    simp only [one_mul] at h6
    rw [← hφV]; simp only [hco]
    exact h6
  · rw [← hφV]; simp only [hco]
    exact Lib.N27_1Fin.tendsto_cov (A := V) hVa le_rfl hψ

section one
variable (hb : U6_1b) (p : Bool) {E : Set Wall} (hE : MeasurableSet E) (hfin : cam p (Prod.snd ⁻¹' E) < ∞)
  [IsFiniteMeasure (jl p E)]
include hb hE hfin

theorem pair_one (φ ψ : PlaneTest) : ∀ᵐ W ∂(jl p E).fst, tsupport (φ : ℂ → ℝ) ⊆ points (sw .left W) →
    tsupport (ψ : ℂ → ℝ) ⊆ points (sw .right W) → ∫ h, cis (h φ + h ψ) ∂lk p E W = duo W φ ψ := by
  set A : Set Wall := {W | tsupport (φ : ℂ → ℝ) ⊆ points (sw .left W) ∧ tsupport (ψ : ℂ → ℝ) ⊆ points (sw .right W)}
    with hAdef
  have hA : MeasurableSet A := (measurableSet_sub_sw .left φ.hasCompactSupport.isCompact).inter
    (measurableSet_sub_sw .right ψ.hasCompactSupport.isCompact)
  suffices h : ∀ᵐ W ∂(jl p E).fst, W ∈ A → ∫ h, cis (h φ + h ψ) ∂lk p E W = duo W φ ψ from
    h.mono fun W h a b => h ⟨a, b⟩
  refine (ae_restrict_iff' hA).1 ?_
  have hcm : Measurable fun T : PlaneField => cis (T φ + T ψ) :=
    Lib.N27_1Fin.cis_cont.measurable.comp ((measurable_distOn_apply φ).add (measurable_distOn_apply ψ))
  let G : Wall → ℂ := fun W => charGaussian (W.datum .left * (∫ z, φ z) + W.datum .right * ∫ z, ψ z)
    (greenCov (points (sw .left W)) φ φ + greenCov (points (sw .right W)) ψ ψ)
  let f : Wall → ℂ := fun W => ∫ h, cis (h φ + h ψ) ∂lk p E W
  have hcc : Continuous fun q : ℝ × ℝ => charGaussian q.1 q.2 := by unfold charGaussian; fun_prop
  have hG : Measurable G := hcc.measurable.comp ((((measurable_datum .left).mul_const _).add
    ((measurable_datum .right).mul_const _)).prodMk ((measurable_green_sw .left φ).add (measurable_green_sw .right ψ)))
  have hGe : ∀ W : Wall, W.Valid → G W = duo W φ ψ := fun W hW => by
    simp only [G, duo, sw_eq hW]
  have hGi : Integrable G ((jl p E).fst.restrict A) := by
    refine Integrable.of_bound hG.aestronglyMeasurable 1 ((ae_restrict_iff' hA).2 ?_)
    filter_upwards [ae_fst_valid hb p E] with W hW hWA
    refine norm_charGaussian_le _ (add_nonneg ?_ ?_)
    · have h1 : tsupport (φ : ℂ → ℝ) ⊆ points (sw .left W) := hWA.1
      rw [sw_eq hW] at h1 ⊢
      exact P209.var_nonneg hW h1
    · have h1 : tsupport (ψ : ℂ → ℝ) ⊆ points (sw .right W) := hWA.2
      rw [sw_eq hW] at h1 ⊢
      exact P209.var_nonneg hW h1
  have hfm : StronglyMeasurable f :=
    (hcm.comp (measurable_snd (α := Wall))).stronglyMeasurable.integral_kernel_prod_right' (κ := lk p E)
  have hfi : Integrable f ((jl p E).fst.restrict A) := Integrable.of_bound hfm.aestronglyMeasurable 1
    (ae_of_all _ fun W => by
      refine (norm_integral_le_of_norm_le_const (ae_of_all _ fun T => (Lib.N27_1Fin.norm_cis_one _).le)).trans ?_
      simp)
  have hfG : f =ᵐ[(jl p E).fst.restrict A] G := by
    refine Integrable.ae_eq_of_forall_setIntegral_eq f G hfi hGi fun B hB _ => ?_
    have hBA : MeasurableSet (B ∩ A) := hB.inter hA
    have hi : Integrable (fun x : Wall × PlaneField => cis (x.2 φ + x.2 ψ)) ((jl p E).fst ⊗ₘ lk p E) :=
      Integrable.of_bound (hcm.comp measurable_snd).aestronglyMeasurable 1
        (ae_of_all _ fun T => (Lib.N27_1Fin.norm_cis_one _).le)
    have h1 : ∫ W in B ∩ A, f W ∂(jl p E).fst =
        ∫ x in (B ∩ A) ×ˢ univ, cis (x.2 φ + x.2 ψ) ∂((jl p E).fst ⊗ₘ lk p E) := by
      rw [Measure.setIntegral_compProd hBA MeasurableSet.univ hi.integrableOn]
      simp only [Measure.restrict_univ]
      rfl
    have hpre : Prod.snd ⁻¹' (B ∩ A) ∩ Prod.snd ⁻¹' E = (Prod.snd ⁻¹' (B ∩ A ∩ E) : Set PalmSample) := rfl
    have h2 : ∫ x in (B ∩ A) ×ˢ univ, cis (x.2 φ + x.2 ψ) ∂((jl p E).fst ⊗ₘ lk p E) =
        ∫ x in Prod.snd ⁻¹' (B ∩ A ∩ E), cis (liftAtWall x.1.1 x.2 φ + liftAtWall x.1.1 x.2 ψ) ∂cam p := by
      rw [lk_joint, jl, setIntegral_map (f := fun x : Wall × PlaneField => cis (x.2 φ + x.2 ψ))
        (hBA.prod MeasurableSet.univ) (hcm.comp measurable_snd).aestronglyMeasurable (aem_pair hb p).restrict]
      have e : (fun x : PalmSample => (x.2, liftAtWall x.1.1 x.2)) ⁻¹' ((B ∩ A) ×ˢ univ) = Prod.snd ⁻¹' (B ∩ A) := by
        ext x; simp
      rw [e, Measure.restrict_restrict (measurable_snd hBA), hpre]
    have hE' : MeasurableSet (B ∩ A ∩ E) := hBA.inter hE
    have h3 := (hb p).1.2.2.2.2.2.2.2.1 (B ∩ A ∩ E) hE'
      ((measure_mono (preimage_mono inter_subset_right)).trans_lt hfin) φ ψ
      fun W hW => ⟨hW.1.2.1.trans (sw_le .left W), hW.1.2.2.trans (sw_le .right W)⟩
    have h4 : ∫ W in B ∩ A, G W ∂(jl p E).fst = ∫ x in Prod.snd ⁻¹' (B ∩ A ∩ E), G x.2 ∂cam p := by
      rw [jl_fst hb, setIntegral_map hBA hG.aestronglyMeasurable measurable_snd.aemeasurable,
        Measure.restrict_restrict (measurable_snd hBA), hpre]
    rw [Measure.restrict_restrict hB, h1, h2, h3, h4]
    refine setIntegral_congr_ae (measurable_snd hE') ?_
    filter_upwards [P209.ae_valid hb p] with x hx _
    rw [hGe _ hx.1]
    rfl
  filter_upwards [hfG, ae_restrict_of_ae (ae_fst_valid hb p E)] with W h1 h2
  exact h1.trans (hGe W h2)

/-- The prescription given the wall, for all pairs of tests. -/
theorem pair_law : ∀ᵐ W ∂(jl p E).fst, ∀ φ ψ : PlaneTest, tsupport (φ : ℂ → ℝ) ⊆ points (sideWindow W .left) →
    tsupport (ψ : ℂ → ℝ) ⊆ points (sideWindow W .right) → ∫ h, cis (h φ + h ψ) ∂lk p E W = duo W φ ψ := by
  have h1 : ∀ᵐ W ∂(jl p E).fst, ∀ F F' : Finset (ℕ × ℕ), ∀ j j' : ℕ × ℕ,
      tsupport (τ F j : ℂ → ℝ) ⊆ points (sw .left W) → tsupport (τ F' j' : ℂ → ℝ) ⊆ points (sw .right W) →
      ∫ h, cis (h (τ F j) + h (τ F' j')) ∂lk p E W = duo W (τ F j) (τ F' j') :=
    ae_all_iff.2 fun F => ae_all_iff.2 fun F' => ae_all_iff.2 fun j => ae_all_iff.2 fun j' =>
      pair_one hb p hE hfin _ _
  filter_upwards [h1, ae_fst_valid hb p E] with W h2 hW φ ψ hφ hψ
  rw [sw_eq hW, sw_eq hW] at h2
  obtain ⟨F, j, a1, a2, a3, a4⟩ := exists_approx hW .left φ hφ
  obtain ⟨F', j', b1, b2, b3, b4⟩ := exists_approx hW .right ψ hψ
  have hcc : Continuous fun q : ℝ × ℝ => charGaussian q.1 q.2 := by unfold charGaussian; fun_prop
  have h7 : Tendsto (fun i => duo W (τ F (j i)) (τ F' (j' i))) atTop (𝓝 (duo W φ ψ)) :=
    (hcc.tendsto _).comp (((a3.const_mul _).add (b3.const_mul _)).prodMk_nhds (a4.add b4))
  have h8 : Tendsto (fun i => ∫ h, cis (h (τ F (j i)) + h (τ F' (j' i))) ∂lk p E W) atTop
      (𝓝 (∫ h, cis (h φ + h ψ) ∂lk p E W)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) (fun k => ?_)
      (integrable_const _) (fun k => ae_of_all _ fun h => (Lib.N27_1Fin.norm_cis_one _).le) (ae_of_all _ fun T => ?_)
    · exact (Lib.N27_1Fin.cis_cont.measurable.comp
        ((measurable_distOn_apply _).add (measurable_distOn_apply _))).aestronglyMeasurable
    · exact (Lib.N27_1Fin.cis_cont.tendsto _).comp (((T.continuous.tendsto _).comp a2).add
        ((T.continuous.tendsto _).comp b2))
  exact tendsto_nhds_unique h8 (h7.congr fun i => (h2 F F' (j i) (j' i) (a1 i) (b1 i)).symm)
end one

/-- A test off the loop is the sum of its parts on the two sides. -/
theorem exists_parts {W : Wall} (hW : W.Valid) {φ : PlaneTest} (hφ : ∀ z ∈ tsupport (φ : ℂ → ℝ), pt z ∉ W.loop.trace) :
    ∃ α β : PlaneTest, tsupport (α : ℂ → ℝ) ⊆ points (sideWindow W .left) ∧
      tsupport (β : ℂ → ℝ) ⊆ points (sideWindow W .right) ∧ φ = α + β := by
  have key : ∀ s : Side, ∃ α : PlaneTest, tsupport (α : ℂ → ℝ) ⊆ points (sideWindow W s) ∧
      ∀ z, α z = (pt ⁻¹' W.side s).indicator (φ : ℂ → ℝ) z := by
    intro s
    have h := sides hW s
    have o1 : IsOpen (pt ⁻¹' W.side s) := h.openA.preimage OnePoint.continuous_coe
    have o2 : IsOpen (pt ⁻¹' W.side s.opp) := h.openB.preimage OnePoint.continuous_coe
    have hts : tsupport ((pt ⁻¹' W.side s).indicator (φ : ℂ → ℝ)) ⊆ pt ⁻¹' W.side s := by
      intro z hz
      have h1 : z ∈ tsupport (φ : ℂ → ℝ) := closure_mono (fun w hw => by
        by_contra h0
        exact hw (by rw [indicator_apply_eq_zero]; intro _; exact Function.notMem_support.1 h0)) hz
      by_contra hn
      have h2 : pt z ∈ W.side s.opp :=
        ((h.union ▸ hφ z h1 : pt z ∈ W.side s ∪ W.side s.opp)).resolve_left hn
      obtain ⟨w, hw, hw'⟩ := mem_closure_iff.1 hz _ o2 h2
      refine hw' (indicator_of_notMem (fun h3 => ?_) _)
      exact h.disj.le_bot ⟨h3, hw⟩
    have hsm : ContDiff ℝ (⊤ : ℕ∞) ((pt ⁻¹' W.side s).indicator (φ : ℂ → ℝ)) := by
      rw [contDiff_iff_contDiffAt]
      intro z
      by_cases hz : z ∈ tsupport ((pt ⁻¹' W.side s).indicator (φ : ℂ → ℝ))
      · refine φ.contDiff.contDiffAt.congr_of_eventuallyEq ?_
        filter_upwards [o1.mem_nhds (hts hz)] with w hw using indicator_of_mem hw _
      · refine contDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hz] with w hw
        exact image_eq_zero_of_notMem_tsupport hw
    have hcs : HasCompactSupport ((pt ⁻¹' W.side s).indicator (φ : ℂ → ℝ)) :=
      φ.hasCompactSupport.mono fun w hw => by
        by_contra h0
        exact hw (indicator_apply_eq_zero.2 fun _ => Function.notMem_support.1 h0)
    refine ⟨⟨_, hsm, hcs, subset_univ _⟩, ?_, fun z => rfl⟩
    rw [P209.points_sideWindow hW s]
    exact hts
  obtain ⟨α, a1, a2⟩ := key .left
  obtain ⟨β, b1, b2⟩ := key .right
  refine ⟨α, β, a1, b1, TestFunction.ext fun z => ?_⟩
  show φ z = α z + β z
  rw [a2, b2]
  have h := wall_sides hW
  by_cases hz : z ∈ tsupport (φ : ℂ → ℝ)
  · rcases (h.union ▸ hφ z hz : pt z ∈ W.left ∪ W.right) with h1 | h1
    · rw [indicator_of_mem (show z ∈ pt ⁻¹' W.side .left from h1), indicator_of_notMem (fun h2 : z ∈ pt ⁻¹' W.side .right =>
        h.disj.le_bot ⟨h1, h2⟩), add_zero]
    · rw [indicator_of_notMem (fun h2 : z ∈ pt ⁻¹' W.side .left => h.disj.le_bot ⟨h2, h1⟩),
        indicator_of_mem (show z ∈ pt ⁻¹' W.side .right from h1), zero_add]
  · have h0 : φ z = 0 := image_eq_zero_of_notMem_tsupport hz
    rw [indicator_apply_eq_zero.2 fun _ => h0, indicator_apply_eq_zero.2 fun _ => h0, h0, add_zero]

/-- A law of regular fields which follows the prescription at `W`. -/
structure Fits (W : Wall) (Q : Measure PlaneField) : Prop where
  valid : W.Valid
  prob : IsProbabilityMeasure Q
  law : ∀ φ ψ : PlaneTest, tsupport (φ : ℂ → ℝ) ⊆ points (sideWindow W .left) →
    tsupport (ψ : ℂ → ℝ) ⊆ points (sideWindow W .right) → ∫ h, cis (h φ + h ψ) ∂Q = duo W φ ψ
  reg : ∀ᵐ h ∂Q, NegativeRegularity h
  small : SmallCarpet ⊤ (pt ⁻¹' W.loop.trace)

/-- **The prescription at a physical wall fixes the law.** -/
theorem fits_unique {W W' : Wall} (hs : SameWall W W') {Q Q' : Measure PlaneField} (h : Fits W Q) (h' : Fits W' Q') :
    Q = Q' := by
  have := h.prob
  have := h'.prob
  have hcl : IsClosed (pt ⁻¹' W.loop.trace) := (P209.isClosed_trace _).preimage OnePoint.continuous_coe
  let O : Window := ⟨(pt ⁻¹' W.loop.trace)ᶜ, hcl.isOpen_compl⟩
  have mr : Measurable (restrictField (U := ⊤) O) := Lib.N2_3R.measurable_restrictField le_top
  have h1 : ∀ φ : Test O, ∫ T, cis (T φ) ∂Q.map (restrictField O) = ∫ T, cis (T φ) ∂Q'.map (restrictField O) := by
    intro φ
    have hm : Measurable fun T : Fld O => cis (T φ) :=
      Lib.N27_1Fin.cis_cont.measurable.comp (measurable_distOn_apply φ)
    rw [integral_map mr.aemeasurable hm.aestronglyMeasurable, integral_map mr.aemeasurable hm.aestronglyMeasurable]
    have hφ : ∀ h : PlaneField, restrictField O h φ = h (testIncl O ⊤ φ) := fun h => by
      rw [Lib.N25_2.restrictField_eq le_top]; rfl
    simp only [hφ]
    obtain ⟨α, β, a, b, e⟩ := exists_parts h.valid (φ := testIncl O ⊤ φ) (fun z hz => by
      rw [coe_testIncl le_top] at hz
      exact φ.tsupport_subset hz)
    have e1 : ∀ h : PlaneField, h (testIncl O ⊤ φ) = h α + h β := fun h => by rw [e, map_add]
    simp only [e1]
    rw [h.law α β a b, h'.law α β]
    · unfold duo sideWindow
      rw [P208.sameWall_datum hs, P208.sameWall_datum hs, P208.sameWall_side hs, P208.sameWall_side hs]
    · unfold sideWindow at a ⊢; rwa [← P208.sameWall_side hs]
    · unfold sideWindow at b ⊢; rwa [← P208.sameWall_side hs]
  have h2 : Q.map (restrictField O) = Q'.map (restrictField O) := by
    have : IsFiniteMeasure (Q.map (restrictField O)) := Measure.isFiniteMeasure_map _ _
    have : IsFiniteMeasure (Q'.map (restrictField O)) := Measure.isFiniteMeasure_map _ _
    refine InteractingSLE.RandomTest.ext_of_integral_cexp_rat fun s q => ?_
    have he : ∀ x : ℝ, Complex.exp (Complex.I * (x : ℂ)) = cis x := fun x => by
      rw [Lib.N26_1Fin.cis_eq_exp, mul_comm]
    simp only [he]
    exact h1 _
  -- the restriction is injective on regular fields
  have : StandardBorelSpace PlaneField := standardBorelSpace_distOn _
  have : StandardBorelSpace (Fld O) := standardBorelSpace_distOn _
  obtain ⟨Y, hY1, hY, hYs⟩ := (ae_add_measure_iff.2 ⟨h.reg, h'.reg⟩ :
    ∀ᵐ h ∂(Q + Q'), NegativeRegularity h).exists_measurable_mem
  have hinj : InjOn (restrictField (U := ⊤) O) Y := by
    intro k hk k' hk' he
    refine P200.U6_1c_removal_of ⊤ _ hcl h.small k k' (hYs _ hk) (hYs _ hk') fun φ hφ => ?_
    let φ' : Test O := ⟨φ, φ.contDiff, φ.hasCompactSupport, fun z hz hz' => hφ.le_bot ⟨hz, hz'⟩⟩
    have e : testIncl O ⊤ φ' = φ := TestFunction.ext fun z => by rw [coe_testIncl le_top]; rfl
    have h3 := congrArg (fun T : Fld O => T φ') he
    simp only [Lib.N25_2.restrictField_eq le_top] at h3
    rw [← e]; exact h3
  have hYQ : ∀ᵐ x ∂Q, x ∈ Y := (ae_add_measure_iff.1 (show ∀ᵐ x ∂(Q + Q'), x ∈ Y from hY1)).1
  have hYQ' : ∀ᵐ x ∂Q', x ∈ Y := (ae_add_measure_iff.1 (show ∀ᵐ x ∂(Q + Q'), x ∈ Y from hY1)).2
  refine Measure.ext fun A hA => ?_
  have hB : MeasurableSet (restrictField (U := ⊤) O '' (A ∩ Y)) :=
    (hA.inter hY).image_of_measurable_injOn mr (hinj.mono inter_subset_right)
  have key : ∀ M : Measure PlaneField, (∀ᵐ x ∂M, x ∈ Y) →
      M A = M.map (restrictField O) (restrictField (U := ⊤) O '' (A ∩ Y)) := by
    intro M hM
    rw [Measure.map_apply mr hB]
    refine measure_congr (eventuallyEqSet_iff.2 ?_)
    filter_upwards [hM] with x hx
    constructor
    · exact fun h => ⟨x, ⟨h, hx⟩, rfl⟩
    · rintro ⟨y, hy, hyx⟩
      exact hinj hy.2 hx hyx ▸ hy.1
  rw [key Q hYQ, key Q' hYQ', h2]

end CriticalFK.P209
