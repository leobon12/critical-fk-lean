import CriticalFK.P1075Disintegration

/-! P1091: the conditional law of the lift given the wall is, on each side, the Gaussian field with the
datum of that side, for an arbitrary preliminary witness. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric LQGMetric
open IGBlueprint hiding Wall
open InteractingSLE.GFF (testIncl coe_testIncl)
open scoped ENNReal

namespace CriticalFK.P1091
open S10 P1013 P202 P1075

section
variable {p : Bool} {Q : Measure WallSample} (hQ : PreliminaryCoupling p Q)
  {L : PalmSample → PlaneField} (hm : Measurable L)
  (he : ∀ᵐ x ∂wallCampbell Q, L x = liftAtWall x.1.1 x.2)
  {E : Set Wall} (hE : MeasurableSet E)
  (hfin : wallCampbell Q (Prod.snd ⁻¹' E) < ∞)
  [IsFiniteMeasure (joint Q L E)] (s : Side)
include hQ hm he hE hfin

/-- One test on one side. -/
theorem side_one (φ : PlaneTest) : ∀ᵐ W ∂(joint Q L E).fst, tsupport (φ : ℂ → ℝ) ⊆ points (sw s W) →
    ∫ h, cis (h φ) ∂fieldKernel Q L E W =
      charGaussian (W.datum s * mass φ) (greenCov (points (sw s W)) φ φ) := by
  have h0 : tsupport ((0 : PlaneTest) : ℂ → ℝ) = ∅ := tsupport_eq_empty_iff.2 rfl
  have hm0 : mass (0 : PlaneTest) = 0 := integral_zero _ _
  have hc : ∀ U : Set ℂ, greenCov U (0 : PlaneTest) (0 : PlaneTest) = 0 := fun U =>
    InteractingSLE.GFF.zeroGFFTestCov_zero_zero U
  cases s with
  | left =>
    filter_upwards [pair_one hQ hm he hE hfin φ 0] with W hW hs
    have h := hW hs (by rw [h0]; exact empty_subset _)
    simpa only [map_zero, add_zero, hm0, mul_zero, hc] using h
  | right =>
    filter_upwards [pair_one hQ hm he hE hfin 0 φ] with W hW hs
    have h := hW (by rw [h0]; exact empty_subset _) hs
    simpa only [map_zero, zero_add, hm0, mul_zero, hc] using h

/-- **The conditional law on one side.** -/
theorem side_law : ∀ᵐ W ∂(joint Q L E).fst, W.Valid ∧
    (fieldKernel Q L E W).map (restrictField (sideWindow W s)) =
      gffLaw (sideWindow W s) fun _ => W.datum s := by
  have h1 : ∀ᵐ W ∂(joint Q L E).fst, ∀ F : Finset (ℕ × ℕ), ∀ j : ℕ × ℕ,
      tsupport (testIncl (fb F) ⊤ (distGen (fb F) j) : ℂ → ℝ) ⊆ points (sw s W) →
      ∫ h, cis (h (testIncl (fb F) ⊤ (distGen (fb F) j))) ∂fieldKernel Q L E W =
        charGaussian (W.datum s * mass (testIncl (fb F) ⊤ (distGen (fb F) j)))
          (greenCov (points (sw s W)) (testIncl (fb F) ⊤ (distGen (fb F) j)) (testIncl (fb F) ⊤ (distGen (fb F) j))) :=
    ae_all_iff.2 fun F => ae_all_iff.2 fun j => side_one hQ hm he hE hfin s _
  filter_upwards [h1, ae_fst_valid hQ hm E] with W h2 hW
  refine ⟨hW, ?_⟩
  rw [sw_eq hW] at h2
  set V := sideWindow W s with hV
  have hVa : ZBAdmissible V := P209.sideWindow_adm hW s
  refine Lib.N27_1Fin.map_eq_gff hVa (locInt_const _ _) (Lib.N26_1Fin.gff_of_char hVa (locInt_const _ _)
    (Lib.N2_3R.measurable_restrictField le_top) fun φ => ?_)
  obtain ⟨F, hF, hFV⟩ := exists_fb φ.hasCompactSupport.isCompact V.isOpen φ.tsupport_subset
  have hle : fb F ≤ V := (fb_sub_kb F).trans hFV
  let φ' : Test (fb F) := ⟨φ, φ.contDiff, φ.hasCompactSupport, hF⟩
  obtain ⟨j, hj⟩ := Lib.N27_1Fin.exists_seq_test φ'
  let ψ : ℕ → Test V := fun i => testIncl (fb F) V (distGen (fb F) (j i))
  have hψ : Tendsto ψ atTop (𝓝 φ) := by
    have h3 := ((testIncl (fb F) V).continuous.tendsto φ').comp hj
    have e : testIncl (fb F) V φ' = φ := TestFunction.ext fun z => by rw [coe_testIncl hle]; rfl
    rwa [e] at h3
  have hco : ∀ i, (testIncl (fb F) ⊤ (distGen (fb F) (j i)) : ℂ → ℝ) = ψ i := fun i => by
    rw [coe_testIncl le_top, coe_testIncl hle]
  have hev : ∀ i, testIncl (fb F) ⊤ (distGen (fb F) (j i)) = testIncl V ⊤ (ψ i) := fun i => TestFunction.ext fun z => by
    rw [hco, coe_testIncl le_top]
  have h4 : ∀ i, ∫ h, cis (h (testIncl V ⊤ (ψ i))) ∂fieldKernel Q L E W =
      charGaussian (∫ z, W.datum s * ψ i z) (greenCov (points V) (ψ i) (ψ i)) := fun i => by
    have h5 := h2 F (j i) (by rw [hco]; exact (ψ i).tsupport_subset)
    rw [← hev, h5, integral_const_mul]
    unfold mass
    rw [hco]
  have h5 := Lib.N27_1Fin.tendsto_cov (A := V) hVa le_rfl hψ
  have h6 : Tendsto (fun i => ∫ z, W.datum s * ψ i z) atTop (𝓝 (∫ z, W.datum s * φ z)) := by
    simp only [← Lib.N25_2.regular_apply (locInt_const (W.datum s) (points V))]
    exact ((regular V fun _ => W.datum s).continuous.tendsto φ).comp hψ
  have hcc : Continuous fun q : ℝ × ℝ => charGaussian q.1 q.2 := by unfold charGaussian; fun_prop
  have h7 := (hcc.tendsto _).comp (h6.prodMk_nhds h5)
  have hφ : ∀ h : PlaneField, restrictField V h φ = h (testIncl V ⊤ φ) := fun h => by
    rw [Lib.N25_2.restrictField_eq le_top]; rfl
  simp only [hφ]
  have h8 : Tendsto (fun i => ∫ h, cis (h (testIncl V ⊤ (ψ i))) ∂fieldKernel Q L E W) atTop
      (𝓝 (∫ h, cis (h (testIncl V ⊤ φ)) ∂fieldKernel Q L E W)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) (fun k => ?_)
      (integrable_const _) (fun k => ae_of_all _ fun h => (Lib.N27_1Fin.norm_cis_one _).le) (ae_of_all _ fun T => ?_)
    · exact (Lib.N27_1Fin.cis_cont.measurable.comp (measurable_distOn_apply _)).aestronglyMeasurable
    · exact (Lib.N27_1Fin.cis_cont.tendsto _).comp ((T.continuous.tendsto _).comp
        (((testIncl V ⊤).continuous.tendsto φ).comp hψ))
  exact tendsto_nhds_unique h8 (h7.congr fun i => (h4 i).symm)
end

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

/-- **From the fibre to the walls**, for any preliminary witness. -/
theorem side_transfer {p : Bool} {Q : Measure WallSample} (hQ : PreliminaryCoupling p Q)
    {L : PalmSample → PlaneField} (hm : Measurable L)
    (he : ∀ᵐ x ∂wallCampbell Q, L x = liftAtWall x.1.1 x.2) (s : Side)
    {R : Set (Wall × PlaneField)} (hR : MeasurableSet R)
    (h : ∀ W : Wall, W.Valid → pole ∉ W.loop.trace → ∀ μ : Measure PlaneField, IsProbabilityMeasure μ →
      μ.map (restrictField (sideWindow W s)) = gffLaw (sideWindow W s) (fun _ => W.datum s) → ∀ᵐ k ∂μ, (W, k) ∈ R) :
    ∀ᵐ x ∂wallCampbell Q, pole ∉ x.2.loop.trace → (x.2, liftAtWall x.1.1 x.2) ∈ R := by
  refine ae_of_windows hQ fun E hE hfin => ?_
  have := joint_finite (L := L) hfin
  have h2 : ∀ᵐ x ∂joint Q L E, pole ∈ x.1.loop.trace ∨ x ∈ R := by
    rw [← kernel_joint Q L E]
    refine Measure.ae_compProd_of_ae_ae ((measurable_fst (P209.measurableSet_trace pole)).union hR) ?_
    filter_upwards [side_law hQ hm he hE hfin s] with W hW
    by_cases hp : pole ∈ W.loop.trace
    · exact ae_of_all _ fun _ => Or.inl hp
    · filter_upwards [h W hW.1 hp _ inferInstance hW.2] with k hk using Or.inr hk
  have he' : ∀ᵐ x ∂wallWindow Q E, L x = liftAtWall x.1.1 x.2 := ae_restrict_of_ae he
  filter_upwards [ae_of_ae_map (measurable_snd.prodMk hm).aemeasurable h2, he'] with x hx hxe hp
  rw [← hxe]
  exact hx.resolve_left hp

end CriticalFK.P1091
