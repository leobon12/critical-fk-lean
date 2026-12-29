import CriticalFK.P1180Tests
import CriticalFK.P206SlitFullKernel
import CriticalFK.P204OffWall

/-! P1180: at a fixed wall, drawing the noise of a window which misses the wall again leaves the
law of the field unchanged. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall
open IGBlueprint.Lib.N25_1Fin
open LQGMetric LQGMetric.Blueprint LQGMetric.MarkovZB LQGMetric.MarkovHarm
open InteractingSLE.GFF (testIncl coe_testIncl)
open scoped ENNReal

namespace CriticalFK.P1180
open S10 P209

theorem measurable_cis (χ : PlaneTest) : Measurable fun T : PlaneField => cis (T χ) :=
  Lib.N27_1Fin.cis_cont.measurable.comp (measurable_distOn_apply χ)

theorem cis_add' (a b : ℝ) : cis (a + b) = cis a * cis b := by
  rw [Lib.N26_1Fin.cis_eq_exp, Lib.N26_1Fin.cis_eq_exp, Lib.N26_1Fin.cis_eq_exp, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- The two characters agree for one test. -/
theorem resample_char {W : S10.Wall} {V : Window} (hVW : ∀ z ∈ points V, pt z ∉ W.loop.trace)
    {Λ ρ : Measure PlaneField} [IsProbabilityMeasure ρ] (hF : Fits W Λ)
    {G : PlaneField → PlaneField} {χ : PlaneTest}
    (hχ : ∀ z ∈ tsupport (χ : ℂ → ℝ), pt z ∉ W.loop.trace)
    (hρ : ∫ z, cis (z χ) ∂ρ = charGaussian 0 (greenCov (points V) χ χ))
    {f : ℕ → zsSub (points V)}
    (h1 : Tendsto (fun n => ∫ w, χ w * (f n).1 w) atTop (𝓝 (greenCov (points V) χ χ)))
    (h2 : Tendsto (fun n => ‖gd (up (f n))‖ ^ 2) atTop (𝓝 (greenCov (points V) χ χ)))
    (h3 : ∀ᵐ T ∂Λ, Tendsto (fun n => T (lap (f n))) atTop (𝓝 (G T χ))) :
    ∫ q, cis ((q.1 - G q.1 + q.2) χ) ∂Λ.prod ρ = ∫ T, cis (T χ) ∂Λ := by
  have := hF.prob
  obtain ⟨m, v, ⟨α, β, ha, hb, he, hd⟩, hmv⟩ := duo_move hF.valid hVW hχ
  have hcc : Continuous fun q : ℝ × ℝ => charGaussian q.1 q.2 := by unfold charGaussian; fun_prop
  have e1 : ∫ T, cis (T χ) ∂Λ = charGaussian m v := by
    rw [← hd, ← hF.law α β ha hb]
    simp only [he, map_add]
  have e2 : ∀ n, ∫ T, cis (T (χ - lap (f n) : PlaneTest)) ∂Λ =
      charGaussian m (v - 2 * (∫ w, χ w * (f n).1 w) + ‖gd (up (f n))‖ ^ 2) := by
    intro n
    obtain ⟨a, b, ha, hb, he, hd⟩ := hmv (f n)
    rw [← hd, ← hF.law a b ha hb]
    simp only [he, map_add]
  have l1 : Tendsto (fun n => ∫ T, cis (T (χ - lap (f n) : PlaneTest)) ∂Λ) atTop
      (𝓝 (∫ T, cis (T χ - G T χ) ∂Λ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun n => (measurable_cis _).aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ fun T => (Lib.N27_1Fin.norm_cis_one _).le) ?_
    filter_upwards [h3] with T hT
    simp only [map_sub]
    exact (Lib.N27_1Fin.cis_cont.tendsto _).comp (tendsto_const_nhds.sub hT)
  have l2 : Tendsto (fun n => ∫ T, cis (T (χ - lap (f n) : PlaneTest)) ∂Λ) atTop
      (𝓝 (charGaussian m (v - greenCov (points V) χ χ))) := by
    have h := (hcc.tendsto (m, v - 2 * greenCov (points V) χ χ + greenCov (points V) χ χ)).comp
      (tendsto_const_nhds.prodMk_nhds ((tendsto_const_nhds.sub (h1.const_mul 2)).add h2))
    rw [show v - greenCov (points V) χ χ = v - 2 * greenCov (points V) χ χ + greenCov (points V) χ χ by ring]
    exact h.congr fun n => (e2 n).symm
  have e3 := tendsto_nhds_unique l1 l2
  have e4 : ∀ q : PlaneField × PlaneField, cis ((q.1 - G q.1 + q.2) χ) = cis (q.1 χ - G q.1 χ) * cis (q.2 χ) :=
    fun q => cis_add' _ _
  simp only [e4]
  rw [integral_prod_mul (fun T : PlaneField => cis (T χ - G T χ)) (fun z : PlaneField => cis (z χ)), e3, hρ, e1]
  unfold charGaussian
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

/-- The countable family of tests. -/
abbrev Tst := Σ _ : Lib.N27_3Fin.Rat3, Σ s : Finset (ℕ × ℕ), (s → ℚ)

def tst (i : Tst) : PlaneTest :=
  testIncl (Lib.N27_3Fin.Bq i.1) ⊤ (∑ j : i.2.1, (i.2.2 j : ℝ) • distGen (Lib.N27_3Fin.Bq i.1) j)

/-- **Drawing the noise again leaves the law at the wall unchanged.** -/
theorem resample_law {W : S10.Wall} {V : Window} (hVW : ∀ z ∈ points V, pt z ∉ W.loop.trace)
    {Λ ρ : Measure PlaneField} [IsProbabilityMeasure ρ] (hF : Fits W Λ)
    {G : PlaneField → PlaneField} (hG : Measurable G)
    (hρ : ∀ χ : PlaneTest, ∫ z, cis (z χ) ∂ρ = charGaussian 0 (greenCov (points V) χ χ))
    (f : Tst → ℕ → zsSub (points V))
    (h1 : ∀ i, Tendsto (fun n => ∫ w, tst i w * (f i n).1 w) atTop (𝓝 (greenCov (points V) (tst i) (tst i))))
    (h2 : ∀ i, Tendsto (fun n => ‖gd (up (f i n))‖ ^ 2) atTop (𝓝 (greenCov (points V) (tst i) (tst i))))
    (h3 : ∀ i, ∀ᵐ T ∂Λ, Tendsto (fun n => T (lap (f i n))) atTop (𝓝 (G T (tst i))))
    (hreg : ∀ᵐ q ∂Λ.prod ρ, NegativeRegularity (q.1 - G q.1 + q.2)) :
    (Λ.prod ρ).map (fun q => q.1 - G q.1 + q.2) = Λ := by
  have := hF.prob
  have hΦ : Measurable fun q : PlaneField × PlaneField => q.1 - G q.1 + q.2 :=
    measurable_distOn_iff.2 fun φ => ((measurable_distOn_apply φ).comp measurable_fst |>.sub
      ((measurable_distOn_apply φ).comp (hG.comp measurable_fst))).add
      ((measurable_distOn_apply φ).comp measurable_snd)
  have hcl : IsClosed (pt ⁻¹' W.loop.trace) := (P209.isClosed_trace _).preimage OnePoint.continuous_coe
  let O : Window := ⟨(pt ⁻¹' W.loop.trace)ᶜ, hcl.isOpen_compl⟩
  have mr : ∀ U : Window, Measurable (restrictField (U := ⊤) U) := fun U =>
    Lib.N2_3R.measurable_restrictField le_top
  have : StandardBorelSpace PlaneField := standardBorelSpace_distOn _
  have : StandardBorelSpace (Fld O) := standardBorelSpace_distOn _
  have : Nonempty PlaneField := ⟨0⟩
  have hP : IsProbabilityMeasure ((Λ.prod ρ).map fun q => q.1 - G q.1 + q.2) :=
    (Measure.isProbabilityMeasure_map_iff hΦ.aemeasurable).2 inferInstance
  refine P204.measure_eq_of_ae_injective (mr O) (P := NegativeRegularity)
    (P202.ae_map_of hΦ hreg) hF.reg ?_ ?_
  · intro k hk k' hk' he
    refine P200.U6_1c_removal_of ⊤ _ hcl hF.small k k' hk hk' fun φ hφ => ?_
    let φ' : Test O := ⟨φ, φ.contDiff, φ.hasCompactSupport, fun z hz hz' => hφ.le_bot ⟨hz, hz'⟩⟩
    have e : testIncl O ⊤ φ' = φ := TestFunction.ext fun z => by rw [coe_testIncl le_top]; rfl
    have h3 := congrArg (fun T : Fld O => T φ') he
    simp only [Lib.N25_2.restrictField_eq le_top] at h3
    rw [← e]; exact h3
  · have : IsFiniteMeasure (((Λ.prod ρ).map fun q => q.1 - G q.1 + q.2).map (restrictField O)) :=
      Measure.isFiniteMeasure_map _ _
    have : IsFiniteMeasure (Λ.map (restrictField (U := ⊤) O)) := Measure.isFiniteMeasure_map _ _
    refine P206.field_law_of_local_restrictions fun F hFO => ?_
    have mr2 : Measurable (restrictField (U := O) (Lib.N27_3Fin.Bq F)) := Lib.N2_3R.measurable_restrictField hFO
    have := Measure.isFiniteMeasure_map
      (((Λ.prod ρ).map fun q => q.1 - G q.1 + q.2).map (restrictField O)) (restrictField (U := O) (Lib.N27_3Fin.Bq F))
    have := Measure.isFiniteMeasure_map (Λ.map (restrictField (U := ⊤) O)) (restrictField (U := O) (Lib.N27_3Fin.Bq F))
    refine InteractingSLE.RandomTest.ext_of_integral_cexp_rat fun s q => ?_
    have he : ∀ x : ℝ, Complex.exp (Complex.I * (x : ℂ)) = cis x := fun x => by
      rw [Lib.N26_1Fin.cis_eq_exp, mul_comm]
    simp only [he]
    set ψ : Test (Lib.N27_3Fin.Bq F) := ∑ i : s, (q i : ℝ) • distGen (Lib.N27_3Fin.Bq F) i with hψ
    have hm : Measurable fun T : Fld (Lib.N27_3Fin.Bq F) => cis (T ψ) :=
      Lib.N27_1Fin.cis_cont.measurable.comp (measurable_distOn_apply ψ)
    let i : Tst := ⟨F, s, q⟩
    have ht : ∀ h : PlaneField, restrictField (Lib.N27_3Fin.Bq F) (restrictField O h) ψ = h (tst i) := fun h => by
      rw [Lib.N25_2.restrictField_eq hFO, Lib.N25_2.restrictField_eq le_top]
      show h (testIncl O ⊤ (testIncl _ O ψ)) = h (testIncl _ ⊤ ψ)
      congr 1
      exact TestFunction.ext fun z => by
        rw [coe_testIncl le_top, coe_testIncl hFO, coe_testIncl le_top]
    have m2 : Measurable fun T : Fld O => cis (restrictField (Lib.N27_3Fin.Bq F) T ψ) := hm.comp mr2
    have m3 : Measurable fun h : PlaneField => cis (restrictField (Lib.N27_3Fin.Bq F) (restrictField O h) ψ) :=
      m2.comp (mr O)
    rw [integral_map mr2.aemeasurable hm.aestronglyMeasurable, integral_map mr2.aemeasurable hm.aestronglyMeasurable,
      integral_map (mr O).aemeasurable m2.aestronglyMeasurable,
      integral_map (mr O).aemeasurable m2.aestronglyMeasurable,
      integral_map hΦ.aemeasurable m3.aestronglyMeasurable]
    simp only [ht]
    refine resample_char hVW hF (fun z hz => ?_) (hρ _) (h1 i) (h2 i) (h3 i)
    have h4 : z ∈ tsupport (ψ : ℂ → ℝ) := by
      have : (tst i : ℂ → ℝ) = ψ := coe_testIncl le_top _
      rwa [this] at hz
    exact hFO (ψ.tsupport_subset h4)

end CriticalFK.P1180
