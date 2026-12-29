import CriticalFK.P209Fin
import CriticalFK.P209Pole
import CriticalFK.P201Green

/-! P209: given a wall, the character of the lift is known, and also given the wall and its first layer. The
two identities are written over the walls of the field, with the canonical root. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric LQGMetric
open IGBlueprint hiding Wall
open scoped ENNReal Classical

namespace CriticalFK.P209
open S10 P202

/-- **Measurable sets of physical walls of finite mass.** -/
theorem exists_canon_fin (ha : U6_1a) (hb : U6_1b) (hh : U6_1h) (p : Bool) : ∃ E : ℕ → Set Wall,
    (∀ K, MeasurableSet (E K)) ∧ (∀ K, cam p (Prod.snd ⁻¹' (canon ⁻¹' E K)) < ∞) ∧
    ∀ᵐ x ∂cam p, ∃ K, canon x.2 ∈ E K := by
  let := P206.auxiliary_standardBorel
  let := P206.wall_standardBorel
  let : Nonempty PalmSample := ⟨((reduceField commonPeriod 0, fun _ => none), defaultWall)⟩
  let : SigmaFinite (cam p) := (hb p).1.2.2.2.2.2.1
  obtain ⟨D, -, h1, h2, h3, h4⟩ := exists_fin ha hb hh p
  have hv : ∀ᵐ x ∂cam p, x.2.Valid := (ae_valid hb p).mono fun _ h => h.1
  have hcv : ∀ {W : Wall}, W.Valid → (canon W).Valid := fun {W} hW => by
    refine ⟨hW.1, ?_⟩
    have h := (canon_same hW).2.1
    have hn : ¬ ∀ m, pt (rationalPoint m) ∉ W.side .left := by
      obtain ⟨n, hn⟩ := exists_rp (side_open hW .left) (sides hW .left).connA.nonempty
      exact fun h => h n hn
    exact fun h5 => (side_disj hW .left).le_bot ⟨fpt_mem hn, h5⟩
  have hiff : ∀ K, ∀ᵐ x ∂cam p, (x.2 ∈ D K ↔ canon x.2 ∈ D K) := fun K => hv.mono fun x hx =>
    ⟨h1 K _ _ (canon_same hx) (hcv hx), h1 K _ _ (P208.sameWall_symm (canon_same hx)) hx⟩
  have hm : Measurable fun x : PalmSample => canon x.2 := measurable_canon.comp measurable_snd
  have key : ∀ K, ∃ E : Set Wall, MeasurableSet E ∧ ∀ᵐ x ∂cam p, (x.2 ∈ D K ↔ canon x.2 ∈ E) := by
    intro K
    have h5 : AEMeasurable (fun x : PalmSample => (D K).indicator (1 : Wall → ℝ) (canon x.2)) (cam p) := by
      have h6 : AEMeasurable ((Prod.snd ⁻¹' D K : Set PalmSample).indicator (1 : PalmSample → ℝ)) (cam p) :=
        aemeasurable_one.indicator₀ (h2 K)
      refine h6.congr ?_
      filter_upwards [hiff K] with x hx
      by_cases h : x.2 ∈ D K
      · rw [indicator_of_mem (show x ∈ Prod.snd ⁻¹' D K from h), indicator_of_mem (hx.1 h)]; rfl
      · rw [indicator_of_notMem (show x ∉ Prod.snd ⁻¹' D K from h), indicator_of_notMem fun h7 => h (hx.2 h7)]
    have h6 := P205.aem_descend (f := (D K).indicator (1 : Wall → ℝ)) hm h5
    refine ⟨h6.mk _ ⁻¹' {1}, h6.measurable_mk (measurableSet_singleton 1), ?_⟩
    filter_upwards [ae_of_ae_map hm.aemeasurable h6.ae_eq_mk, hiff K] with x hx hx'
    show _ ↔ h6.mk _ (canon x.2) = 1
    rw [← hx, hx']
    by_cases h : canon x.2 ∈ D K
    · simp [h]
    · simp [h]
  choose E hE hE' using key
  refine ⟨E, hE, fun K => ?_, ?_⟩
  · refine (measure_mono_ae ?_).trans_lt (h3 K)
    filter_upwards [hE' K] with x hx h using hx.2 h
  · filter_upwards [h4, ae_all_iff.2 hE'] with x ⟨K, hK⟩ hx using ⟨K, (hx K).1 hK⟩

/-- The value given the wall. -/
def LB (s : Side) (φ : PlaneTest) (W : Wall) : ℂ :=
  charGaussian (W.datum s * mass φ) (greenCov (points (sw s W)) φ φ)

/-- The value given the wall and the layer. -/
def LP (t : Side) (φ : PlaneTest) (q : Wall × Layer) : ℂ :=
  charGaussian (∫ z, layerMean (sw t q.1) q.2 z * φ z) (greenCov (points (offL (sw t q.1) q.2)) φ φ)

theorem cont_char : Continuous fun q : ℝ × ℝ => charGaussian q.1 q.2 := by unfold charGaussian; fun_prop

theorem measurable_LB (s : Side) (φ : PlaneTest) : Measurable (LB s φ) :=
  cont_char.measurable.comp (((measurable_datum s).mul_const _).prodMk (measurable_green_sw s φ))

theorem measurable_LP (t : Side) (φ : PlaneTest) : Measurable (LP t φ) := by
  have h1 : Measurable fun q : Wall × Layer => (sw t q.1, q.2) :=
    ((measurable_sw t).comp measurable_fst).prodMk measurable_snd
  have h2 : StronglyMeasurable fun q : (Wall × Layer) × ℂ => layerMean (sw t q.1.1) q.1.2 q.2 * φ q.2 :=
    ((measurable_layerMean.comp ((h1.comp measurable_fst).prodMk measurable_snd)).mul
      (φ.continuous.measurable.comp measurable_snd)).stronglyMeasurable
  have h3 : Measurable fun q : Wall × Layer => offL (sw t q.1) q.2 := measurable_offL.comp h1
  have h4 : Measurable fun O : Window => greenCov (points O) φ φ :=
    Lib.N21_2Fin.measurable_greenCov_open (fun D => D.isOpen) (fun _ hK => MoT.S05M2.meas_sub hK) _ _
  exact cont_char.measurable.comp ((h2.integral_prod_right (ν := volume)).measurable.prodMk (h4.comp h3))

/-- One disk: the character against functions of the layer. -/
theorem coupling_id {V : Window} (hV : ZBAdmissible V) {c a b : ℝ} {P : Measure (Fld V × Layer)}
    (hP : TwoValuedCoupling V c a b P) (φ : Test V) {Ψ : Layer → ℂ} (hΨ : Measurable Ψ) (hΨ1 : ∀ A, ‖Ψ A‖ ≤ 1) :
    ∫ x, cis (x.1 φ) * Ψ x.2 ∂P =
      ∫ x, charGaussian (∫ z, layerMean V x.2 z * φ z) (greenCov (points V \ x.2.trace) φ φ) * Ψ x.2 ∂P := by
  have := hP.1
  have hcm : Measurable fun T : Fld V => cis (T φ) :=
    Lib.N27_1Fin.cis_cont.measurable.comp (measurable_distOn_apply φ)
  have hg : Measurable fun q : Layer × Fld V => cis (q.2 φ) * Ψ q.1 := (hcm.comp measurable_snd).mul (hΨ.comp measurable_fst)
  have hgi : ∀ μ : Measure (Layer × Fld V), IsFiniteMeasure μ → Integrable (fun q => cis (q.2 φ) * Ψ q.1) μ := fun μ _ =>
    Integrable.of_bound hg.aestronglyMeasurable 1 (ae_of_all _ fun q => by
      rw [norm_mul, Lib.N27_1Fin.norm_cis_one, one_mul]; exact hΨ1 _)
  have h1 : ∫ x, cis (x.1 φ) * Ψ x.2 ∂P = ∫ q, cis (q.2 φ) * Ψ q.1 ∂(P.map Prod.snd ⊗ₘ fibre V P) := by
    rw [fibre_joint, integral_map measurable_swap.aemeasurable hg.aestronglyMeasurable]; rfl
  have : IsProbabilityMeasure (P.map Prod.snd) := (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
  rw [h1, Measure.integral_compProd (hgi _ inferInstance)]
  have h2 : StronglyMeasurable fun A : Layer => ∫ T, cis (T φ) * Ψ A ∂fibre V P A :=
    StronglyMeasurable.integral_kernel_prod_right' (κ := fibre V P) (f := fun q => cis (q.2 φ) * Ψ q.1) hg.stronglyMeasurable
  rw [integral_map measurable_snd.aemeasurable h2.aestronglyMeasurable]
  refine integral_congr_ae ?_
  filter_upwards [fibre_char hV hP] with x hx
  show ∫ T, cis (T φ) * Ψ x.2 ∂fibre V P x.2 = _
  rw [integral_mul_const, hx φ]

/-- The value given the layer is measurable. -/
theorem measurable_cc (V : Window) (φ : PlaneTest) : Measurable fun A : Layer =>
    charGaussian (∫ z, layerMean V A z * φ z) (greenCov (points (offL V A)) φ φ) := by
  have h1 : Measurable fun A : Layer => (V, A) := measurable_const.prodMk measurable_id
  have h2 : StronglyMeasurable fun q : Layer × ℂ => layerMean V q.1 q.2 * φ q.2 :=
    ((measurable_layerMean.comp ((h1.comp measurable_fst).prodMk measurable_snd)).mul
      (φ.continuous.measurable.comp measurable_snd)).stronglyMeasurable
  have h4 : Measurable fun O : Window => greenCov (points O) φ φ :=
    Lib.N21_2Fin.measurable_greenCov_open (fun D => D.isOpen) (fun _ hK => MoT.S05M2.meas_sub hK) _ _
  exact cont_char.measurable.comp ((h2.integral_prod_right (ν := volume)).measurable.prodMk
    (h4.comp (measurable_offL.comp h1)))

/-- One disk: the identity for the pair of the field and its layer. -/
theorem pair_id (ha : U6_1a) {V : Window} (hD : IsDirichletDomain V) {c : ℝ} (φ : PlaneTest)
    (hs : tsupport (φ : ℂ → ℝ) ⊆ points V) {Ψ : Layer → ℂ} (hΨ : Measurable Ψ) (hΨ1 : ∀ A, ‖Ψ A‖ ≤ 1) :
    ∫ x, cis (x.1 (⟨φ, φ.contDiff, φ.hasCompactSupport, hs⟩ : Test V)) * Ψ x.2 ∂pairLaw V c =
      ∫ x, charGaussian (∫ z, layerMean V x.2 z * φ z) (greenCov (points (offL V x.2)) φ φ) * Ψ x.2 ∂pairLaw V c := by
  refine (coupling_id (admissible_of_dirichlet hD) (pair_coupling ha hD c) _ hΨ hΨ1).trans ?_
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  show _ = charGaussian _ (greenCov (points (offL V x.2)) φ φ) * _
  rw [points_offL]; rfl

/-- One disk: an integral over the pair as an integral over the field on the plane. -/
theorem pull (ha : U6_1a) {V : Window} (hD : IsDirichletDomain V) {c : ℝ} {Q : Measure PlaneField}
    (hQ : Q.map (restrictField V) = gffLaw V fun _ => c) {f : Fld V × Layer → ℂ} (hf : Measurable f) :
    ∫ x, f x ∂pairLaw V c = ∫ k, f (restrictField V k, tv V c (restrictField V k)) ∂Q := by
  have mr : Measurable (restrictField (U := ⊤) V) := Lib.N2_3R.measurable_restrictField le_top
  have hm := measurable_pair ha hD c
  have hm1 : Measurable fun T : Fld V => f (T, tv V c T) := hf.comp hm
  unfold pairLaw
  rw [integral_map hm.aemeasurable hf.aestronglyMeasurable, ← hQ,
    integral_map mr.aemeasurable hm1.aestronglyMeasurable]

/-- One disk: the identity over the field on the plane. -/
theorem one_id (ha : U6_1a) {V : Window} (hD : IsDirichletDomain V) {c : ℝ} {Q : Measure PlaneField}
    (hQ : Q.map (restrictField V) = gffLaw V fun _ => c) (φ : PlaneTest) (hs : tsupport (φ : ℂ → ℝ) ⊆ points V)
    {Ψ : Layer → ℂ} (hΨ : Measurable Ψ) (hΨ1 : ∀ A, ‖Ψ A‖ ≤ 1) :
    ∫ k, cis (k φ) * Ψ (tv V c (restrictField V k)) ∂Q =
      ∫ k, charGaussian (∫ z, layerMean V (tv V c (restrictField V k)) z * φ z)
        (greenCov (points (offL V (tv V c (restrictField V k)))) φ φ) * Ψ (tv V c (restrictField V k)) ∂Q := by
  let φ' : Test V := ⟨φ, φ.contDiff, φ.hasCompactSupport, hs⟩
  have e1 : ∀ k : PlaneField, restrictField V k φ' = k φ := fun k => by
    rw [Lib.N2_3R.restrictField_apply le_top]
    exact congrArg k (Lib.N2_3.asTest_self (U := ⊤) φ)
  have hg1 : Measurable fun x : Fld V × Layer => cis (x.1 φ') * Ψ x.2 :=
    (Lib.N27_1Fin.cis_cont.measurable.comp ((measurable_distOn_apply φ').comp measurable_fst)).mul
      (hΨ.comp measurable_snd)
  have hg0 := measurable_cc V φ
  have hg2 : Measurable fun x : Fld V × Layer => charGaussian (∫ z, layerMean V x.2 z * φ z)
      (greenCov (points (offL V x.2)) φ φ) * Ψ x.2 := (hg0.comp measurable_snd).mul (hΨ.comp measurable_snd)
  have h3 := (pull ha hD hQ hg1).symm.trans ((pair_id ha hD (c := c) φ hs hΨ hΨ1).trans (pull ha hD hQ hg2))
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun k => ?_)) h3
  show _ = cis (restrictField V k φ') * _
  rw [e1]

section
variable (ha : U6_1a) (hb : U6_1b) (p : Bool) {E : Set Wall} (hE : MeasurableSet E)
  (hfin : cam p (Prod.snd ⁻¹' E) < ∞)
include ha hb hE hfin

/-- **The identity given the wall and its layer**, over the coupling. -/
theorem layer_id (t : Side) {φ : PlaneTest} (hφ : ∀ W ∈ E, tsupport (φ : ℂ → ℝ) ⊆ points (sw t W))
    {Ψ : Wall × Layer → ℂ} (hΨ : Measurable Ψ) (hΨ1 : ∀ q, ‖Ψ q‖ ≤ 1) :
    ∫ x in Prod.snd ⁻¹' E, cis (liftAtWall x.1.1 x.2 φ) * Ψ (x.2, lay t (x.2, liftAtWall x.1.1 x.2)) ∂cam p =
      ∫ x in Prod.snd ⁻¹' E, LP t φ (x.2, lay t (x.2, liftAtWall x.1.1 x.2)) *
        Ψ (x.2, lay t (x.2, liftAtWall x.1.1 x.2)) ∂cam p := by
  have := jl_finite hfin
  have hl := measurable_lay ha t
  have hql : Measurable fun y : Wall × PlaneField => (y.1, lay t y) := measurable_fst.prodMk hl
  have hcm : Measurable fun T : PlaneField => cis (T φ) :=
    Lib.N27_1Fin.cis_cont.measurable.comp (measurable_distOn_apply φ)
  let F : Wall × PlaneField → ℂ := fun y => cis (y.2 φ) * Ψ (y.1, lay t y)
  let F' : Wall × PlaneField → ℂ := fun y => LP t φ (y.1, lay t y) * Ψ (y.1, lay t y)
  have hF : Measurable F := (hcm.comp measurable_snd).mul (hΨ.comp hql)
  have hF' : Measurable F' := ((measurable_LP t φ).comp hql).mul (hΨ.comp hql)
  have e : ∀ {g : Wall × PlaneField → ℂ}, Measurable g →
      ∫ x in Prod.snd ⁻¹' E, g (x.2, liftAtWall x.1.1 x.2) ∂cam p = ∫ y, g y ∂((jl p E).fst ⊗ₘ lk p E) := by
    intro g hg
    rw [lk_joint, jl, integral_map (aem_pair hb p).restrict hg.aestronglyMeasurable]
  refine (e hF).trans (Eq.trans ?_ (e hF').symm)
  have hpole : ∀ᵐ W ∂(jl p E).fst, pole ∉ W.loop.trace := by
    have := P206.palm_standardBorel
    have := P206.wall_standardBorel
    have := P206.auxiliary_standardBorel
    have : Nonempty PalmSample := ⟨((Quot.mk _ 0, fun _ => none), defaultWall)⟩
    have : IsFiniteMeasure ((cam p).restrict (Prod.snd ⁻¹' E)) := ⟨by rwa [Measure.restrict_apply_univ]⟩
    rw [jl_fst hb]
    exact ae_map_of measurable_snd (ae_restrict_of_ae (ae_no_pole ha hb p))
  have hEae : ∀ᵐ W ∂(jl p E).fst, W ∈ E := by
    rw [jl_fst hb]
    refine (ae_map_iff measurable_snd.aemeasurable hE).2 ?_
    exact ae_restrict_mem (measurable_snd hE)
  have hint : ∀ᵐ W ∂(jl p E).fst, ∫ k, F (W, k) ∂lk p E W = ∫ k, F' (W, k) ∂lk p E W ∧
      ∀ᵐ k ∂lk p E W, ‖F' (W, k)‖ ≤ 1 := by
    filter_upwards [side_law hb p hE hfin t, hpole, hEae] with W hW hp hWE
    set V := sideWindow W t with hVdef
    have hD : IsDirichletDomain V := side_dirichlet hW.1 hp t
    have hs := hφ W hWE
    rw [sw_eq hW.1] at hs
    have h3 := one_id ha hD hW.2 φ hs (Ψ := fun A => Ψ (W, A))
      (hΨ.comp (measurable_const.prodMk measurable_id)) fun A => hΨ1 _
    refine ⟨?_, ae_of_all _ fun k => ?_⟩
    · refine Eq.trans (integral_congr_ae (ae_of_all _ fun k => ?_)) (h3.trans (integral_congr_ae (ae_of_all _ fun k => ?_)))
      · show cis (k φ) * Ψ (W, lay t (W, k)) = cis (k φ) * Ψ (W, tv V (W.datum t) (restrictField V k))
        rw [lay_eq hW.1]
      · show _ = LP t φ (W, lay t (W, k)) * Ψ (W, lay t (W, k))
        unfold LP
        simp only [lay_eq hW.1, sw_eq hW.1]
        rfl
    · show ‖LP t φ (W, lay t (W, k)) * Ψ (W, lay t (W, k))‖ ≤ 1
      rw [norm_mul]
      refine mul_le_one₀ ?_ (norm_nonneg _) (hΨ1 _)
      unfold LP
      refine norm_charGaussian_le _ ?_
      simp only [sw_eq hW.1]
      exact P201.Adm.gv_nonneg (admissible_of_dirichlet hD) (offL_le V _) ⟨φ, φ.contDiff, φ.hasCompactSupport, hs⟩
  have hFi : Integrable F ((jl p E).fst ⊗ₘ lk p E) := Integrable.of_bound hF.aestronglyMeasurable 1
    (ae_of_all _ fun y => by
      show ‖cis _ * _‖ ≤ 1
      rw [norm_mul, Lib.N27_1Fin.norm_cis_one, one_mul]; exact hΨ1 _)
  have hF'i : Integrable F' ((jl p E).fst ⊗ₘ lk p E) := Integrable.of_bound hF'.aestronglyMeasurable 1
    (Measure.ae_compProd_of_ae_ae (measurableSet_le hF'.norm measurable_const) (hint.mono fun W h => h.2))
  rw [Measure.integral_compProd hFi, Measure.integral_compProd hF'i]
  exact integral_congr_ae (hint.mono fun W h => h.1)

omit ha in
/-- **The identity given the wall**, over the coupling. -/
theorem base_id (s : Side) {φ : PlaneTest} (hφ : ∀ W ∈ E, tsupport (φ : ℂ → ℝ) ⊆ points (sw s W))
    {Ψ : Wall → ℂ} (hΨ : Measurable Ψ) (hΨ1 : ∀ q, ‖Ψ q‖ ≤ 1) :
    ∫ x in Prod.snd ⁻¹' E, cis (liftAtWall x.1.1 x.2 φ) * Ψ x.2 ∂cam p =
      ∫ x in Prod.snd ⁻¹' E, LB s φ x.2 * Ψ x.2 ∂cam p := by
  have := jl_finite hfin
  have hcm : Measurable fun T : PlaneField => cis (T φ) :=
    Lib.N27_1Fin.cis_cont.measurable.comp (measurable_distOn_apply φ)
  let F : Wall × PlaneField → ℂ := fun y => cis (y.2 φ) * Ψ y.1
  have hF : Measurable F := (hcm.comp measurable_snd).mul (hΨ.comp measurable_fst)
  have h1 : ∫ x in Prod.snd ⁻¹' E, F (x.2, liftAtWall x.1.1 x.2) ∂cam p = ∫ y, F y ∂((jl p E).fst ⊗ₘ lk p E) := by
    rw [lk_joint, jl, integral_map (aem_pair hb p).restrict hF.aestronglyMeasurable]
  have hEae : ∀ᵐ W ∂(jl p E).fst, W ∈ E := by
    rw [jl_fst hb]
    refine (ae_map_iff measurable_snd.aemeasurable hE).2 ?_
    exact ae_restrict_mem (measurable_snd hE)
  refine h1.trans ?_
  have hFi : Integrable F ((jl p E).fst ⊗ₘ lk p E) := Integrable.of_bound hF.aestronglyMeasurable 1
    (ae_of_all _ fun y => by
      show ‖cis _ * _‖ ≤ 1
      rw [norm_mul, Lib.N27_1Fin.norm_cis_one, one_mul]; exact hΨ1 _)
  rw [Measure.integral_compProd hFi]
  have h2 : ∫ W, ∫ k, F (W, k) ∂lk p E W ∂(jl p E).fst = ∫ W, LB s φ W * Ψ W ∂(jl p E).fst := by
    refine integral_congr_ae ?_
    filter_upwards [side_one hb p hE hfin s φ, hEae] with W hW hWE
    show ∫ k, cis (k φ) * Ψ W ∂lk p E W = _
    rw [integral_mul_const, hW (hφ W hWE)]
    rfl
  have h3 : Measurable fun W => LB s φ W * Ψ W := (measurable_LB s φ).mul hΨ
  rw [h2, jl_fst hb, integral_map measurable_snd.aemeasurable h3.aestronglyMeasurable]
end

end CriticalFK.P209
