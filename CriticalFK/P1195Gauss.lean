import CriticalFK.P1195Ring
import CriticalFK.P1195Stage
import IGBlueprint.Lib.N37_4FinGau

/-! P1195: a field with the law which is prescribed by one revealed layer, read in an
annulus below the circle through a chart of the outer side of a cell: after subtraction
of the mean all modes are small. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory Metric IGBlueprint
open scoped Classical ENNReal ContDiff
namespace CriticalFK.P1195
open S10 P201 P205 P206 P1194 IGBlueprint.Lib.N79_1Cmn
open IGBlueprint.Lib.N37_4Fin (Gau dev dev_memLp dev_mean dev_var measurable_dev)

/-- One event of full measure for a countable family with geometrically small second moments. -/
theorem uniform_meas {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {ι : Type} [Countable ι]
    {X : ℕ → ι → Ω → ℝ} (hXm : ∀ k p, Measurable (X k p)) {v : ι → ℝ} (hv : ∀ p, 0 < v p)
    (hs : Summable fun p => (v p ^ 2)⁻¹) {A : ℝ}
    (hcov : ∀ᶠ k in atTop, ∀ p, ∫⁻ x, ENNReal.ofReal (X k p x ^ 2) ∂μ ≤
      ENNReal.ofReal (A * (1 / 2) ^ k)) :
    ∀ᵐ x ∂μ, ∃ s : ℕ → ℝ, Tendsto s atTop (𝓝 0) ∧ ∀ᶠ k in atTop, ∀ p, |X k p x| ≤ s k * v p := by
  let w : ι → ℝ := fun p => (v p ^ 2)⁻¹
  have hw0 (p) : 0 < w p := by have := hv p; dsimp only [w]; positivity
  let F : ℕ → Ω → ℝ≥0∞ := fun k h => ∑' p, ENNReal.ofReal (w p * X k p h ^ 2)
  have hFt (k p) : Measurable fun h => ENNReal.ofReal (w p * X k p h ^ 2) :=
    (((hXm k p).pow_const 2).const_mul _).ennreal_ofReal
  have hFm (k) : Measurable (F k) := Measurable.tsum fun p => hFt k p
  let C : ℝ≥0∞ := (∑' p, ENNReal.ofReal (w p)) * ENNReal.ofReal A
  have hC : C ≠ ⊤ := ENNReal.mul_ne_top (hs.tsum_ofReal_ne_top) ENNReal.ofReal_ne_top
  have hint : ∀ᶠ k in atTop, ∫⁻ h, F k h ∂μ ≤ C * ((2 : ℝ≥0∞)⁻¹) ^ k := by
    filter_upwards [hcov] with k hk
    have e : (ENNReal.ofReal ((1 / 2 : ℝ) ^ k)) = ((2 : ℝ≥0∞)⁻¹) ^ k := by
      rw [ENNReal.ofReal_pow (by norm_num), one_div, ENNReal.ofReal_inv_of_pos two_pos,
        ENNReal.ofReal_ofNat]
    rw [lintegral_tsum fun p => (hFt k p).aemeasurable]
    calc _ ≤ ∑' p, ENNReal.ofReal (w p) * (ENNReal.ofReal A * ((2 : ℝ≥0∞)⁻¹) ^ k) := by
          refine ENNReal.tsum_le_tsum fun p => ?_
          simp only [ENNReal.ofReal_mul (hw0 p).le]
          rw [lintegral_const_mul _ ((hXm k p).pow_const 2).ennreal_ofReal, ← e,
            ← ENNReal.ofReal_mul' (by positivity)]
          exact mul_le_mul_right (hk p) _
      _ = _ := by rw [ENNReal.tsum_mul_right, mul_assoc]
  have hfin : ∀ᶠ k in atTop, ∀ᵐ h ∂μ, F k h < ⊤ := by
    filter_upwards [hint] with k hk
    refine ae_lt_top (hFm k) (ne_top_of_le_ne_top (ENNReal.mul_ne_top hC ?_) hk)
    exact ENNReal.pow_ne_top (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hfin
  have hfin' : ∀ᵐ h ∂μ, ∀ k, N ≤ k → F k h < ⊤ :=
    ae_all_iff.2 fun k => by
      by_cases hk : N ≤ k
      · filter_upwards [hN k hk] with h hh _ using hh
      · exact Eventually.of_forall fun _ h => absurd h hk
  have hlim : ∀ᵐ h ∂μ, Tendsto (fun k => √(F k h).toReal) atTop (𝓝 0) := by
    refine Lib.N25_5BankDyadic.ae_tendsto_zero_of_geometric_sq
      (fun k => (hFm k).ennreal_toReal.sqrt.aemeasurable) hC ?_
    filter_upwards [hint] with k hk
    refine (lintegral_mono fun h => ?_).trans hk
    dsimp only
    rw [Real.sq_sqrt ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_toReal_le
  filter_upwards [hfin', hlim] with h h1 h2
  refine ⟨_, h2, ?_⟩
  filter_upwards [eventually_ge_atTop N] with k hk p
  have h3 : ENNReal.ofReal (w p * X k p h ^ 2) ≤ F k h :=
    ENNReal.le_tsum (f := fun p => ENNReal.ofReal (w p * X k p h ^ 2)) p
  have h4 := (ENNReal.ofReal_le_iff_le_toReal (h1 k hk).ne).1 h3
  have hvp := hv p
  have h5 : X k p h ^ 2 ≤ (F k h).toReal * v p ^ 2 := by
    have h6 : w p = (v p ^ 2)⁻¹ := rfl
    rwa [h6, inv_mul_le_iff₀ (by positivity), mul_comm] at h4
  change |X k p h| ≤ _
  rw [← Real.sqrt_sq hvp.le, ← Real.sqrt_mul ENNReal.toReal_nonneg]
  exact Real.abs_le_sqrt h5

/-- The Green variance of a test which vanishes on an open set. -/
theorem gv_off {U W : Window} (hU : Bornology.IsBounded (points U)) (hW : W ≤ U) {φ : Test U}
    (h : ∀ z ∈ points W, φ z = 0) : gv (W : Set ℂ) φ ≤ 0 := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨f, hf, h1⟩ := dual_ge hU hW φ hε
  have h2 : ∫ z, f z * φ z = 0 := by
    refine integral_eq_zero_of_ae (ae_of_all _ fun z => ?_)
    show f z * φ z = 0
    by_cases hz : z ∈ points W
    · rw [h z hz, mul_zero]
    · have : f z = 0 := by
        by_contra hne
        exact hz (hf.2.2 (subset_tsupport f hne))
      rw [this, zero_mul]
  have h3 := energy_nonneg (W : Set ℂ) f
  rw [h2] at h1
  linarith

/-- The window minus the closure of a cell. -/
def rest (U W : Window) : Window := ⟨points U ∩ (closure (points W))ᶜ,
  U.isOpen.inter isClosed_closure.isOpen_compl⟩

section
variable {U W : Window} (hU : Bornology.IsBounded (points U)) (hWU : W ≤ U)
  {F : ℂ → ℂ} (hd : DifferentiableOn ℂ F (points (ann 0))) (hi : InjOn F (points (ann 0)))
  (hF : F '' points (ann 0) = (closure (points W))ᶜ)
  {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hFU : MapsTo F (points (ann r)) (points U))
include hU hd hi hF hr0 hr1 hFU

omit hU hr1 hFU hd hi in
theorem ann_sub : points (ann r) ⊆ points (ann 0) := fun _ hz => ⟨hr0.trans_lt hz.1, hz.2⟩

omit hr1 hFU hr0 hd in
theorem in_ann {y : ℂ} (hy : y ∈ (closure (points W))ᶜ) :
    Function.invFunOn F (points (ann 0)) y ∈ points (ann 0) ∧
      F (Function.invFunOn F (points (ann 0)) y) = y := by
  rw [← hF] at hy
  exact ⟨Function.invFunOn_mem hy, Function.invFunOn_eq hy⟩

omit hU hr1 hFU hr0 hd hF in
theorem inv_left {z : ℂ} (hz : z ∈ points (ann 0)) : Function.invFunOn F (points (ann 0)) (F z) = z :=
  hi.leftInvOn_invFunOn hz

/-- The inverse of the chart, on the window minus the cell. -/
theorem rest_chart : Chart (rest U W) (Function.invFunOn F (points (ann 0))) := by
  have hsub : points (rest U W) ⊆ F '' points (ann 0) := fun y hy => by rw [hF]; exact hy.2
  have hdi : DifferentiableOn ℂ (Function.invFunOn F (points (ann 0))) (F '' points (ann 0)) :=
    SmallGammaGeodesics.CC.differentiableOn_leftInv (ann 0).isOpen hd hi fun z hz => inv_left hi hz
  refine ⟨adm (hU.subset fun y hy => hy.1), hdi.mono hsub, fun y hy y' hy' h => ?_, fun y hy => ?_,
    max r (1 / 2), by positivity, max_lt hr1 (by norm_num), fun z hz => ?_⟩
  · rw [← (in_ann hU hi hF hy.2).2, ← (in_ann hU hi hF hy'.2).2, h]
  · exact mem_ball_zero_iff.2 (in_ann hU hi hF hy.2).1.2
  · have hzr : z ∈ points (ann r) := ⟨(le_max_left _ _).trans_lt hz.1, hz.2⟩
    have hz0 := ann_sub hF hr0 hzr
    exact ⟨F z, ⟨hFU hzr, by rw [← hF]; exact mem_image_of_mem F hz0⟩, inv_left hi hz0⟩

/-- What the pulled back field reads. -/
theorem read_out : ∃ P : Test (ann r) → Test U,
    (∀ (T : Fld U) φ, pullAdd (ann r) F (fun _ => 0) T φ = T (P φ)) ∧
    (∀ φ y, y ∉ F '' points (ann r) → P φ y = 0) ∧
    ∀ φ, ∀ z ∈ points (ann r), P φ (F z) =
      ‖deriv (Function.invFunOn F (points (ann 0))) (F z)‖ ^ 2 * φ z := by
  have hs := ann_sub (F := F) hF hr0
  have hd' := hd.mono hs
  have hi' := hi.mono hs
  obtain ⟨P, h1, -, h3⟩ := Lib.PlaneTurn.pullAdd_formula_with_testValues hd' hi' hFU
  refine ⟨P, fun T φ => ?_, fun φ y hy => ?_, fun φ z hz => ?_⟩
  · rw [h3 _ continuousOn_const]; simp
  · rw [h1, indicator_of_notMem hy]
  · rw [h1, indicator_of_mem (mem_image_of_mem F hz)]
    have e : Function.invFunOn F (points (ann r)) =ᶠ[𝓝 (F z)] Function.invFunOn F (points (ann 0)) := by
      filter_upwards [(SmallGammaGeodesics.CC.isOpen_image_conf (ann r).isOpen hd' hi').mem_nhds
        (mem_image_of_mem F hz)] with y hy
      obtain ⟨w, hw, rfl⟩ := hy
      rw [inv_left hi (hs hw), hi'.leftInvOn_invFunOn hw]
    rw [e.deriv_eq, hi'.leftInvOn_invFunOn hz]

include hWU in
/-- **One fixed layer**: almost surely all modes are small. -/
theorem ring_event {N : Window} (hN : N ≤ U) (hNW : ∀ z ∈ points N, z ∉ frontier (points W))
    {m : ℂ → ℝ} (hm : LocallyIntegrableOn m (points U)) {κ : Measure (Fld U)} [IsProbabilityMeasure κ]
    (hκ : Chars κ m N) :
    ∀ᵐ T ∂κ, EvA r (pullAdd (ann r) F (fun _ => 0) (T - regular U m)) := by
  have hc := rest_chart hU hd hi hF hr0 hr1 hFU
  obtain ⟨P, hP1, hP2, hP3⟩ := read_out hU hd hi hF hr0 hr1 hFU
  have hG : Gau N κ id (regular U m) := fun φ => by
    rw [Lib.N25_2.regular_apply hm]; exact hκ φ
  have hUa := adm hU
  have hreg : ∀ y ∈ F '' points (ann r), y ∈ points (rest U W) := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨hFU hz, by rw [← hF]; exact mem_image_of_mem F (ann_sub hF hr0 hz)⟩
  refine ae_all_iff.2 fun L => ?_
  have hs : Summable fun p : Freq × Bool => ((wt p.1 ^ 3) ^ 2)⁻¹ := by
    have h2 := summable_wt.mul_of_nonneg (g := fun _ : Bool => (1 : ℝ)) (Summable.of_finite)
      (fun q => by have := wt_pos q; positivity) (fun _ => zero_le_one)
    refine h2.congr fun p => ?_
    rw [mul_one, ← pow_mul]
  let X : ℕ → Freq × Bool → Fld U → ℝ := fun k p => dev id (regular U m) (P (modeA r L k p.1 p.2))
  have hcov : ∀ᶠ k in atTop, ∀ p : Freq × Bool, ∫⁻ T, ENNReal.ofReal (X k p T ^ 2) ∂κ ≤
      ENNReal.ofReal ((64 * Real.pi ^ 2 * ((L : ℝ) + 1) ^ 3) * (1 / 2) ^ k) := by
    have hw0 : Tendsto (fun k => 4 * ((L : ℝ) + 1) * sleeveWidth k) atTop (𝓝 0) := by
      simpa using width_tendsto.const_mul (4 * ((L : ℝ) + 1))
    have hrim : ∀ᶠ k in atTop, rim (4 * ((L : ℝ) + 1) * sleeveWidth k) ⊆ points (ann r) := by
      have h1 : Tendsto (fun k => Real.exp (-(4 * ((L : ℝ) + 1) * sleeveWidth k))) atTop (𝓝 1) := by
        have h := (Real.continuous_exp.tendsto _).comp hw0.neg
        simpa only [Function.comp_def, neg_zero, Real.exp_zero] using h
      filter_upwards [h1.eventually (lt_mem_nhds hr1)] with k hk z hz
      exact ⟨hk.trans hz.1, hz.2⟩
    filter_upwards [collar_rim L, collar_ann hr1 L, hrim] with k hk hkA hkr p
    have hw := width_pos k
    set φ := P (modeA r L k p.1 p.2) with hφ
    have hmem : MemLp (X k p) 2 κ := dev_memLp hUa hN measurable_id hG φ
    have hvar : ∫ T, X k p T ^ 2 ∂κ = gv (N : Set ℂ) φ := by
      rw [← variance_of_integral_eq_zero hmem.aemeasurable (dev_mean hUa hN measurable_id hG φ)]
      exact dev_var hUa hN measurable_id hG φ
    rw [← ofReal_integral_eq_lintegral_ofReal hmem.integrable_sq (ae_of_all _ fun _ => sq_nonneg _),
      hvar]
    refine ENNReal.ofReal_le_ofReal ?_
    have hin : W ≤ U := hWU
    have hrest : rest U W ≤ U := fun z hz => hz.1
    have hdis : Disjoint (W : Set ℂ) (rest U W : Set ℂ) :=
      disjoint_left.2 fun z h1 h2 => h2.2 (subset_closure h1)
    have hNc : N ≤ W ⊔ rest U W := fun z hz => by
      by_cases h1 : z ∈ closure (points W)
      · refine Or.inl ?_
        by_contra h2
        exact hNW z hz ⟨h1, fun h3 => h2 (interior_subset h3)⟩
      · exact Or.inr ⟨hN hz, h1⟩
    have h1 : gv (N : Set ℂ) φ ≤ gv (W : Set ℂ) φ + gv (rest U W : Set ℂ) φ := by
      rw [← gv_union hU hdis hin hrest]
      exact gv_mono hU (W' := W ⊔ rest U W) hNc (sup_le hin hrest) φ
    have h2 : gv (W : Set ℂ) φ ≤ 0 := gv_off hU hin fun z hz => hP2 _ _ fun h =>
      (hreg z h).2 (subset_closure hz)
    have hcoe : ∀ y, y ∉ points (rest U W) → φ y = 0 := fun y hy => hP2 _ _ fun h => hy (hreg y h)
    have hpull : ⇑φ = Lib.N79_1Cmn.pull (rest U W) (Function.invFunOn F (points (ann 0))) (modeF L k p.1 p.2) := by
      funext y
      unfold pull
      by_cases hy : y ∈ points (rest U W)
      · rw [indicator_of_mem hy]
        obtain ⟨h3, h4⟩ := in_ann hU hi hF hy.2
        set z := Function.invFunOn F (points (ann 0)) y with hz
        by_cases hzr : z ∈ points (ann r)
        · have h5 := hP3 (modeA r L k p.1 p.2) z hzr
          rw [h4, modeA_coe hkA] at h5
          rw [hφ, h5, mul_comm]
        · rw [modeF_off (fun h => hzr (hkA h)), zero_mul]
          refine hP2 _ _ ?_
          rintro ⟨w, hw', he⟩
          refine hzr ?_
          rw [hz, ← he, inv_left hi (ann_sub hF hr0 hw')]; exact hw'
      · rw [indicator_of_notMem hy, hcoe y hy]
    have htest : ∃ χ : Test (rest U W), ⇑χ = ⇑φ := by
      have hcK : collar L k ⊆ Function.invFunOn F (points (ann 0)) '' points (rest U W) := fun z hz =>
        ⟨F z, hreg _ (mem_image_of_mem F (hkA hz)), inv_left hi (ann_sub hF hr0 (hkA hz))⟩
      obtain ⟨t1, t2, t3⟩ := pull_test hc.diff hc.inj (modeF_smooth L k p.1 p.2) (collar_compact L k)
        (fun z hz => modeF_off hz _ _) hcK
      exact ⟨⟨_, t1, t2, t3.trans (back_sub hcK)⟩, hpull.symm⟩
    obtain ⟨χ, hχ⟩ := htest
    have h3 : gv (rest U W : Set ℂ) φ ≤ (64 * Real.pi ^ 2 * ((L : ℝ) + 1) ^ 3) * (1 / 2) ^ k := by
      have h4 := cov_rim hc (t := 4 * ((L : ℝ) + 1) * sleeveWidth k) (by positivity) (fun z hz =>
        ⟨F z, hreg _ (mem_image_of_mem F (hkr hz)), inv_left hi (ann_sub hF hr0 (hkr hz))⟩)
        (inv_nonneg.2 hw.le) (fun z hz => modeF_off (fun h => hz (hk h)) p.1 p.2)
        (modeF_le L k p.1 p.2) (χ := χ) (hχ.trans hpull)
      rw [hχ] at h4
      refine h4.trans_eq ?_
      have e : (sleeveWidth k)⁻¹ ^ 2 * ((4 * ((L : ℝ) + 1) * sleeveWidth k) ^ 2 *
          (4 * ((L : ℝ) + 1) * sleeveWidth k * (2 * Real.pi)) * (2 * Real.pi)) =
          256 * Real.pi ^ 2 * ((L : ℝ) + 1) ^ 3 * sleeveWidth k := by
        field_simp
        ring
      rw [e, P206.sleeveWidth_eq]
      ring
    linarith
  filter_upwards [uniform_meas (X := X) (fun k p => measurable_dev measurable_id _)
    (v := fun p => wt p.1 ^ 3) (fun p => pow_pos (wt_pos _) 3) hs hcov] with T hT j
  obtain ⟨s, hs0, hs⟩ := hT
  obtain ⟨n, hn⟩ := eventually_atTop.1
    (hs.and (hs0.eventually_lt_const (show (0 : ℝ) < ((j : ℝ) + 1)⁻¹ by positivity)))
  refine ⟨n, fun k hk q b => ?_⟩
  have h1 := (hn k hk).1 (q, b)
  have h2 : pullAdd (ann r) F (fun _ => 0) (T - regular U m) (modeA r L k q b) = X k (q, b) T := by
    rw [hP1]; rfl
  rw [h2]
  exact h1.trans (mul_le_mul_of_nonneg_right (hn k hk).2.le (pow_pos (wt_pos q) 3).le)

end
end CriticalFK.P1195
