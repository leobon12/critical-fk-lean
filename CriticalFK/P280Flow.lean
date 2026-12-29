import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Prod

/-! P280, 6: a real variable which moves monotonically along a flow of a quasi-invariant law has a law equivalent to the Lebesgue measure.
The monotone functions are differences of two logarithmic Laplace transforms. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
namespace CriticalFK.P280

/-- The function and its inverse keep null sets. -/
def KeepsNull (g : ℝ → ℝ) : Prop := ∀ N : Set ℝ, MeasurableSet N → (volume (g ⁻¹' N) = 0 ↔ volume N = 0)

theorem keepsNull {g g' : ℝ → ℝ} (h : ∀ t, HasDerivAt g (g' t) t) (h0 : ∀ t, 0 < g' t) (hs : Function.Surjective g) : KeepsNull g := by
  have hm : StrictMono g := strictMono_of_hasDerivAt_pos h h0
  have hgm : Measurable g := (Differentiable.continuous fun t => (h t).differentiableAt).measurable
  have hd : Measurable g' := by
    have : g' = deriv g := funext fun t => (h t).deriv.symm
    rw [this]; exact measurable_deriv g
  intro N hN
  have h1 := lintegral_image_eq_lintegral_abs_deriv_mul (hgm hN) (fun t _ => (h t).hasDerivWithinAt) hm.injective.injOn (fun _ => 1)
  rw [image_preimage_eq N hs, setLIntegral_one] at h1
  rw [h1]
  simp only [mul_one]
  have hh : Measurable fun x => ENNReal.ofReal |g' x| := (continuous_abs.measurable.comp hd).ennreal_ofReal
  rw [setLIntegral_eq_zero_iff (hgm hN) hh, ae_iff]
  refine Eq.congr (congrArg _ ?_) rfl
  ext t
  simp only [mem_preimage, mem_ofPred_eq, Classical.not_imp, ENNReal.ofReal_eq_zero, not_le]
  exact ⟨fun ht => ⟨ht, abs_pos.2 (h0 t).ne'⟩, fun ht => ht.1⟩

section Laplace
variable {Ω : Type} [MeasurableSpace Ω]

theorem exp_univ {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ᵐ x ∂μ, |f x| ≤ B) :
    integrableExpSet f μ = univ := by
  refine eq_univ_of_forall fun t => ?_
  refine Integrable.of_bound (hf.const_mul t).exp.aestronglyMeasurable (Real.exp (|t| * B)) (hB.mono fun x hx => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
  rw [abs_mul]; gcongr

/-- The derivative of the logarithm of the Laplace transform, its sign, and the growth. -/
theorem cgf_pos {μ : Measure Ω} [IsFiniteMeasure μ] (h0 : μ ≠ 0) {f : Ω → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ᵐ x ∂μ, |f x| ≤ B)
    (hp : ∀ᵐ x ∂μ, 0 < f x) : ∃ d : ℝ → ℝ, (∀ t, HasDerivAt (cgf f μ) (d t) t) ∧ (∀ t, 0 < d t) ∧ Tendsto (cgf f μ) atTop atTop := by
  have hu := exp_univ hf hB
  have hI : ∀ t, Integrable (fun x => Real.exp (t * f x)) μ := fun t => by
    have : t ∈ integrableExpSet f μ := hu ▸ mem_univ t
    exact this
  have hmp : ∀ t, 0 < mgf f μ t := fun t => mgf_pos' h0 (hI t)
  have hne : NeZero μ := ⟨h0⟩
  have hd1 : ∀ t, HasDerivAt (mgf f μ) (μ[fun x => f x * Real.exp (t * f x)]) t := fun t =>
    hasDerivAt_mgf (by rw [hu, interior_univ]; exact mem_univ t)
  have hpos : ∀ t, 0 < μ[fun x => f x * Real.exp (t * f x)] := fun t => by
    have hint : Integrable (fun x => f x * Real.exp (t * f x)) μ := by
      refine ((hI t).const_mul B).mono' (hf.mul (hf.const_mul t).exp).aestronglyMeasurable (hB.mono fun x hx => ?_)
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
      gcongr
    rw [integral_pos_iff_support_of_nonneg_ae (hp.mono fun x hx => (mul_pos hx (Real.exp_pos _)).le) hint]
    refine lt_of_lt_of_le (Measure.measure_univ_pos.2 h0) (le_of_eq ?_)
    refine (measure_congr (eventuallyEqSet_univ.2 (hp.mono fun x hx => ?_))).symm
    exact (mul_pos hx (Real.exp_pos _)).ne'
  refine ⟨_, fun t => (hd1 t).log (hmp t).ne', fun t => div_pos (hpos t) (hmp t), ?_⟩
  -- a set of positive measure where `f ≥ ε`
  obtain ⟨n, hn⟩ : ∃ n : ℕ, μ {x | 1 / ((n : ℝ) + 1) ≤ f x} ≠ 0 := by
    by_contra hc
    push Not at hc
    have h1 := measure_iUnion_null hc
    have h2 : ∀ᵐ x ∂μ, x ∈ ⋃ n : ℕ, {x | 1 / ((n : ℝ) + 1) ≤ f x} := hp.mono fun x hx => by
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hx
      exact mem_iUnion.2 ⟨n, hn.le⟩
    refine h0 (Measure.measure_univ_eq_zero.1 (le_antisymm ?_ bot_le))
    calc μ univ ≤ μ ((⋃ n : ℕ, {x | 1 / ((n : ℝ) + 1) ≤ f x}) ∪ (⋃ n : ℕ, {x | 1 / ((n : ℝ) + 1) ≤ f x})ᶜ) := by rw [union_compl_self]
      _ ≤ _ := (measure_union_le _ _).trans (by rw [h1, zero_add]; exact (ae_iff.1 h2).le)
  set ε : ℝ := 1 / ((n : ℝ) + 1)
  have hε : 0 < ε := by positivity
  set a := μ.real {x | ε ≤ f x} with ha
  have ha0 : 0 < a := ENNReal.toReal_pos hn (measure_ne_top _ _)
  have hlow : ∀ t, 0 ≤ t → Real.log a + t * ε ≤ cgf f μ t := fun t ht => by
    have h1 := measure_ge_le_exp_mul_mgf (X := f) (μ := μ) ε ht (hI t)
    have h2 : a * Real.exp (t * ε) ≤ mgf f μ t := by
      calc a * Real.exp (t * ε) ≤ (Real.exp (-t * ε) * mgf f μ t) * Real.exp (t * ε) := by gcongr
        _ = mgf f μ t * (Real.exp (-t * ε) * Real.exp (t * ε)) := by ring
        _ = mgf f μ t := by rw [← Real.exp_add]; simp
    have h3 := Real.log_le_log (by positivity) h2
    rwa [Real.log_mul ha0.ne' (Real.exp_pos _).ne', Real.log_exp] at h3
  refine tendsto_atTop_mono' _ ((eventually_ge_atTop 0).mono hlow) ?_
  exact tendsto_atTop_add_const_left _ _ (tendsto_id.atTop_mul_const hε)

/-- **Two sides**: positive on the first, negative on the second. -/
theorem ratio_keeps {μ ν : Measure Ω} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμ : μ ≠ 0) (hν : ν ≠ 0) {f : Ω → ℝ} (hf : Measurable f)
    {B : ℝ} (hB : ∀ᵐ x ∂μ, |f x| ≤ B) (hB' : ∀ᵐ x ∂ν, |f x| ≤ B) (hp : ∀ᵐ x ∂μ, 0 < f x) (hn : ∀ᵐ x ∂ν, f x < 0) :
    KeepsNull fun t => cgf f μ t - cgf f ν t := by
  obtain ⟨d, h1, h2, h3⟩ := cgf_pos hμ hf hB hp
  obtain ⟨d', h1', h2', h3'⟩ := cgf_pos hν hf.neg (f := fun x => -f x) (hB'.mono fun x hx => by rwa [abs_neg]) (hn.mono fun x hx => neg_pos.2 hx)
  have e : ∀ t, cgf f ν t = cgf (fun x => -f x) ν (-t) := fun t => by
    unfold cgf mgf; simp only [mul_neg, neg_mul, neg_neg]
  have hd : ∀ t, HasDerivAt (fun t => cgf f μ t - cgf f ν t) (d t + d' (-t)) t := fun t => by
    have h4 : HasDerivAt (fun t => cgf (fun x => -f x) ν (-t)) (d' (-t) * -1) t := (h1' (-t)).comp t (hasDerivAt_neg t)
    simp only [e]
    refine ((h1 t).sub h4).congr_deriv ?_
    ring
  refine keepsNull hd (fun t => add_pos (h2 t) (h2' _)) ?_
  have hc : Continuous fun t => cgf f μ t - cgf f ν t := Differentiable.continuous fun t => (hd t).differentiableAt
  have hmono : StrictMono (cgf f μ) := strictMono_of_hasDerivAt_pos h1 h2
  have hmono' : StrictMono (cgf (fun x => -f x) ν) := strictMono_of_hasDerivAt_pos h1' h2'
  refine hc.surjective ?_ ?_
  · refine tendsto_atTop_mono' _ ((eventually_ge_atTop 0).mono fun t ht => ?_) (tendsto_atTop_add_const_right _ (-cgf f ν 0) h3)
    have : cgf f ν t ≤ cgf f ν 0 := by rw [e, e]; exact hmono'.monotone (by linarith)
    linarith
  · refine tendsto_atBot_mono' _ ((eventually_le_atBot 0).mono fun t ht => ?_)
      (tendsto_atBot_add_const_left _ (cgf f μ 0) (tendsto_neg_atTop_atBot.comp (h3'.comp tendsto_neg_atBot_atTop)))
    have h5 : cgf f μ t ≤ cgf f μ 0 := hmono.monotone ht
    have h6 := e t
    simp only [Function.comp]
    linarith

end Laplace

/-- **The law along a flow.** -/
theorem flow_law {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {T : ℝ → Ω → Ω}
    (hT : Measurable fun p : ℝ × Ω => T p.1 p.2) (h1 : ∀ t, P.map (T t) ≪ P) (h2 : ∀ t, P ≪ P.map (T t)) {τ : Ω → ℝ} (hτ : AEMeasurable τ P)
    {g : Ω → ℝ → ℝ} (hg : ∀ᵐ ω ∂P, ∀ t, τ (T t ω) = g ω t) (hk : ∀ᵐ ω ∂P, KeepsNull (g ω)) :
    P.map τ ≪ volume ∧ volume ≪ P.map τ := by
  have hTt : ∀ t, Measurable (T t) := fun t => hT.comp (measurable_const.prodMk measurable_id)
  set τ' := hτ.mk τ
  have mτ : Measurable τ' := hτ.measurable_mk
  -- the measurable version along the flow
  have hq : ∀ t, ∀ᵐ ω ∂P, τ (T t ω) = τ' (T t ω) := fun t =>
    ae_of_ae_map (hTt t).aemeasurable ((h1 t).ae_le hτ.ae_eq_mk)
  have key : ∀ N : Set ℝ, MeasurableSet N → (P (τ' ⁻¹' N) = 0 ↔ volume N = 0) := by
    intro N hN
    have hE : MeasurableSet {p : ℝ × Ω | τ' (T p.1 p.2) ∈ N} := (mτ.comp hT) hN
    have s1 : ((volume : Measure ℝ).prod P) {p : ℝ × Ω | τ' (T p.1 p.2) ∈ N} = ∫⁻ t, P (T t ⁻¹' (τ' ⁻¹' N)) := Measure.prod_apply hE
    have s2 : ((volume : Measure ℝ).prod P) {p : ℝ × Ω | τ' (T p.1 p.2) ∈ N} = ∫⁻ ω, volume {t | τ' (T t ω) ∈ N} ∂P :=
      Measure.prod_apply_symm hE
    have m1 : Measurable fun t => P (T t ⁻¹' (τ' ⁻¹' N)) := measurable_measure_prodMk_left hE
    have m2 : Measurable fun ω => volume {t | τ' (T t ω) ∈ N} := measurable_measure_prodMk_right hE
    -- sections in `t`
    have hsec : ∀ᵐ ω ∂P, (volume {t | τ' (T t ω) ∈ N} = 0 ↔ volume N = 0) := by
      have h3 : ∀ᵐ ω ∂P, ∀ᵐ t, τ (T t ω) = τ' (T t ω) := by
        have hF : AEMeasurable (fun p : ℝ × Ω => τ (T p.1 p.2)) ((volume : Measure ℝ).prod P) := by
          have qm : Measure.QuasiMeasurePreserving (fun p : ℝ × Ω => T p.1 p.2) ((volume : Measure ℝ).prod P) P := by
            refine ⟨hT, Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_⟩
            rw [Measure.map_apply hT hA, Measure.prod_apply (hT hA)]
            refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun t => ?_)
            have := h1 t h0
            rwa [Measure.map_apply (hTt t) hA] at this
          exact hτ.comp_quasiMeasurePreserving qm
        have h4 : ∀ᵐ p ∂(volume : Measure ℝ).prod P, τ (T p.1 p.2) = τ' (T p.1 p.2) := by
          have qm : Measure.QuasiMeasurePreserving (fun p : ℝ × Ω => T p.1 p.2) ((volume : Measure ℝ).prod P) P := by
            refine ⟨hT, Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_⟩
            rw [Measure.map_apply hT hA, Measure.prod_apply (hT hA)]
            refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun t => ?_)
            have := h1 t h0
            rwa [Measure.map_apply (hTt t) hA] at this
          exact qm.ae hτ.ae_eq_mk
        have h5 : ∀ᵐ p ∂P.prod (volume : Measure ℝ), τ (T p.2 p.1) = τ' (T p.2 p.1) := by
          have := Measure.measurePreserving_swap (μ := P) (ν := (volume : Measure ℝ)) |>.quasiMeasurePreserving.ae h4
          exact this
        exact Measure.ae_ae_of_ae_prod h5
      filter_upwards [h3, hg, hk] with ω h3 h4 h5
      have e : volume {t | τ' (T t ω) ∈ N} = volume (g ω ⁻¹' N) := by
        refine measure_congr (h3.mono fun t ht => propext ?_)
        show τ' (T t ω) ∈ N ↔ g ω t ∈ N
        rw [← ht, h4 t]
      rw [e]; exact h5 N hN
    constructor
    · intro h0
      have h3 : ∫⁻ ω, volume {t | τ' (T t ω) ∈ N} ∂P = 0 := by
        rw [← s2, s1]
        refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun t => ?_)
        have := h1 t h0
        rwa [Measure.map_apply (hTt t) (mτ hN)] at this
      obtain ⟨ω, h4, h5⟩ := (((lintegral_eq_zero_iff m2).1 h3).and hsec).exists
      exact h5.1 h4
    · intro h0
      have h3 : ∫⁻ t, P (T t ⁻¹' (τ' ⁻¹' N)) = 0 := by
        rw [← s1, s2]
        exact lintegral_eq_zero_of_ae_eq_zero (hsec.mono fun ω hω => hω.2 h0)
      obtain ⟨t, h4⟩ := ((lintegral_eq_zero_iff m1).1 h3).exists
      refine h2 t ?_
      rw [Measure.map_apply (hTt t) (mτ hN)]; exact h4
  rw [Measure.map_congr hτ.ae_eq_mk]
  constructor
  · refine Measure.AbsolutelyContinuous.mk fun N hN h0 => ?_
    rw [Measure.map_apply mτ hN]; exact (key N hN).2 h0
  · refine Measure.AbsolutelyContinuous.mk fun N hN h0 => ?_
    rw [Measure.map_apply mτ hN] at h0; exact (key N hN).1 h0

end CriticalFK.P280
