import CriticalFK.P1156Limit
import CriticalFK.P1072Mean
import CriticalFK.P1187Value
import CriticalFK.P206GaussianExhaustion
import CriticalFK.P201Window

/-! P1239: the interior means given a record are the pairings with one harmonic function,
measurable in the sample and the point. The kernel is used on each finite union of basic
open sets; these unions cover every compact set, so no partition of unity is needed. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1239
open S10 P801 P1074 LQGMetric IGBlueprint.Lib.N21_2
open IGBlueprint.Lib.N37_4Fin (lapT lapT_apply lgen harmonic_of_gen)
open P1156 (InteriorLaw)

variable {Ω : Type} {𝓛 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]

theorem measurable_cis' : Measurable cis := by unfold cis; fun_prop

theorem norm_cis' (x : ℝ) : ‖cis x‖ = 1 := by rw [cis, Complex.norm_exp_ofReal_mul_I]

/-- A scalar law on a recorded event, as an almost sure identity of conditional characters. -/
theorem char_ae (hL : 𝓛 ≤ mΩ) {A : Set Ω} (hA : MeasurableSet[𝓛] A) {X m v : Ω → ℝ}
    (hX : Measurable X) (hm : Measurable[𝓛] m) (hv : Measurable[𝓛] v)
    (h0 : ∀ᵐ ω ∂P, ω ∈ A → 0 ≤ v ω) (h : ScalarLawOn 𝓛 P A X m v) (t : ℝ) :
    ∀ᵐ ω ∂P, ω ∈ A → (P[fun ω => cis (t * X ω) | 𝓛]) ω =
      charGaussian (t * m ω) (t ^ 2 * v ω) := by
  have hf : Measurable fun ω => cis (t * X ω) := measurable_cis'.comp (hX.const_mul t)
  have hfi : Integrable (fun ω => cis (t * X ω)) P :=
    Integrable.of_bound hf.aestronglyMeasurable 1 (ae_of_all _ fun ω => (norm_cis' _).le)
  set q : Ω → ℂ := A.indicator fun ω => charGaussian (t * m ω) (t ^ 2 * v ω) with hq
  have hqm : Measurable[𝓛] q := by
    refine Measurable.indicator ?_ hA
    exact @Lib.N30_4Fin.measurable_charGaussian Ω 𝓛 _ _ (hm.const_mul t) (hv.const_mul _)
  have hqi : Integrable q P := by
    refine Integrable.of_bound (hqm.mono hL le_rfl).aestronglyMeasurable 1 ?_
    filter_upwards [h0] with ω h0
    by_cases hω : ω ∈ A
    · rw [hq, indicator_of_mem hω]
      exact P202.norm_charGaussian_le _ (mul_nonneg (sq_nonneg t) (h0 hω))
    · rw [hq, indicator_of_notMem hω]; simp
  have h1 : q =ᵐ[P] P[A.indicator fun ω => cis (t * X ω) | 𝓛] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hL (hfi.indicator (hL _ hA))
      (fun s _ _ => hqi.integrableOn) (fun s hs _ => ?_) hqm.stronglyMeasurable.aestronglyMeasurable
    rw [hq, setIntegral_indicator (hL _ hA), setIntegral_indicator (hL _ hA)]
    exact (h _ (hs.inter hA) inter_subset_right t).symm
  filter_upwards [h1, condExp_indicator hfi hA] with ω h1 h2 hω
  rw [h2, indicator_of_mem hω, hq, indicator_of_mem hω] at h1
  exact h1.symm

/-- The value read from countably many numbers. -/
def val (F : ℕ → ℕ → ℝ) (y : ℂ) : ℝ :=
  liminf (fun m => liminf (F (SimpleFunc.nearestPtInd rationalPoint m y)) atTop) atTop

theorem val_eq {W : Window} {F : ℕ → ℕ → ℝ} {v : ℂ → ℝ} (hv : Harmonic (points W) v)
    (hF : ∀ i n : ℕ, Metric.closedBall (rationalPoint i) (1 / (n + 1 : ℝ)) ⊆ points W →
      F i n = v (rationalPoint i)) {y : ℂ} (hy : y ∈ points W) : val F y = v y := by
  have hr : ∀ i, rationalPoint i ∈ points W → liminf (F i) atTop = v (rationalPoint i) := by
    intro i hi
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 W.isOpen _ hi
    refine Tendsto.liminf_eq (tendsto_const_nhds.congr' ?_)
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hr)] with n hn
    exact (hF i n ((Metric.closedBall_subset_ball hn).trans hball)).symm
  have ht : Tendsto (fun m => rationalPoint (SimpleFunc.nearestPtInd rationalPoint m y))
      atTop (𝓝 y) := SimpleFunc.tendsto_nearestPt (e := rationalPoint)
    (P202.denseRange_rationalPoint.closure_range ▸ mem_univ y)
  refine Tendsto.liminf_eq (((hv y hy).1.continuousAt.tendsto.comp ht).congr' ?_)
  filter_upwards [ht.eventually (W.isOpen.mem_nhds hy)] with m hm
  exact (hr _ hm).symm

theorem asTest_lapT {D U : Window} (hD : D ≤ U) (ψ : Test D) :
    asTest U (lapT D ψ) = lapT U (asTest U ψ) := by
  refine TestFunction.ext fun z => ?_
  rw [Lib.N2_3.coe_asTest _ ((lapT D ψ).tsupport_subset.trans hD), lapT_apply, lapT_apply,
    Lib.N2_3.coe_asTest _ (ψ.tsupport_subset.trans hD)]

section Law
variable {U : Window} {E : Set Ω} {h : Ω → Fld U} {W : Ω → Window}

/-- Conditional characters of an interior test. -/
theorem interior_char (hU : Bornology.IsBounded (points U)) (hL : 𝓛 ≤ mΩ) (hh : Measurable h)
    (hE : MeasurableSet[𝓛] E) (hW : Measurable[𝓛] W) (hsub : ∀ᵐ ω ∂P, ω ∈ E → W ω ≤ U)
    (hl : InteriorLaw 𝓛 P U E h W) (φ : Test U) (t : ℝ) :
    ∀ᵐ ω ∂P, ω ∈ E → tsupport φ ⊆ points (W ω) → (P[fun ω => cis (t * h ω φ) | 𝓛]) ω =
      charGaussian (t * (P[fun ω => h ω φ | 𝓛]) ω)
        (t ^ 2 * P201.gv (points (W ω ⊓ U)) φ) := by
  have hA : MeasurableSet[𝓛] {ω | ω ∈ E ∧ tsupport φ ⊆ points (W ω)} :=
    hE.inter (hW (P211.meas_sub_window φ.hasCompactSupport.isCompact))
  have key := char_ae (P := P) hL hA ((measurable_distOn_apply φ).comp hh)
    (stronglyMeasurable_condExp (μ := P) (f := fun ω => h ω φ)).measurable
    ((P201.meas_gv hU φ).comp hW) (ae_of_all _ fun ω _ => P201.gv_nonneg hU inf_le_right φ)
    (fun F hF hFA t => ?_) t
  · exact key.mono fun ω hω h1 h2 => hω ⟨h1, h2⟩
  · refine (hl.char φ F hF hFA t).trans (setIntegral_congr_ae (hL _ hF) ?_)
    filter_upwards [hsub] with ω hs hω
    simp only [Function.comp_apply]
    rw [inf_eq_left.2 (hs (hFA hω).1)]; rfl

/-- On a fixed window the interior means are the values of one distribution. -/
theorem disc_mean (hU : Bornology.IsBounded (points U)) (hL : 𝓛 ≤ mΩ) (hh : Measurable h)
    (hE : MeasurableSet[𝓛] E) (hW : Measurable[𝓛] W) (hsub : ∀ᵐ ω ∂P, ω ∈ E → W ω ≤ U)
    (hl : InteriorLaw 𝓛 P U E h W) {D : Window} (hD : D ≤ U) :
    ∃ g : Ω → Fld D, ∀ φ : Test D, ∀ᵐ ω ∂P, ω ∈ E → D ≤ W ω →
      g ω φ = (P[fun ω => h ω (asTest U φ) | 𝓛]) ω := by
  let _ := standardBorelSpace_distOn D
  let _ : Nonempty (Fld D) := ⟨0⟩
  let H := P206.observe 𝓛
  have hH : Measurable H := P206.measurable_observe hL
  let k : Ω → Fld D := fun ω => restrictField D (h ω)
  have hkφ : ∀ ω (φ : Test D), k ω φ = h ω (asTest U φ) := fun ω φ =>
    Lib.N2_3R.restrictField_apply hD (h ω) φ
  have hk : Measurable k := (Lib.N2_3R.measurable_restrictField hD).comp hh
  let K : Kernel (P206.ObservedSpace Ω 𝓛) (Fld D) := condDistrib k H P
  have hK : ∀ (φ : Test D) (c : ℝ), (P[fun ω => cis (c * h ω (asTest U φ)) | 𝓛]) =ᵐ[P]
      fun ω => ∫ T, cis (c * T φ) ∂K (H ω) := by
    intro φ c
    have hm : StronglyMeasurable (fun T : Fld D => cis (c * T φ)) :=
      (measurable_cis'.comp ((measurable_distOn_apply φ).const_mul c)).stronglyMeasurable
    have hi : Integrable (fun ω => cis (c * k ω φ)) P :=
      Integrable.of_bound (hm.measurable.comp hk).aestronglyMeasurable 1
        (ae_of_all _ fun ω => (norm_cis' _).le)
    have ht := condExp_ae_eq_integral_condDistrib hH hk.aemeasurable hm hi
    change (P[fun ω => cis (c * k ω φ) | MeasurableSpace.comap id 𝓛]) =ᵐ[P]
      fun ω => ∫ T, cis (c * T φ) ∂K (H ω) at ht
    rw [MeasurableSpace.comap_id] at ht
    simpa only [hkφ] using ht
  have hg : ∀ φ : Test D, ∀ᵐ ω ∂P, ω ∈ E → D ≤ W ω → (K (H ω)).map (fun T => T φ) =
      gaussianReal ((P[fun ω => h ω (asTest U φ) | 𝓛]) ω)
        (P201.gv (points (W ω ⊓ U)) (asTest U φ)).toNNReal := by
    intro φ
    filter_upwards [ae_all_iff.2 fun q : ℚ => hK φ q, ae_all_iff.2 fun q : ℚ =>
      interior_char hU hL hh hE hW hsub hl (asTest U φ) q] with ω h1 h2 hω hDW
    refine gaussian_of_rational_chars (measurable_distOn_apply φ) _ _
      (P201.gv_nonneg hU inf_le_right _) fun q => ?_
    rw [← h1 q, h2 q hω]
    rw [Lib.N2_3.coe_asTest φ (φ.tsupport_subset.trans hD)]
    exact φ.tsupport_subset.trans hDW
  refine ⟨fun ω => kernelMean D K (H ω), fun φ => ?_⟩
  obtain ⟨c, hc⟩ := exists_comb_tendsto_all φ
  filter_upwards [ae_all_iff.2 fun j : CoordJ => hg (comb D j),
    ae_all_iff.2 fun n : ℕ => hg (comb D (c n) - φ), hg φ] with ω hC hd hφ hω hDW
  exact kernelMean_test (fun j => ⟨_, _, hC j hω hDW⟩) φ (hφ hω hDW) c hc
    fun n => ⟨_, _, hd n hω hDW⟩

/-- The finite unions of basic open sets. -/
def dW (U : Window) (t : Finset ℕ) : Window := Lib.N4_7Inv.bW t ⊓ U

/-- **The harmonic version of the interior means.** -/
theorem mean_field (hU : Bornology.IsBounded (points U)) (hL : 𝓛 ≤ mΩ) (hh : Measurable h)
    (hE : MeasurableSet[𝓛] E) (hW : Measurable[𝓛] W) (hsub : ∀ᵐ ω ∂P, ω ∈ E → W ω ≤ U)
    (hl : InteriorLaw 𝓛 P U E h W) : ∃ v : Ω → ℂ → ℝ,
      (Measurable fun p : Ω × ℂ => v p.1 p.2) ∧
      (∀ᵐ ω ∂P, ω ∈ E → Harmonic (points (W ω)) (v ω)) ∧
      ∀ φ : Test U, ∀ᵐ ω ∂P, ω ∈ E → tsupport φ ⊆ points (W ω) →
        (P[fun ω => h ω φ | 𝓛]) ω = ∫ z, v ω z * φ z := by
  have hdU : ∀ t, dW U t ≤ U := fun t => inf_le_right
  choose g hg using fun t => disc_mean hU hL hh hE hW hsub hl (hdU t)
  let F : ℕ → ℕ → Ω → ℝ := fun i n => P[fun ω => h ω (probe U i n) | 𝓛]
  have hF : ∀ i n, Measurable (F i n) := fun i n =>
    (stronglyMeasurable_condExp.mono hL).measurable
  -- a test of `U` inside the small window
  have back : ∀ (t : Finset ℕ) (φ : Test U), tsupport φ ⊆ points (dW U t) →
      ⇑(asTest (dW U t) φ) = ⇑φ ∧ asTest U (asTest (dW U t) φ) = φ := fun t φ hs => by
    have e := Lib.N2_3.coe_asTest φ hs
    refine ⟨e, TestFunction.ext fun z => ?_⟩
    rw [Lib.N2_3.coe_asTest _ (by rw [e]; exact φ.tsupport_subset), e]
  have hrep : ∀ᵐ ω ∂P, ω ∈ E → ∀ t, dW U t ≤ W ω → ∃ w : ℂ → ℝ, Harmonic (points (dW U t)) w ∧
      (∀ φ : Test (dW U t), g t ω φ = ∫ z, w z * φ z) ∧
      ∀ y ∈ points (dW U t), val (fun i n => F i n ω) y = w y := by
    filter_upwards [ae_all_iff.2 fun t => ae_all_iff.2 fun q => hg t (lapT _ (lgen (dW U t) q)),
      ae_all_iff.2 fun t => ae_all_iff.2 fun q => hl.harm (asTest U (lgen (dW U t) q)),
      ae_all_iff.2 fun t => ae_all_iff.2 fun i => ae_all_iff.2 fun n =>
        hg t (asTest (dW U t) (probe U i n))] with ω h1 h2 h3 hω t ht
    obtain ⟨w, hw, hr⟩ := harmonic_of_gen le_rfl (g t ω) fun q _ => by
      rw [h1 t q hω ht, asTest_lapT (hdU t)]
      refine h2 t q hω ?_
      rw [Lib.N2_3.coe_asTest _ ((lgen (dW U t) q).tsupport_subset.trans (hdU t))]
      exact (lgen (dW U t) q).tsupport_subset.trans ht
    have hr' : ∀ φ : Test (dW U t), g t ω φ = ∫ z, w z * φ z := fun φ => hr φ φ.tsupport_subset
    refine ⟨w, hw, hr', fun y hy => val_eq hw (fun i n hB => ?_) hy⟩
    obtain ⟨e1, e2⟩ := back t (probe U i n) ((probe_support i n (hB.trans (hdU t))).trans hB)
    have h4 := h3 t i n hω ht
    rw [e2, hr', e1, probe_reads (hdU t) hw i n hB] at h4
    exact h4.symm
  have hcov : ∀ (K : Set ℂ) (V : Window), IsCompact K → K ⊆ points V → V ≤ U →
      ∃ t, K ⊆ points (dW U t) ∧ dW U t ≤ V := fun K V hK hKV hVU => by
    obtain ⟨t, h1, h2⟩ := Lib.N4_7Inv.exists_cover hK V.isOpen hKV
    exact ⟨t, fun z hz => ⟨h1 hz, hVU (hKV hz)⟩, fun z hz => h2 hz.1⟩
  refine ⟨fun ω => val fun i n => F i n ω, ?_, ?_, fun φ => ?_⟩
  · exact P1187.measurable_pick (fun i => Measurable.liminf (hF i))
      fun m => SimpleFunc.measurable _
  · filter_upwards [hrep, hsub] with ω hr hs hω y hy
    obtain ⟨t, h1, h2⟩ := hcov {y} (W ω) isCompact_singleton (singleton_subset_iff.2 hy) (hs hω)
    obtain ⟨w, hw, -, he⟩ := hr hω t h2
    have hy' := singleton_subset_iff.1 h1
    refine (InnerProductSpace.harmonicAt_congr_nhds ?_).1 (hw y hy')
    filter_upwards [(dW U t).isOpen.mem_nhds hy'] with x hx
    exact (he x hx).symm
  · filter_upwards [hrep, hsub, ae_all_iff.2 fun t => hg t (asTest (dW U t) φ)] with ω hr hs h3 hω hφ
    obtain ⟨t, h1, h2⟩ := hcov _ (W ω) φ.hasCompactSupport.isCompact hφ (hs hω)
    obtain ⟨w, hw, hw', he⟩ := hr hω t h2
    obtain ⟨e1, e2⟩ := back t φ h1
    have h4 := h3 t hω h2
    rw [e2, hw', e1] at h4
    rw [← h4]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    by_cases hz : z ∈ tsupport φ
    · simp only [he z (h1 hz)]
    · simp only [image_eq_zero_of_notMem_tsupport hz, mul_zero]

end Law

end CriticalFK.P1239
