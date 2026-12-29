import CriticalFK.P1136Mean
import CriticalFK.P1136Abs
import CriticalFK.P1073Kernels

/-! P1136: composition of the ordinary kernel with a random record. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open SupercriticalConformalCovariance (IsConformalBijection confPushTest)
open LQGMetric
open scoped Classical ENNReal
namespace CriticalFK.P1136
open IGBlueprint.Lib IGBlueprint.Lib.N37_4Fin

instance (U : Window) : StandardBorelSpace (Fld U) := standardBorelSpace_distOn U

variable {Ω X Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Ω']
  [StandardBorelSpace Ω'] [Nonempty Ω'] {P : Measure Ω} [IsFiniteMeasure P] {P' : Measure Ω'}
  [IsProbabilityMeasure P'] {U : Window} {h : Ω → Fld U} {r : Ω → X} {W : X → Window}
  {f : X → ℂ → ℂ} {g : X → Fld U} {σ : ℝ} {m : ℂ → ℝ} {h' : Ω' → HField} {V : Ω' → Window}
  {g' : Ω' → HField}

theorem measurable_nrm_fix {W : Window} {f : ℂ → ℂ}
    (hf : IsConformalBijection f (points hWin) (points W)) (g : Fld U) (σ : ℝ)
    (hm : LocallyIntegrableOn m (points hWin)) :
    Measurable fun T : Fld U => nrm U hf g σ m T := by
  refine measurable_distOn_iff.2 fun ψ => ?_
  simp_rw [nrm_apply _ _ σ hm]
  exact (((measurable_distOn_apply _).sub_const _).const_mul σ).add_const _

/-- The mean of the conditional laws given the new record. -/
theorem mean_choice {Y : Type} [MeasurableSpace Y] {μ : Measure X} [IsFiniteMeasure μ]
    {ρ : Measure Y} [IsProbabilityMeasure ρ] (hU : S43.BoundedDisk U)
    (hf : ∀ x, IsConformalBijection (f x) (points hWin) (points (W x)))
    (hfm : ∀ z ∈ H, Measurable fun x => f x z) (hWm : Measurable W) (hW : ∀ x, W x ≤ U)
    (hg : Measurable g) (hσ : σ ^ 2 = 1) (hm : LocallyIntegrableOn m (points hWin))
    {v : Y → Window} {u : Y → HField} (hv : Measurable v) (hu' : Measurable u)
    (hvH : ∀ᵐ w ∂ρ, v w ≤ hWin) {K : Kernel X (Fld U)} [IsMarkovKernel K]
    (hG : ∀ᵐ x ∂μ, Gau (W x) (K x) id (g x)) {J : Kernel Y HField}
    (hJG : ∀ᵐ w ∂ρ, Gau (v w) (J w) id (u w))
    {L : Kernel (X × Y) (Fld U)} [IsMarkovKernel L]
    (h1 : ∀ᵐ x ∂μ, ∀ᵐ w ∂ρ, (L (x, w)).map (fun T => nrm U (hf x) (g x) σ m T) = J w)
    (h2 : ∀ᵐ x ∂μ, ∀ s : Set (Fld U), MeasurableSet s → (∀ᵐ t ∂K x, t ∈ s) →
      ∀ᵐ w ∂ρ, ∀ᵐ t ∂L (x, w), t ∈ s) :
    ∃ M : X × Y → Fld U, Measurable M ∧
      (∀ᵐ p ∂μ.prod ρ, Gau (img (f p.1) (v p.2)) (L p) id (M p)) ∧
      ∀ᵐ p ∂μ.prod ρ, nrm U (hf p.1) (g p.1) σ m (M p) = u p.2 := by
  have hu := bdd_adm hU
  have hN := measurable_nrm hf hfm hWm hW hg σ hm
  let O : X × Y → Window := fun p => img (f p.1) (v p.2)
  have hO : Measurable O := (measurable_img hf hfm hWm).comp
    (measurable_fst.prodMk (hv.comp measurable_snd))
  have hOU : ∀ p, O p ≤ U := fun p => (img_le (hf p.1) _).trans (hW _)
  have hF : ∀ᵐ x ∂μ, ∀ᵐ w ∂ρ, ∃ M : Fld U, Gau (O (x, w)) (L (x, w)) id M ∧
      ∀ ψ : HTest, M (up U (hf x) ψ) = g x (up U (hf x) ψ) + σ * (u w ψ - ∫ z, m z * ψ z) := by
    filter_upwards [hG, h1, h2] with x h3 h4 h5
    refine fixed_record (V := v) (g' := u) (L := fun w => L (x, w)) hU (hW x) (hf x) h3 hσ
      (b := fun ψ => ∫ z, m z * ψ z) (mean_smul m) h5 ?_
    filter_upwards [h4, hvH, hJG] with w h6 h7 h8
    refine ⟨h7, fun ψ => ?_⟩
    have h9 := h8 ψ
    have hcm : Measurable fun T : HField => cis (T ψ) :=
      N27_1Fin.cis_cont.measurable.comp (measurable_distOn_apply ψ)
    simp only [id] at h9
    have hNx : Measurable fun T : Fld U => nrm U (hf x) (g x) σ m T := measurable_nrm_fix (hf x) (g x) σ hm
    rw [← h6, integral_map hNx.aemeasurable hcm.aestronglyMeasurable] at h9
    rw [← h9]
    refine integral_congr_ae (ae_of_all _ fun T => ?_)
    change _ = cis (nrm U (hf x) (g x) σ m T ψ)
    rw [nrm_apply (hf x) _ σ hm]
  have hMm : Measurable (mch L O) := measurable_mch hU hO hOU
  refine ⟨mch L O, hMm, ?_, ?_⟩
  · have hgood : ∀ᵐ p ∂μ.prod ρ, p ∈ good L O :=
      (Measure.ae_prod_iff_ae_ae (measurableSet_good hU hO hOU)).2
        (hF.mono fun x hx => hx.mono fun w ⟨M', h1, _⟩ => good_of_gau hu hOU h1)
    exact hgood.mono fun p hp => mch_gau (exists_gau hu hOU hp)
  · refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
      (hN.comp (measurable_fst.prodMk hMm)) (hu'.comp measurable_snd))).2 ?_
    filter_upwards [hF] with x hx
    filter_upwards [hx] with w ⟨M', h3, h4⟩
    have h5 : mch L O (x, w) = M' := gau_unique hu (hOU _) (mch_gau ⟨M', h3⟩) h3
    refine N25_2.fld_ext fun ψ => ?_
    change nrm U (hf x) (g x) σ m (mch L O (x, w)) ψ = u w ψ
    rw [nrm_apply (hf x) _ σ hm, h5, h4]
    linear_combination (u w ψ - ∫ z, m z * ψ z) * hσ

/-- **Composition.** The ordinary carrier is attached by its conditional law
given its field, read at the normalized field of the record. -/
theorem core (hU : S43.BoundedDisk U) (hh : Measurable h) (hr : Measurable r)
    (hf : ∀ x, IsConformalBijection (f x) (points hWin) (points (W x)))
    (hfm : ∀ z ∈ H, Measurable fun x => f x z) (hWm : Measurable W) (hW : ∀ x, W x ≤ U)
    (hg : Measurable g) (hσ : σ ^ 2 = 1)
    (hc : ∀ B, MeasurableSet B → ∀ φ : Test U, (∫ ω in r ⁻¹' B, cis (h ω φ) ∂P) =
      ∫ ω in r ⁻¹' B, charGaussian (g (r ω) φ) (greenCov (points (W (r ω))) φ φ) ∂P)
    (hm : LocallyIntegrableOn m (points hWin)) (hh' : Measurable h')
    (hl : P'.map h' = gffLaw hWin m) (hV : Measurable V) (hg' : Measurable g')
    (hVH : ∀ ω, V ω ≤ hWin)
    (hc' : ∀ B, MeasurableSet B → ∀ φ : HTest,
      (∫ ω in (fun ω => (V ω, g' ω)) ⁻¹' B, cis (h' ω φ) ∂P') =
        ∫ ω in (fun ω => (V ω, g' ω)) ⁻¹' B,
          charGaussian (g' ω φ) (greenCov (points (V ω)) φ φ) ∂P')
    {NN : Ω → HField} (hNN : Measurable NN)
    (hNe : ∀ ω, NN ω = nrm U (hf (r ω)) (g (r ω)) σ m (h ω)) :
    ∃ M : X × (Window × HField) → Fld U, Measurable M ∧
      (∀ B, MeasurableSet B → ∀ φ : Test U,
        (∫ z in (fun z : Ω × Ω' => (r z.1, (V z.2, g' z.2))) ⁻¹' B, cis (h z.1 φ)
          ∂(P ⊗ₘ (condDistrib id h' P').comap NN hNN)) =
        ∫ z in (fun z : Ω × Ω' => (r z.1, (V z.2, g' z.2))) ⁻¹' B,
          charGaussian (M (r z.1, (V z.2, g' z.2)) φ)
            (greenCov (points (img (f (r z.1)) (V z.2))) φ φ)
          ∂(P ⊗ₘ (condDistrib id h' P').comap NN hNN)) ∧
      (∀ᵐ z ∂(P ⊗ₘ (condDistrib id h' P').comap NN hNN), ∀ ψ : HTest,
        M (r z.1, (V z.2, g' z.2)) (up U (hf (r z.1)) ψ) =
          g (r z.1) (up U (hf (r z.1)) ψ) + σ * (g' z.2 ψ - ∫ w, m w * ψ w)) ∧
      ∀ p : Ω' → Prop, (∀ᵐ ω ∂P', p ω) →
        ∀ᵐ z ∂(P ⊗ₘ (condDistrib id h' P').comap NN hNN), p z.2 := by
  have hu := bdd_adm hU
  obtain ⟨K, hK, hj, hG⟩ := P1073.kernel_chars hu hh hr hg hWm (ae_of_all _ hW) hc
  have hN := measurable_nrm hf hfm hWm hW hg σ hm
  have hB : ∀ᵐ x ∂P.map r, (K x).map (fun T => nrm U (hf x) (g x) σ m T) = P'.map h' := by
    filter_upwards [hG] with x hx
    rw [hl]
    exact nrm_law hu (hW x) (hf x) hx hσ hm (measurable_nrm_fix (hf x) (g x) σ hm)
  have hy : Measurable fun ω => (V ω, g' ω) := hV.prodMk hg'
  have : IsProbabilityMeasure (P'.map fun ω => (V ω, g' ω)) :=
    (Measure.isProbabilityMeasure_map_iff hy.aemeasurable).2 inferInstance
  have hvH : ∀ᵐ w ∂P'.map (fun ω => (V ω, g' ω)), w.1 ≤ hWin :=
    (ae_map_iff hy.aemeasurable (measurable_fst (N25_1.measurableSet_le_window hWin))).2
      (ae_of_all _ hVH)
  obtain ⟨J, hJ, hJj, hJG⟩ := P1073.kernel_chars (P := P') (g := Prod.snd) (A := Prod.fst)
    zbAdmissible_H hh' hy measurable_snd measurable_fst hvH hc'
  obtain ⟨hR, hp, L, hLM, hL, h1, h2⟩ := attach (J := J)
    (N := fun p : X × Fld U => nrm U (hf p.1) (g p.1) σ m p.2) (K := K)
    (y := fun ω => (V ω, g' ω)) hh hr hh' hy hNN hN hNe hj hB hJj
  obtain ⟨M, hMm, hMG, hMf⟩ := mean_choice (v := Prod.fst) (u := Prod.snd) hU hf hfm hWm hW hg hσ hm
    measurable_fst measurable_snd
    hvH hG hJG h1 h2
  generalize P ⊗ₘ (condDistrib id h' P').comap NN hNN = Q at hR hp hL ⊢
  have hRm : Measurable fun z : Ω × Ω' => (r z.1, (V z.2, g' z.2)) :=
    (hr.comp measurable_fst).prodMk (hy.comp measurable_snd)
  have hQ : IsFiniteMeasure Q := ⟨by
    rw [← preimage_univ (f := fun z : Ω × Ω' => (r z.1, (V z.2, g' z.2))),
      ← Measure.map_apply hRm MeasurableSet.univ, hR]
    exact measure_lt_top _ _⟩
  rw [← hR] at hL hMG hMf
  refine ⟨M, hMm, fun B hB φ => ?_, ?_, hp⟩
  · have hO : Measurable fun p : X × (Window × HField) => img (f p.1) p.2.1 :=
      (measurable_img hf hfm hWm).comp (measurable_fst.prodMk measurable_snd.fst)
    have hOU : ∀ p : X × (Window × HField), img (f p.1) p.2.1 ≤ U :=
      fun p => (img_le (hf p.1) _).trans (hW _)
    have hcont : Continuous fun p : ℝ × ℝ => charGaussian p.1 p.2 := by
      unfold charGaussian; fun_prop
    exact setIntegral_fib (c := fun T : Fld U => cis (T φ))
      (e := fun p => charGaussian (M p φ) (greenCov (points (img (f p.1) p.2.1)) φ φ))
      hRm (hh.comp measurable_fst) hL
      (N27_1Fin.cis_cont.measurable.comp (measurable_distOn_apply φ))
      (fun T => (Complex.norm_exp_ofReal_mul_I _).le)
      (hcont.measurable.comp (((measurable_distOn_apply φ).comp hMm).prodMk
        (measurable_green hU hO hOU φ))) (hMG.mono fun p hp => hp φ) hB
  · filter_upwards [ae_of_ae_map hRm.aemeasurable hMf] with z hz ψ
    have h1 := congrArg (fun T : HField => T ψ) hz
    rw [nrm_apply _ _ σ hm] at h1
    rw [← h1]
    linear_combination (-(M (r z.1, (V z.2, g' z.2)) (up U (hf (r z.1)) ψ) -
      g (r z.1) (up U (hf (r z.1)) ψ))) * hσ

end CriticalFK.P1136
