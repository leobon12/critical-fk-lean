import InteractingSLE.GFF.LocalSets.GermCutoff

/-! P213: the germ lemma of `InteractingSLE.GFF.LocalSets.GermCutoff` for a cutoff `χ` with compact
support in the PLANE, whose support may touch the real line: only `tsupport χ ∩ ℍ ⊆ W` is asked.
The two proofs are those of the library (`zeroGFFTestCov_smulTest_le`,
`exists_measurable_markovCompl_germ`); the vertical Poincaré inequality used there does not need
that the support of `χ` is in `ℍ`. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology TopologicalSpace
open scoped RealInnerProductSpace ENNReal
namespace CriticalFK.P213
open InteractingSLE InteractingSLE.LocalSets
open QuantumZipper QuantumZipper.K3 QuantumZipper.Thm11Asm LQGMetric LQGMetric.MarkovZB

/-- **Variance of a cut-off residual.** For `g ∈ C_c^∞(W)` and a cutoff `χ` supported in `W`,
`σ²_ℍ(χ(Φ − Δ̃g)) ≤ K ‖covVec_W Φ − ∇g‖²` with the constant `K` of `energyC_mul_le`. -/
theorem testCov_smulTest_le {W : Opens ℂ} (hW : (W : Set ℂ) ⊆ H) {χ : ℂ → ℝ}
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχ1 : ∀ z, |χ z| ≤ 1) {L : ℝ}
    (hL : ∀ z, ‖fderiv ℝ χ z‖ ≤ L) {p : ℂ} {R : ℝ} (hR : 0 < R)
    (hχK : ∀ z, z ∉ Metric.ball p R → fderiv ℝ χ z = 0) (hχW : tsupport χ ∩ H ⊆ W)
    (Φ : TestOn upperHalfPlaneOpens) (g : zsSub (W : Set ℂ)) :
    zeroGFFTestCov H (smulTest χ hχ (Φ - lapTest W g)) (smulTest χ hχ (Φ - lapTest W g)) ≤
      (2 + 4 * L ^ 2 * R * (|p.im| + R)) * ‖covVec W Φ - gradFeat W g.1‖ ^ 2 := by
  set K := 2 + 4 * L ^ 2 * R * (|p.im| + R) with hK
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  have hK0 : 0 ≤ K := by positivity
  set b := smulTest χ hχ (Φ - lapTest W g)
  have hWle : W ≤ upperHalfPlaneOpens := hW
  by_cases hne : (W : Set ℂ).Nonempty
  · have hpos := exists_pos_energy_zeroSpace_m7d W.isOpen hne
    have hkW : ∀ f ∈ zeroSpace H, (fun z => χ z * f z) ∈ zeroSpace W := fun f hf =>
      ⟨hχ.mul hf.1, hf.2.1.mul_left, (subset_inter tsupport_mul_subset_left
        (tsupport_mul_subset_right.trans hf.2.2)).trans hχW⟩
    have hpair : ∀ f ∈ zeroSpace H, ∫ z, b z * f z =
        ⟪covVec W Φ - gradFeat W g.1, gradFeat W (fun z => χ z * f z)⟫ := by
      intro f hf
      have hk := hkW f hf
      have e1 : ⟪covVec W Φ, gradFeat W (fun z => χ z * f z)⟫ =
          ∫ z in (W : Set ℂ), Φ z * (χ z * f z) :=
        inner_covVec_gradFeat W.isOpen hW (toTestFunH Φ) hpos hk
      rw [inner_sub_left, e1, inner_gradFeat_gradFeat W.isOpen hW hpos g.2 hk]
      have hint1 : ∫ z in (W : Set ℂ), Φ z * (χ z * f z) = ∫ z, Φ z * (χ z * f z) :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
          rw [image_eq_zero_of_notMem_tsupport (f := fun z => χ z * f z) fun h' => hz (hk.2.2 h'),
            mul_zero]
      have hlap : ∀ z, cmTest (zsTest g.2) z = lapTest W g z := fun z => by
        rw [coe_lapTest hWle]
      rw [hint1]
      have hc1 : Integrable fun z => Φ z * (χ z * f z) :=
        (Φ.continuous.mul (hχ.continuous.mul hf.1.continuous)).integrable_of_hasCompactSupport
          (Φ.hasCompactSupport.mul_right)
      have hc2 : Integrable fun z => (χ z * f z) * cmTest (zsTest g.2) z :=
        ((hχ.continuous.mul hf.1.continuous).mul (cmTest (zsTest g.2)).continuous)
          |>.integrable_of_hasCompactSupport (hf.2.1.mul_left.mul_right)
      rw [← integral_sub hc1 hc2]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [b, smulTest_apply, hlap, FunLike.coe_sub, Pi.sub_apply]
      ring
    have hle : ENNReal.ofReal (zeroGFFTestCov H b b) ≤
        ENNReal.ofReal (K * ‖covVec W Φ - gradFeat W g.1‖ ^ 2) := by
      rw [ofReal_zeroGFFTestCov_eq_iSup isOpen_H subset_rfl b]
      refine iSup₂_le fun f hf => ENNReal.ofReal_le_ofReal ?_
      obtain ⟨hfH, hE⟩ := hf
      rw [div_le_iff₀ hE, hpair f hfH]
      have hk := hkW f hfH
      have hcs := abs_real_inner_le_norm (covVec W Φ - gradFeat W g.1)
        (gradFeat W (fun z => χ z * f z))
      have hnk : ‖gradFeat W (fun z => χ z * f z)‖ ^ 2 ≤ K * energyC f := by
        rw [norm_gradFeat_sq_eq_energyC hk]
        exact energyC_mul_le hχ hχ1 hL hR hχK hfH
      calc ⟪covVec W Φ - gradFeat W g.1, gradFeat W (fun z => χ z * f z)⟫ ^ 2
          = |⟪covVec W Φ - gradFeat W g.1, gradFeat W (fun z => χ z * f z)⟫| ^ 2 := (sq_abs _).symm
        _ ≤ (‖covVec W Φ - gradFeat W g.1‖ * ‖gradFeat W (fun z => χ z * f z)‖) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hcs 2
        _ = ‖covVec W Φ - gradFeat W g.1‖ ^ 2 * ‖gradFeat W (fun z => χ z * f z)‖ ^ 2 := mul_pow _ _ _
        _ ≤ ‖covVec W Φ - gradFeat W g.1‖ ^ 2 * (K * energyC f) :=
            mul_le_mul_of_nonneg_left hnk (sq_nonneg _)
        _ = K * ‖covVec W Φ - gradFeat W g.1‖ ^ 2 * energyC f := by ring
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hle
  · have hb0 : b = 0 := by
      ext z
      show χ z * (Φ - lapTest W g) z = 0
      by_contra h
      exact hne ⟨z, hχW ⟨subset_tsupport _ (left_ne_zero_of_mul h),
        (Φ - lapTest W g).tsupport_subset (subset_tsupport _ (right_ne_zero_of_mul h))⟩⟩
    rw [hb0, show ((0 : TestOn upperHalfPlaneOpens) : ℂ → ℝ) = 0 from rfl,
      GFF.zeroGFFTestCov_zero_zero]
    positivity

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- **The germ lemma** (the direction of Proposition 3.2 used in Lemma 3.6). Let `h = G_W h + (h −
G_W h)` be the Markov decomposition on an open `W ⊆ ℍ`, and let `χ` be a smooth `[0,1]`-valued
cutoff with compact support in `W` such that `1 − χ` is supported (inside `ℍ`) in the open set
`O`. Then the projection `h − G_W h` onto `H^⊥(W)` is a function of the restriction of `h` to `O`.
Proof: with `g_n ∈ C_c^∞(W)` approximating the Gram vector of `G_W h(Φ)`,
`(h − G_W h)(Φ) ≈ h(Φ − Δ̃g_n) = h((1 − χ)(Φ − Δ̃g_n)) + h(χ(Φ − Δ̃g_n))`; the first term only sees
`h` on `O` and the second tends to `0` in `L²` (`testCov_smulTest_le`). -/
theorem measurable_markovCompl_germ {h : Ω → DistOn upperHalfPlaneOpens}
    (hh : IsZeroBoundaryGFF upperHalfPlaneOpens h P) {W : Opens ℂ} (hW : (W : Set ℂ) ⊆ H)
    {G : DistOn upperHalfPlaneOpens → DistOn upperHalfPlaneOpens}
    (hd : GFF.IsMarkovDecomposition W upperHalfPlaneOpens h (fun ω => G (h ω)) P)
    {O : Set ℂ} {χ : ℂ → ℝ} (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ)
    (hχ01 : ∀ z, χ z ∈ Icc (0 : ℝ) 1) (hχc : HasCompactSupport χ) (hχW : tsupport χ ∩ H ⊆ W)
    (hχO : tsupport (fun z => 1 - χ z) ∩ H ⊆ O) (Φ : TestOn upperHalfPlaneOpens) :
    ∃ Z : Ω → ℝ, Measurable[fieldSigmaOn h O] Z ∧
      (fun ω => markovCompl G (h ω) Φ) =ᵐ[P] Z := by
  have hhm := hh.measurable
  have hWle : W ≤ upperHalfPlaneOpens := hW
  -- the Poincaré data of the cutoff
  have hχ1 : ∀ z, |χ z| ≤ 1 := fun z => abs_le.2 ⟨by linarith [(hχ01 z).1], (hχ01 z).2⟩
  obtain ⟨L, hL⟩ := (hχc.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (hχ.continuous_fderiv (by simp))
  obtain ⟨R, hR, hRsub⟩ := (hχc.isCompact.isBounded.subset_ball_lt 0 (0 : ℂ))
  have hχK : ∀ z, z ∉ Metric.ball (0 : ℂ) R → fderiv ℝ χ z = 0 := fun z hz =>
    Function.notMem_support.1 fun h' => hz (hRsub (support_fderiv_subset ℝ h'))
  have h1χ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun z => 1 - χ z := contDiff_const.sub hχ
  -- the approximating sequence
  obtain ⟨g, hg1, hg2⟩ := exists_tendsto_integral_sq_of_isMarkovDecomposition hWle hd Φ
  set a : ℕ → TestOn upperHalfPlaneOpens := fun n =>
    smulTest (fun z => 1 - χ z) h1χ (Φ - lapTest W (g n))
  set b : ℕ → TestOn upperHalfPlaneOpens := fun n => smulTest χ hχ (Φ - lapTest W (g n))
  have hab : ∀ n, Φ = lapTest W (g n) + a n + b n := fun n => by
    ext z
    simp only [a, b, smulTest_apply, FunLike.coe_add, FunLike.coe_sub, Pi.add_apply,
      Pi.sub_apply]
    ring
  have ha : ∀ n, tsupport (a n) ⊆ O := fun n =>
    subset_inter (tsupport_mul_subset_left) ((tsupport_mul_subset_right).trans
      (Φ - lapTest W (g n)).tsupport_subset) |>.trans hχO
  set F : ℕ → Ω → ℝ := fun n ω => h ω (a n)
  have hF : ∀ n, Measurable[fieldSigmaOn h O] (F n) := fun n =>
    measurable_fieldSigmaOn_apply h (ha n)
  set e : ℕ → Ω → ℝ := fun n ω => G (h ω) Φ - h ω (lapTest W (g n))
  set c : ℕ → Ω → ℝ := fun n ω => h ω (b n)
  have he : ∀ n ω, markovCompl G (h ω) Φ - F n ω = -e n ω + c n ω := fun n ω => by
    have := congrArg (h ω) (hab n)
    simp only [map_add] at this
    simp only [markovCompl, F, e, c, sub_apply]
    linarith
  have hem : ∀ n, MemLp (e n) 2 P := fun n => memLp_markov_sub_lapTest hWle hd Φ (g n)
  have hcm : ∀ n, MemLp (c n) 2 P := fun n =>
    (hh.process.gaussian.hasGaussianLaw_eval (b n)).memLp_two
  have hc2 : ∀ n, ∫ ω, c n ω ^ 2 ∂P = zeroGFFTestCov H (b n) (b n) := fun n => by
    have hm : AEMeasurable (fun ω => h ω (b n)) P :=
      ((measurable_distOn_apply (b n)).comp hhm).aemeasurable
    rw [← variance_of_integral_eq_zero hm (hh.process.centered (b n)), ← covariance_self hm,
      hh.process.covariance_eq (b n) (b n)]
    rfl
  set K := 2 + 4 * L ^ 2 * R * (|(0 : ℂ).im| + R)
  have hcb : ∀ n, ∫ ω, c n ω ^ 2 ∂P ≤ K * ‖covVec W Φ - gradFeat W (g n).1‖ ^ 2 := fun n => by
    rw [hc2]
    exact testCov_smulTest_le hW hχ hχ1 hL hR hχK hχW Φ (g n)
  refine exists_measurable_ae_eq_of_tendsto_integral_sq hF (fieldSigmaOn_le hhm O) ?_ ?_ ?_
  · exact ((measurable_distOn_apply Φ).comp (measurable_markovCompl_comp hhm
      hd.isZBGFFExtOn.measurable)).aestronglyMeasurable
  · intro n
    exact (((hem n).neg.add (hcm n)).integrable_sq).congr
      (Eventually.of_forall fun ω => by simp only [he n ω, Pi.add_apply, Pi.neg_apply])
  · have hbd : ∀ n, ∫ ω, (markovCompl G (h ω) Φ - F n ω) ^ 2 ∂P ≤
        2 * (∫ ω, e n ω ^ 2 ∂P) + 2 * (K * ‖covVec W Φ - gradFeat W (g n).1‖ ^ 2) := by
      intro n
      have i1 := integral_add (μ := P) (f := fun ω => e n ω ^ 2) (g := fun ω => c n ω ^ 2)
        (hem n).integrable_sq (hcm n).integrable_sq
      have i3 := integral_const_mul (μ := P) (2 : ℝ) fun ω => e n ω ^ 2 + c n ω ^ 2
      calc ∫ ω, (markovCompl G (h ω) Φ - F n ω) ^ 2 ∂P
          ≤ ∫ ω, 2 * (e n ω ^ 2 + c n ω ^ 2) ∂P := by
            refine integral_mono ?_ ?_ fun ω => ?_
            · exact (((hem n).neg.add (hcm n)).integrable_sq).congr
                (Eventually.of_forall fun ω => by simp only [he n ω, Pi.add_apply, Pi.neg_apply])
            · exact (((hem n).integrable_sq).add ((hcm n).integrable_sq)).const_mul 2
            · simp only [he n ω]
              nlinarith [sq_nonneg (e n ω + c n ω)]
        _ = 2 * (∫ ω, e n ω ^ 2 ∂P) + 2 * (∫ ω, c n ω ^ 2 ∂P) := by rw [i3, i1]; ring
        _ ≤ _ := by gcongr; exact hcb n
    refine squeeze_zero (fun n => integral_nonneg fun ω => sq_nonneg _) hbd ?_
    have t1 : Tendsto (fun n => ‖covVec (W : Set ℂ) Φ - gradFeat W (g n).1‖) atTop (𝓝 0) := by
      have := (tendsto_iff_norm_sub_tendsto_zero).1 hg1
      simpa [norm_sub_rev] using this
    have : Tendsto (fun n => 2 * (∫ ω, e n ω ^ 2 ∂P) +
        2 * (K * ‖covVec W Φ - gradFeat W (g n).1‖ ^ 2)) atTop (𝓝 (2 * 0 + 2 * (K * 0 ^ 2))) :=
      (tendsto_const_nhds.mul hg2).add (tendsto_const_nhds.mul (tendsto_const_nhds.mul (t1.pow 2)))
    simpa using this


end CriticalFK.P213
