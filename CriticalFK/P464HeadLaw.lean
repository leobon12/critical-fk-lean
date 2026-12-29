import CriticalFK.P464HeadStop

/-! P464, `Q13_grid`, 6: **the field given the line up to the capacity `T`** (`head_char`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint
open scoped NNReal ENNReal Classical
namespace CriticalFK.P464
open IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Kmv IGBlueprint.Lib.N4_5L InteractingSLE.WangWu
open IGBlueprint.Lib.N4_5K (gCF offTr offTr_sub)
open IGBlueprint.Lib.N4_5ZR (ob ψt tsupport_ψt)
open IGBlueprint.Lib.N7_3Fin (Facts)
open IGBlueprint.Lib.N78_Kmi IGBlueprint.Lib.N78_Kmn IGBlueprint.Lib.N78_Mxu

variable {w : Word} {T : ℝ≥0}

/-- What is used of the stage of a path. -/
structure Whole (w : Word) (c : Curve) : Prop where
  facts : Facts w (stageOf w c)
  life : (stageOf w c).life = ⊤
  path : (stageOf w c).path = c
  dim : dimH (H ∩ c.finiteTrace) ≤ ENNReal.ofReal (1 + 4 / 8)

theorem sg_eq {c : Curve} (h : Whole w c) (T : ℝ≥0) : sg w T c = (RootData.stopped (stageOf w c) T).path := seg_eq h.facts h.life

theorem life_lt {c : Curve} (h : Whole w c) (T : ℝ≥0) : (T : ℝ≥0∞) < (stageOf w c).life := by rw [h.life]; exact ENNReal.coe_lt_top

theorem off_sg {c : Curve} (h : Whole w c) (T : ℝ≥0) : (offTr (sg w T c) : Set ℂ) = offAt (stageOf w c) T := by
  rw [sg_eq h]; exact trace_stop h.facts (life_lt h T)

theorem four : ordinary (4 : ℝ) := P25.ord4

/-- **Almost every line is whole.** -/
theorem ae_whole (hl : w.legal) : ∀ᵐ c ∂chordal 4 w, Whole w c := by
  have hw := N5_2.ready_of_legal hl
  obtain ⟨e, X, h, ⟨hXm, ⟨F, B, hC⟩, hfg⟩, -, hlaw⟩ : IsCoupledLaw 4 w (coupled 4 w) :=
    Classical.epsilon_spec (n2_3.1 4 four.1 w hw.1).1.exists
  have h1 := N4_5StageFacts.ae_stageFacts four hw hC hXm hfg
  obtain ⟨G, K, hG, -, hc, hae⟩ := N7_3Fin.region_law four hw
  have hP := N4_5K.isProb_paired four hw
  have hh : Measurable h := hC.2.1.2.1
  have hm : ((paired 4 w).map Prod.fst).map G = stageLaw 4 w := by
    rw [Measure.map_map hG measurable_fst, ← N4_5ZN.map_stageLaw four.1 hw.1 hC hXm hfg]
    have e1 : (coupled 4 w).map Prod.fst = e.law.map X := by
      rw [← hlaw, Measure.map_map measurable_fst (hXm.prodMk hh)]; rfl
    have e2 : Measurable fun p : Curve × HField => (G p.1, p.2) := (hG.comp measurable_fst).prodMk measurable_snd
    rw [← e1, ← hc, Measure.map_map measurable_fst e2]; rfl
  have h2 : ∀ᵐ c ∂(paired 4 w).map Prod.fst, (G c).life = ⊤ :=
    ae_of_ae_map hG.aemeasurable (by rw [hm]; exact h1.mono fun a h => h.2.2.2.2.2 hl)
  rw [← N4_5ZT.paired_fst four.1 hw.1]
  have h4 := N4_7Meas.conj1 4 four w hw
  rw [← N4_5ZT.paired_fst four.1 hw.1] at h4
  filter_upwards [hae, h2, h4] with c a b d
  have he : stageOf w c = G c := by
    have := stageOf_path (w := w) (regular_of_facts a.2.1 (by rw [b]; exact ENNReal.zero_lt_top)) a.2.1
    rwa [a.1] at this
  exact ⟨he ▸ a.2.1, he ▸ b, he ▸ a.1, d⟩

/-- The law of the head and the field. -/
def hdLaw (w : Word) (T : ℝ≥0) : Measure (Curve × HField) := (paired 4 w).map fun x => (sg w T x.1, x.2)

theorem meas_hd : Measurable fun x : Curve × HField => (sg w T x.1, x.2) := ((meas_sg T).comp measurable_fst).prodMk measurable_snd

theorem hd_prob (hl : w.legal) : IsProbabilityMeasure (hdLaw w T) := by
  have := N4_5K.isProb_paired four (N5_2.ready_of_legal hl)
  exact (Measure.isProbabilityMeasure_map_iff meas_hd.aemeasurable).2 inferInstance

theorem hd_fst (hl : w.legal) : (hdLaw w T).map Prod.fst = (chordal 4 w).map (sg w T) := by
  unfold hdLaw
  rw [Measure.map_map measurable_fst meas_hd, ← N4_5ZT.paired_fst four.1 (N5_2.ready_of_legal hl).1,
    Measure.map_map (meas_sg T) measurable_fst]; rfl

theorem intl_mc (d : Curve) (φ : HTest) : Integrable fun z => mc w d z * φ z :=
  (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).bdd_mul (c := bw w)
    (meas_mc.comp (measurable_id.prodMk measurable_const : Measurable fun z : ℂ => (z, d))).aestronglyMeasurable
    (Eventually.of_forall fun z => mc_le w d z)

theorem meas_int (ψ : HTest) : Measurable fun d : Curve => ∫ z, mc w d z * ψ z := by
  have h : Measurable fun p : Curve × ℂ => mc w p.1 p.2 * ψ p.2 :=
    (meas_mc.comp (measurable_snd.prodMk measurable_fst)).mul (ψ.continuous.measurable.comp measurable_snd)
  exact h.stronglyMeasurable.integral_prod_right'.measurable

theorem gCF_char (U : TopologicalSpace.Opens ℂ) (m : ℂ → ℝ) (ψ : HTest) :
    gCF U m ψ = charGaussian (∫ z, m z * ψ z) (QuantumZipper.zeroGFFTestCov U ψ ψ) := by
  unfold gCF charGaussian
  congr 1; push_cast; ring

theorem meas_gCF (ψ : HTest) : Measurable fun d : Curve => gCF (offTr d) (mc w d) ψ := by
  simp only [gCF_char]
  exact measurable_charGaussian.comp ((meas_int ψ).prodMk (N4_5M.measurable_cov_offTr ψ ψ))

/-- **The conditional mean**, by small cells. -/
theorem cond_mean {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {G : MeasurableSpace Ω} {Z : Ω → Curve} {h : Ω → HField}
    (hi : ∀ ψ : HTest, Integrable (fun ω => h ω ψ) P)
    (hball : ∀ (Φ : HTest) (K : Set ℂ), IsCompact K → IsPreconnected K → K ⊆ QuantumZipper.H → K.Nonempty → tsupport Φ ⊆ K →
      ∀ᵐ ω ∂P, K ⊆ (offTr (Z ω) : Set ℂ) → (P[fun ω => h ω Φ | G]) ω = ∫ z, mc w (Z ω) z * Φ z)
    (ψ : HTest) : ∀ᵐ ω ∂P, tsupport ψ ⊆ (offTr (Z ω) : Set ℂ) → (P[fun ω => h ω ψ | G]) ω = ∫ z, mc w (Z ω) z * ψ z := by
  obtain ⟨R₀, hR₀⟩ := ψ.hasCompactSupport.isCompact.isBounded.subset_closedBall 0
  obtain ⟨R, hR, hR0⟩ : ∃ R, tsupport ψ ⊆ closedBall 0 R ∧ 0 ≤ R :=
    ⟨|R₀|, hR₀.trans (closedBall_subset_closedBall (le_abs_self _)), abs_nonneg _⟩
  have hdec : ∀ n, ∑ j ∈ pouIdx (scaleIdx R n), pouTest ψ n j = ψ := fun n => sum_pouTest hR (le_scaleIdx R n)
  have h1 : ∀ n, ∀ᵐ ω ∂P, (P[fun ω => h ω ψ | G]) ω = ∑ j ∈ pouIdx (scaleIdx R n), (P[fun ω => h ω (pouTest ψ n j) | G]) ω := fun n => by
    have a := condExp_finsetSum (μ := P) (s := pouIdx (scaleIdx R n)) (f := fun j ω => h ω (pouTest ψ n j)) (fun j _ => hi _) G
    have e : (∑ j ∈ pouIdx (scaleIdx R n), fun ω => h ω (pouTest ψ n j)) = fun ω => h ω ψ := by
      funext ω
      rw [Finset.sum_apply, ← map_sum, hdec]
    rw [e] at a
    filter_upwards [a] with ω b
    rw [b, Finset.sum_apply]
  have h2 : ∀ n ω, ∫ z, mc w (Z ω) z * ψ z = ∑ j ∈ pouIdx (scaleIdx R n), ∫ z, mc w (Z ω) z * pouTest ψ n j z := fun n ω => by
    rw [← integral_finsetSum _ fun j _ => intl_mc (Z ω) (pouTest ψ n j)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show mc w (Z ω) z * ψ z = ∑ j ∈ pouIdx (scaleIdx R n), mc w (Z ω) z * pouTest ψ n j z
    rw [← Finset.mul_sum]
    congr 1
    have := congrArg (fun φ : HTest => φ z) (hdec n)
    refine this.symm.trans ?_
    exact map_sum (⟨⟨fun φ : HTest => φ z, rfl⟩, fun _ _ => rfl⟩ : HTest →+ ℝ) _ _
  have h3 : ∀ n j, ∀ᵐ ω ∂P, ((tsupport (pouTest ψ n j)).Nonempty → pouCell n j ⊆ (offTr (Z ω) : Set ℂ)) →
      (P[fun ω => h ω (pouTest ψ n j) | G]) ω = ∫ z, mc w (Z ω) z * pouTest ψ n j z := fun n j => by
    by_cases hne : (tsupport (pouTest ψ n j)).Nonempty
    · by_cases hH : pouCell n j ⊆ QuantumZipper.H
      · have hs : tsupport (pouTest ψ n j) ⊆ pouCell n j := (tsupport_pouTest_subset ψ n j).trans inter_subset_right
        filter_upwards [hball (pouTest ψ n j) (pouCell n j) (cell_compact n j) (cell_convex n j).isPreconnected hH (hne.mono hs) hs]
          with ω a hω using a (hω hne)
      · exact Eventually.of_forall fun ω hω => absurd ((hω hne).trans (offTr_sub _)) hH
    · have h0 : pouTest ψ n j = 0 := by
        have h5 := tsupport_eq_empty_iff.1 (not_nonempty_iff_eq_empty.1 hne)
        ext z
        exact congrFun h5 z
      have h6 : (fun ω => h ω (pouTest ψ n j)) = 0 := by
        funext ω
        rw [h0, map_zero]; rfl
      rw [h6, condExp_zero]
      refine Eventually.of_forall fun ω _ => ?_
      rw [h0]
      simp
  filter_upwards [ae_all_iff.2 h1, ae_all_iff.2 fun n => ae_all_iff.2 (h3 n)] with ω a c hω
  obtain ⟨δ, hδ, hδK⟩ := ψ.hasCompactSupport.isCompact.exists_cthickening_subset_open (offTr (Z ω)).isOpen hω
  obtain ⟨n, hn⟩ : ∃ n : ℕ, 4 / 2 ^ n ≤ δ := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < δ / 4 by positivity) (show (1 / 2 : ℝ) < 1 by norm_num)
    refine ⟨n, ?_⟩
    rw [one_div_pow] at hn
    calc (4 : ℝ) / 2 ^ n = 4 * (1 / 2 ^ n) := by ring
      _ ≤ _ := by linarith
  rw [a n, h2 n]
  refine Finset.sum_congr rfl fun j _ => c n j ?_
  rintro ⟨y, hy⟩ z hz
  obtain ⟨h5, h6⟩ := tsupport_pouTest_subset ψ n j hy
  exact hδK (mem_cthickening_of_dist_le z y δ _ h5 ((cell_dist hz h6).trans hn))

/-- One of the countably many tests. -/
theorem head_one (hl : w.legal) [IsFiniteMeasure (hdLaw w T)] (h0 : 0 < T) (ψ : HTest) :
    ∀ᵐ d ∂(hdLaw w T).map Prod.fst, tsupport (ψ : ℂ → ℝ) ⊆ offTr d →
    ∫ u, cis (u ψ) ∂(hdLaw w T).condKernel d = gCF (offTr d) (mc w d) ψ := by
  have hw := N5_2.ready_of_legal hl
  have hPa := N4_5K.isProb_paired four hw
  have hρ : IsProbabilityMeasure (hdLaw w T) := hd_prob hl
  obtain ⟨e, X, h, ⟨hXm, ⟨F, B, hC⟩, hfg⟩, -, hlaw⟩ : IsCoupledLaw 4 w (coupled 4 w) :=
    Classical.epsilon_spec (n2_3.1 4 four.1 w hw.1).1.exists
  have hP : IsProbabilityMeasure e.law := hC.1
  have hhm : Measurable h := hC.2.1.2.1
  have r : RecordedDrive w X := N2_2.recordedDrive_of_coupling hC
  have hfa := ae_facts four hw hC hXm hfg
  have hF : ∀ᵐ ω ∂e.law, Facts w (X ω) := hfa.mono fun _ h => h.1
  have hlf : ∀ᵐ ω ∂e.law, (X ω).life = ⊤ := hfa.mono fun _ h => h.2 hl
  have hrun : ∀ᵐ ω ∂e.law, IsRunOf w (X ω).path (X ω) := by
    filter_upwards [hF, hC.2.1.1.2.2.2.2] with ω a b using run_of a b
  have hMC : ∀ᵐ ω ∂e.law, N18_1Fin.MeanConv 4 w (X ω) := hfa.mono fun ω h => meanConv h.1 (h.2 hl) hl
  obtain ⟨R, τ, hR, hτ, hRm, hτm, hle, hRl, hRt, Z, hZm, hZe, hcase⟩ := stops_at four.1 hw hC hXm hfg hF hlf r T
  have hG : (⨆ n, (hτ n).measurableSpace) ≤ e.sigma := iSup_le fun n => (hτ n).measurableSpace_le
  have hZ : Measurable Z := hZm.mono hG le_rfl
  have hpair : e.law.map (fun ω => (Z ω, h ω)) = hdLaw w T := by
    have h1 := N37_3.aemeasurable_pathPair four.1 hw.1
    have hXh : Measurable fun ω => (X ω, h ω) := hXm.prodMk hhm
    rw [← hlaw] at h1
    unfold hdLaw paired
    rw [AEMeasurable.map_map_of_aemeasurable meas_hd.aemeasurable (hlaw ▸ h1), ← hlaw,
      AEMeasurable.map_map_of_aemeasurable (meas_hd.comp_aemeasurable h1) hXh.aemeasurable]
    refine Measure.map_congr ?_
    filter_upwards [hZe, hF, hlf] with ω a b c
    refine Prod.ext ?_ rfl
    show Z ω = N42_1StageCurve.segment (stageOf w (X ω).path) T
    rw [stageOf_path (regular_of_facts b (by rw [c]; exact ENNReal.zero_lt_top)) b, seg_eq b c, a]
  have hsnd : (hdLaw w T).map Prod.snd = (paired 4 w).map Prod.snd := by
    unfold hdLaw; rw [Measure.map_map measurable_snd meas_hd]; rfl
  have hi : ∀ ψ : HTest, Integrable (fun ω => h ω ψ) e.law := fun ψ => by
    have hm : Harmonic (points hWin) (w.mean 4) := (N2_2Integrand.mean_ext w 4).1
    have h1 := integrable_test hm (hsnd.trans (N37_3.paired_snd four.1 hw.1)) ψ
    rw [← hpair] at h1
    exact h1.comp_measurable (hZ.prodMk hhm)
  have hmean := cond_mean (w := w) (G := ⨆ n, (hτ n).measurableSpace) (Z := Z) hi (fun Φ K hKc hKp hKH ⟨z₀, hz₀⟩ hΦ => by
    filter_upwards [hZe, hF, hlf, hrun, ball_head four.1 hw hC hF hrun hMC r hR hτ (fun n => hRm n.le_succ) (fun n => hτm n.le_succ) hle hRl hRt
        hcase Φ hKc hKp hKH hz₀ hΦ] with ω a b c d f hK
    rw [f hK]
    refine pair_congr hΦ fun z hz => ?_
    have hz' := hK hz
    rw [a] at hz' ⊢
    rw [mc_stop b c h0 hz', flow_hm b c hl d h0 hz']) ψ
  have hcG : ∀ᵐ ω ∂e.law, Z ω ∈ {d : Curve | tsupport (ψ : ℂ → ℝ) ⊆ offTr d} →
      (e.law[(fun u : HField => cis (u ψ)) ∘ h | ⨆ n, (hτ n).measurableSpace]) ω = gCF (offTr (Z ω)) (mc w (Z ω)) ψ := by
    filter_upwards [green_head four.1 hw hC hF r hτ hRm (fun n => hτm n.le_succ) hle hRl hRt hcase hhm ψ, hmean] with ω a b c
    rw [gCF_char, ← b c]; exact a
  have hci : Integrable ((fun u : HField => cis (u ψ)) ∘ h) e.law :=
    Integrable.of_bound ((measurable_cis ψ).comp hhm).aestronglyMeasurable 1 (Eventually.of_forall fun ω => N4_5L.norm_cis_le _)
  have hV : MeasurableSet {d : Curve | tsupport (ψ : ℂ → ℝ) ⊆ offTr d} :=
    N4_5ZV.measurableSet_compact_subset_offTr ψ.hasCompactSupport.isCompact
  have hgi : Integrable ((fun d : Curve => gCF (offTr d) (mc w d) ψ) ∘ Z) e.law :=
    Integrable.of_bound ((meas_gCF ψ).comp hZ).aestronglyMeasurable 1 (Eventually.of_forall fun ω => N4_5K.norm_gCF_le (offTr_sub _) _ _)
  have hk := kernel_on hG hZm hhm hpair hV (measurable_cis ψ) hci (meas_gCF ψ) hgi hcG
  have e1 : (hdLaw w T).map Prod.fst = e.law.map Z := by
    rw [← hpair, Measure.map_map measurable_fst (hZ.prodMk hhm)]; rfl
  have hI : Measurable fun d : Curve => ∫ u, cis (u ψ) ∂(hdLaw w T).condKernel d :=
    (measurable_cis ψ).stronglyMeasurable.integral_kernel.measurable
  have hM : MeasurableSet {d : Curve | tsupport (ψ : ℂ → ℝ) ⊆ offTr d → ∫ u, cis (u ψ) ∂(hdLaw w T).condKernel d = gCF (offTr d) (mc w d) ψ} :=
    MeasurableSet.imp hV (measurableSet_eq_fun hI (meas_gCF ψ))
  rw [e1]
  exact (ae_map_iff hZ.aemeasurable hM).2 hk

end CriticalFK.P464
