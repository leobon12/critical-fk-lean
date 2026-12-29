import CriticalFK.P464HeadChar
import CriticalFK.P464Ops

/-! P464, `Q13_grid`, 11: **a line with any legal word**: the clipped Borel mean `mc` is the mean in the pockets, for the whole line and for its head;
the mean of the conditional characters. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint
open scoped NNReal ENNReal Classical
namespace CriticalFK.P464
open IGBlueprint.Lib IGBlueprint.Lib.N4_5L InteractingSLE.WangWu
open IGBlueprint.Lib.N4_7
open IGBlueprint.Lib.N4_5K (gCF offTr offTr_sub)
open IGBlueprint.Lib.N4_5J (PointMean)
open IGBlueprint.Lib.N7_3Fin (Facts)

variable {w : Word} {T : ℝ≥0}

/-- A good line: the stage, the pockets, the mean in the pockets. -/
structure Nice (w : Word) (c : Curve) : Prop extends Whole w c where
  good : N4_5I.Good c
  mean : ∀ p : Pocket, p.ofChord c → PointMean 4 w p (mc w c)

theorem life0 {c : Curve} (h : Whole w c) : 0 < (N78_Kmv.stageOf w c).life := by rw [h.life]; exact ENNReal.zero_lt_top

/-- The clipped mean of a whole line. -/
theorem mc_whole {c : Curve} (h : Whole w c) {z : ℂ} (hz : z ∈ offTr c) : mc w c z = hm 4 w c z := by
  refine mc_eq ?_
  have h1 := obs_le h.facts (life0 h) (z := z) (by rw [h.path]; exact hz)
  exact h1

theorem pocket_off {p : Pocket} {c : Curve} (hp : p.ofChord c) {z : ℂ} (hz : z ∈ H) : localCoord p.chart z ∈ offTr c := by
  have h1 : localCoord p.chart z ∈ points p.dom := by rw [← (P25.gd_chart hp).2]; exact ⟨z, hz, rfl⟩
  obtain ⟨y, -, e⟩ := hp.2.2.2.1
  rw [e] at h1; exact connectedComponentIn_subset _ _ h1

theorem ae_nice (hl : w.legal) : ∀ᵐ c ∂chordal 4 w, Nice w c := by
  have hw := N5_2.ready_of_legal hl
  obtain ⟨G, hGm, hmap, hG⟩ := N4_5ObservableMean.exists_stage_reader four hw
  filter_upwards [hG, ae_whole hl, N4_5I.C3a 4 _ four hw hl] with c hc hW hgood
  obtain ⟨hpath, hf, hg, hs, hW0, htr, hlf⟩ := hc
  have hf4 : Facts w (G c) := ⟨hf, hg, hs, hW0, htr⟩
  have he : N78_Kmv.stageOf w c = G c := by
    have := N78_Kmv.stageOf_path (w := w) (N78_Kmv.regular_of_facts hf4 (by rw [hlf hl]; exact ENNReal.zero_lt_top)) hf4
    rwa [hpath] at this
  have hF (p : Pocket) (hp : p.eligible w (G c).path) := N4_5ZL.frozen_eligible 4 w hg hf hs hW0 htr hlf hp
  have hs := N4_5MeanObserveCorrect.meanObs_spec hg hf hs htr hlf hF
  rw [hpath, ← he] at hs
  refine { hW with good := hgood, mean := fun p hp => ?_ }
  obtain ⟨u, hu, hv⟩ := hs.2 p ⟨hp, Or.inr (Or.inl hl)⟩
  exact ⟨u, hu, fun z hz => by rw [mc_whole hW (pocket_off hp hz)]; exact hv z hz⟩

/-- **The characters of the field given the whole line.** -/
theorem whole_char (hl : w.legal) [IsFiniteMeasure (paired 4 w)] (Φ : HTest) : ∀ᵐ c ∂chordal 4 w,
    ∫ u, Complex.exp (Complex.I * (u Φ : ℂ)) ∂(paired 4 w).condKernel c = gCF (offTr c) (mc w c) Φ := by
  have hw := N5_2.ready_of_legal hl
  have hP : IsProbabilityMeasure (paired 4 w) := N4_5K.isProb_paired four hw
  obtain ⟨M, hMm, hM⟩ := N5_3Fin.single_char four hl
  have hfst : (paired 4 w).fst = chordal 4 w := N4_5ZT.paired_fst four.1 hw.1
  have hdis := (paired 4 w).disintegrate (paired 4 w).condKernel
  rw [hfst] at hdis
  have : IsProbabilityMeasure (chordal 4 w) := StageLaw.isProbabilityMeasure_chordal four.1 hw.1
  have hsob : ∀ᵐ c ∂chordal 4 w, ∀ᵐ u ∂(paired 4 w).condKernel c, NegSob (1 / 8) u := by
    have h := N4_7Reg.conj2 4 four _ hw
    rw [← hdis] at h
    filter_upwards [Measure.ae_ae_of_ae_compProd h] with c hc
    filter_upwards [hc] with u hu using hu _ (by norm_num)
  filter_upwards [hM, hsob, ae_nice hl] with c h1 h2 h3
  have hMm : ∀ z ∈ offTr c, M c z = mc w c z := fun z hz => by
    obtain ⟨p, hp, he⟩ := P25.good_pocket h3.good (A := connectedComponentIn (H \ c.finiteTrace) z) ⟨z, hz, rfl⟩
    have hzp : z ∈ points p.dom := he ▸ mem_connectedComponentIn hz
    rw [← (P25.gd_chart hp).2] at hzp
    obtain ⟨y, hy, rfl⟩ := hzp
    obtain ⟨u, hu, hv⟩ := h1.2.1 p hp
    obtain ⟨u', hu', hv'⟩ := h3.mean p hp
    rw [hv y hy, hv' y hy, InteractingSLE.PiecewiseConstant.eqOn_of_isBoundedHarmonicExtension
      (N4_5J.changes_finite hp _) hu hu' hy]
  refine P25.thru (K := c.finiteTrace) (C := bw w) rfl (show (0 : ℝ) < 1 / 8 by norm_num) (by norm_num)
    (h3.dim.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)))
    (meas_mc.comp (measurable_id.prodMk measurable_const : Measurable fun z : ℂ => (z, c))) (fun z _ => mc_le w c z)
    h2 (fun Ψ hΨ => ?_) Φ
  rw [h1.2.2.2 Ψ hΨ]
  have : ∫ z, M c z * Ψ z = ∫ z, mc w c z * Ψ z := by
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    by_cases hz : z ∈ tsupport Ψ
    · show M c z * Ψ z = _; rw [hMm z (hΨ hz)]
    · simp only [image_eq_zero_of_notMem_tsupport hz, mul_zero]
  unfold gCF
  rw [this]; rfl

/-- The characters of the field with the data of the word. -/
theorem word_char (w : Word) (Φ : HTest) :
    ∫ u, Complex.exp (Complex.I * (u Φ : ℂ)) ∂w.field 4 = gCF P25.HO (w.mean 4) Φ := by
  have hg := N25_2.gff_gffLaw N4_1.hWin_adm' (N4_1.locInt_mean' 4 w)
  have : IsProbabilityMeasure (gffLaw hWin (w.mean 4)) := hg.1
  unfold Word.field
  have hc := InteractingSLE.Exist.StagedLaw.integral_cexp_of_isZBGFFProcess hg.2.2 Φ
  simp only [id_eq] at hc
  rw [hc]
  unfold gCF
  congr 1

theorem meas_cexp (Φ : HTest) : Measurable fun u : HField => Complex.exp (Complex.I * (u Φ : ℂ)) := by
  have := E3.measurable_cis Φ
  convert this using 2 with u
  rw [cis, mul_comm]

/-- Integration of a disintegration. -/
theorem mean_char {ρ : Measure (Curve × HField)} [IsProbabilityMeasure ρ] {w : Word} (hsnd : ρ.map Prod.snd = w.field 4)
    {g : Curve → ℂ} {Φ : HTest} (h : ∀ᵐ d ∂ρ.fst, ∫ u, Complex.exp (Complex.I * (u Φ : ℂ)) ∂ρ.condKernel d = g d) :
    ∫ d, g d ∂ρ.fst = gCF P25.HO (w.mean 4) Φ := by
  have hi : Integrable (fun p : Curve × HField => Complex.exp (Complex.I * (p.2 Φ : ℂ))) ρ :=
    Integrable.of_bound ((meas_cexp Φ).comp measurable_snd).aestronglyMeasurable 1 (ae_of_all _ fun p => by
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I])
  have h1 : ∫ p, Complex.exp (Complex.I * (p.2 Φ : ℂ)) ∂ρ = ∫ d, ∫ u, Complex.exp (Complex.I * (u Φ : ℂ)) ∂ρ.condKernel d ∂ρ.fst := by
    conv_lhs => rw [← ρ.disintegrate ρ.condKernel]
    refine Measure.integral_compProd ?_
    rw [ρ.disintegrate ρ.condKernel]; exact hi
  rw [← integral_congr_ae h, ← h1, ← word_char w Φ, ← hsnd, integral_map measurable_snd.aemeasurable]
  exact (meas_cexp Φ).aestronglyMeasurable

theorem whole_id (hl : w.legal) (Φ : HTest) : ∫ c, gCF (offTr c) (mc w c) Φ ∂chordal 4 w = gCF P25.HO (w.mean 4) Φ := by
  have hw := N5_2.ready_of_legal hl
  have hP : IsProbabilityMeasure (paired 4 w) := N4_5K.isProb_paired four hw
  have h := whole_char hl Φ
  have e : (paired 4 w).fst = chordal 4 w := N4_5ZT.paired_fst four.1 hw.1
  rw [← e] at h ⊢
  exact mean_char (N37_3.paired_snd four.1 hw.1) h

theorem head_id (hl : w.legal) (h0 : 0 < T) (Φ : HTest) :
    ∫ c, gCF (offTr (sg w T c)) (mc w (sg w T c)) Φ ∂chordal 4 w = gCF P25.HO (w.mean 4) Φ := by
  have hw := N5_2.ready_of_legal hl
  have hP : IsProbabilityMeasure (hdLaw w T) := hd_prob hl
  have e : (hdLaw w T).fst = (chordal 4 w).map (sg w T) := hd_fst hl
  have hsnd : (hdLaw w T).map Prod.snd = w.field 4 := by
    rw [← N37_3.paired_snd four.1 hw.1]
    unfold hdLaw; rw [Measure.map_map measurable_snd meas_hd]; rfl
  have h : ∀ᵐ d ∂(hdLaw w T).fst, ∫ u, Complex.exp (Complex.I * (u Φ : ℂ)) ∂(hdLaw w T).condKernel d = gCF (offTr d) (mc w d) Φ := by
    rw [e]
    refine (ae_map_iff (meas_sg T).aemeasurable (measurableSet_eq_fun ?_ (meas_gCF Φ))).2 ((head_char hl h0).mono fun c h => h Φ)
    exact (meas_cexp Φ).stronglyMeasurable.integral_kernel.measurable
  have h1 := mean_char hsnd h
  rw [e, integral_map (meas_sg T).aemeasurable (meas_gCF Φ).aestronglyMeasurable] at h1
  exact h1

end CriticalFK.P464
