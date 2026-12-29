import CriticalFK.P192Sum
import Mathlib.Probability.ProductMeasure

/-! P192: correction of the first marginals. Where the weight is lost, a fresh sample of the
missing part of the law is put in; by Borel–Cantelli this happens finitely often. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace CriticalFK.P192

variable {E F : Type} [MeasurableSpace E] [StandardBorelSpace E] [MeasurableSpace F]
  [StandardBorelSpace F] {good : (ℕ → E) → F → Prop}

/-- The missing part, normalized. -/
def missing (μ lam : Measure E) : Measure E :=
  if (μ - lam) univ = 0 then μ else ((μ - lam) univ)⁻¹ • (μ - lam)

omit [StandardBorelSpace E] in
theorem missing_prob {μ lam : Measure E} [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (missing μ lam) := by
  unfold missing
  split_ifs with h
  · infer_instance
  · have : (μ - lam) univ ≠ ⊤ := ((Measure.sub_le (μ := μ) (ν := lam) univ).trans_lt (measure_lt_top μ univ)).ne
    exact ⟨by rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel h this]⟩

omit [StandardBorelSpace E] in
theorem missing_smul {μ lam : Measure E} [IsProbabilityMeasure μ] :
    (μ - lam) univ • missing μ lam = μ - lam := by
  unfold missing
  split_ifs with h
  · rw [h, zero_smul, Measure.measure_univ_eq_zero.1 h]
  · have : (μ - lam) univ ≠ ⊤ := ((Measure.sub_le (μ := μ) (ν := lam) univ).trans_lt (measure_lt_top μ univ)).ne
    rw [smul_smul, ENNReal.mul_inv_cancel h this, one_smul]

/-- Uniform numbers. -/
abbrev unif : Measure ℝ := volume.restrict (Icc 0 1)
instance unif_prob : IsProbabilityMeasure unif := ⟨by simp [unif]⟩

theorem unif_below {a : ℝ≥0∞} (ha : a ≤ 1) : unif {u | ENNReal.ofReal u < a} = a := by
  have ht : a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top ha
  obtain ⟨b, rfl⟩ : ∃ b : NNReal, (b : ℝ≥0∞) = a := ⟨a.toNNReal, ENNReal.coe_toNNReal ht⟩
  have hb : (b : ℝ) ≤ 1 := by exact_mod_cast ha
  have e : {u : ℝ | ENNReal.ofReal u < b} ∩ Icc 0 1 = Ico 0 (b : ℝ) := by
    ext u
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Icc, mem_Ico]
    rw [← ENNReal.ofReal_coe_nnreal]
    constructor
    · rintro ⟨h, h0, -⟩
      exact ⟨h0, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg h0).1 h⟩
    · rintro ⟨h0, h⟩
      exact ⟨(ENNReal.ofReal_lt_ofReal_iff_of_nonneg h0).2 h, h0, h.le.trans hb⟩
  have hm : MeasurableSet {u : ℝ | ENNReal.ofReal u < b} :=
    measurableSet_lt ENNReal.measurable_ofReal measurable_const
  rw [Measure.restrict_apply hm, e, Real.volume_Ico, sub_zero, ENNReal.ofReal_coe_nnreal]

abbrev Ext (E F : Type) := Rec E F × (ℕ → ℝ) × (ℕ → E)

/-- The corrected coupling. -/
def corrected (w : Ext E F) : (ℕ → E) × F :=
  (fun j => if ENNReal.ofReal (w.2.1 j) < w.1.2.2 j then w.1.1 j else w.2.2 j, w.1.2.1)

omit [StandardBorelSpace E] [StandardBorelSpace F] in
theorem measurable_kept (j : ℕ) :
    MeasurableSet {w : Ext E F | ENNReal.ofReal (w.2.1 j) < w.1.2.2 j} :=
  measurableSet_lt (ENNReal.measurable_ofReal.comp ((measurable_pi_apply j).comp measurable_snd.fst))
    ((measurable_pi_apply j).comp measurable_fst.snd.snd)

omit [StandardBorelSpace E] [StandardBorelSpace F] in
theorem measurable_corrected : Measurable (corrected : Ext E F → _) := by
  refine (Measurable.of_eval fun j => ?_).prodMk measurable_fst.snd.fst
  exact Measurable.ite (measurable_kept j) ((measurable_pi_apply j).comp measurable_fst.fst)
    ((measurable_pi_apply j).comp measurable_snd.snd)

omit [StandardBorelSpace E] [StandardBorelSpace F] in
/-- Integration of one coordinate of the correction. -/
theorem corrected_lintegral (R : Measure (Rec E F)) [IsProbabilityMeasure R] (κ : ℕ → Measure E)
    [∀ j, IsProbabilityMeasure (κ j)] (j : ℕ) {f : Rec E F × ℝ × E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ w, f (w.1, w.2.1 j, w.2.2 j)
        ∂(R.prod ((Measure.infinitePi fun _ : ℕ => unif).prod (Measure.infinitePi κ))) =
      ∫⁻ w, ∫⁻ u, ∫⁻ x, f (w, u, x) ∂κ j ∂unif ∂R := by
  have hU := (measurePreserving_eval_infinitePi (fun _ : ℕ => unif) j)
  have hK := (measurePreserving_eval_infinitePi κ j)
  have h := ((MeasurePreserving.id R).prod (hU.prod hK)).lintegral_comp hf
  refine h.trans ?_
  rw [lintegral_prod _ hf.aemeasurable]
  refine lintegral_congr fun w => ?_
  exact lintegral_prod _ (hf.comp (measurable_prodMk_left (x := w))).aemeasurable

/-- **Correction.** A coupling along a subsequence with summable losses gives a coupling with
the full first marginals, good almost surely. -/
theorem correct {μ : ℕ → Measure E} [∀ n, IsProbabilityMeasure (μ n)] {ν : Measure F}
    [IsProbabilityMeasure ν] (hg : TailGood good) {d : ℕ → ℕ} {R : Measure (Rec E F)}
    (h : Along μ ν good d R) (hs : ∑' j, ∫⁻ w, (1 - w.2.2 j) ∂R ≠ ⊤) :
    ∃ Q : Measure ((ℕ → E) × F), IsProbabilityMeasure Q ∧
      (∀ j, Q.map (fun x => x.1 j) = μ (d j)) ∧ Q.map Prod.snd = ν ∧ ∀ᵐ x ∂Q, good x.1 x.2 := by
  have hR : IsProbabilityMeasure R := by
    refine ⟨?_⟩
    have e := congrArg (fun m => m univ) h.right
    simp only [Measure.map_apply measurable_snd.fst MeasurableSet.univ, preimage_univ,
      measure_univ] at e
    exact e
  have hw (j : ℕ) : Measurable (fun w : Rec E F => w.2.2 j) :=
    (measurable_pi_apply j).comp measurable_snd.snd
  have hx (j : ℕ) : Measurable (fun w : Rec E F => w.1 j) := (measurable_pi_apply j).comp measurable_fst
  let lam : ℕ → Measure E := fun j => (R.withDensity (fun w => w.2.2 j)).map (fun w => w.1 j)
  let κ : ℕ → Measure E := fun j => missing (μ (d j)) (lam j)
  have hκ (j) : IsProbabilityMeasure (κ j) := missing_prob
  have hlamf (j) : IsFiniteMeasure (lam j) := isFiniteMeasure_of_le _ (h.left j)
  have hlam (j) (A : Set E) (hA : MeasurableSet A) :
      lam j A = ∫⁻ w, w.2.2 j * A.indicator 1 (w.1 j) ∂R := by
    change (Measure.map _ _) A = _
    rw [Measure.map_apply (hx j) hA, withDensity_apply _ (hx j hA), ← lintegral_indicator (hx j hA)]
    refine lintegral_congr fun w => ?_
    by_cases hwA : w.1 j ∈ A
    · rw [indicator_of_mem (by exact hwA), indicator_of_mem hwA, Pi.one_apply, mul_one]
    · rw [indicator_of_notMem (by exact hwA), indicator_of_notMem hwA, mul_zero]
  let P : Measure (Ext E F) := R.prod ((Measure.infinitePi fun _ : ℕ => unif).prod (Measure.infinitePi κ))
  have hP : IsProbabilityMeasure P := inferInstance
  have hloss (j) : ∫⁻ w, (1 - w.2.2 j) ∂R = (μ (d j) - lam j) univ := by
    have h1 : ∫⁻ w, w.2.2 j ∂R = lam j univ := by
      rw [hlam j _ MeasurableSet.univ]; simp
    have h2 : ∫⁻ w, w.2.2 j ∂R ≠ ⊤ := by rw [h1]; finiteness
    rw [lintegral_sub (hw j) h2 (h.le_one.mono fun w hw => hw j), h1,
      Measure.sub_apply MeasurableSet.univ (h.left j), lintegral_one,
      measure_univ (μ := R), measure_univ (μ := μ (d j))]
  refine ⟨P.map corrected, (Measure.isProbabilityMeasure_map_iff measurable_corrected.aemeasurable).2 hP,
    fun j => ?_, ?_, ?_⟩
  · have hj : Measurable (fun x : (ℕ → E) × F => x.1 j) := (measurable_pi_apply j).comp measurable_fst
    rw [Measure.map_map hj measurable_corrected]
    ext A hA
    rw [Measure.map_apply (hj.comp measurable_corrected) hA,
      ← lintegral_indicator_one ((hj.comp measurable_corrected) hA)]
    let f : Rec E F × ℝ × E → ℝ≥0∞ := fun q =>
      if ENNReal.ofReal q.2.1 < q.1.2.2 j then A.indicator 1 (q.1.1 j) else A.indicator 1 q.2.2
    have hf : Measurable f := by
      refine Measurable.ite (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd.fst)
        ((hw j).comp measurable_fst)) ?_ ?_
      · exact (measurable_one.indicator hA).comp ((hx j).comp measurable_fst)
      · exact (measurable_one.indicator hA).comp measurable_snd.snd
    have e : ∀ w : Ext E F, (((fun x : (ℕ → E) × F => x.1 j) ∘ corrected) ⁻¹' A).indicator 1 w =
        f (w.1, w.2.1 j, w.2.2 j) := by
      intro w
      change (A.indicator 1 (if _ then _ else _) : ℝ≥0∞) = _
      simp only [f]
      split_ifs <;> rfl
    rw [lintegral_congr e, corrected_lintegral R κ j hf]
    have e2 : ∀ᵐ w ∂R, ∫⁻ u, ∫⁻ x, f (w, u, x) ∂κ j ∂unif =
        w.2.2 j * A.indicator 1 (w.1 j) + (1 - w.2.2 j) * κ j A := by
      filter_upwards [h.le_one] with w hw1
      have hT : MeasurableSet {u : ℝ | ENNReal.ofReal u < w.2.2 j} :=
        measurableSet_lt ENNReal.measurable_ofReal measurable_const
      have e3 : ∀ u, ∫⁻ x, f (w, u, x) ∂κ j =
          {u : ℝ | ENNReal.ofReal u < w.2.2 j}.indicator (fun _ => A.indicator 1 (w.1 j)) u +
          {u : ℝ | ENNReal.ofReal u < w.2.2 j}ᶜ.indicator (fun _ => κ j A) u := by
        intro u
        by_cases hu : ENNReal.ofReal u < w.2.2 j
        · rw [indicator_of_mem (by exact hu), indicator_of_notMem
            (show u ∉ {u : ℝ | ENNReal.ofReal u < w.2.2 j}ᶜ from fun hc => hc hu), add_zero]
          simp only [f, hu, ite_true, lintegral_const, measure_univ, mul_one]
        · rw [indicator_of_notMem (by exact hu), indicator_of_mem (by exact hu), zero_add]
          simp only [f, hu, ite_false]
          exact lintegral_indicator_one hA
      rw [lintegral_congr e3, lintegral_add_left (measurable_const.indicator hT),
        lintegral_indicator hT, lintegral_indicator hT.compl, setLIntegral_const, setLIntegral_const,
        prob_compl_eq_one_sub hT, unif_below (hw1 j), mul_comm, mul_comm (κ j A)]
    have hm1 : Measurable (fun w : Rec E F => w.2.2 j * A.indicator 1 (w.1 j)) :=
      (hw j).mul ((measurable_one.indicator hA).comp (hx j))
    have hm2 : Measurable (fun w : Rec E F => 1 - w.2.2 j) := measurable_const.sub (hw j)
    rw [lintegral_congr_ae e2, lintegral_add_left hm1,
      ← hlam j A hA, lintegral_mul_const _ hm2, hloss]
    have e4 : (μ (d j) - lam j) univ * κ j A = (μ (d j) - lam j) A := by
      have := congrArg (fun m => m A) (missing_smul (μ := μ (d j)) (lam := lam j))
      simpa using this
    rw [e4, add_comm, ← Measure.add_apply, Measure.sub_add_cancel_of_le (h.left j)]
  · rw [Measure.map_map measurable_snd measurable_corrected]
    have e : (Prod.snd ∘ corrected : Ext E F → F) = (fun w => w.2.1) ∘ Prod.fst := rfl
    rw [e, ← Measure.map_map measurable_snd.fst measurable_fst]
    have : P.map Prod.fst = R := by
      rw [Measure.map_fst_prod, measure_univ, one_smul]
    rw [this, h.right]
  · refine ae_map_push measurable_corrected ?_
    have hk (j) : P {w | ENNReal.ofReal (w.2.1 j) < w.1.2.2 j}ᶜ = ∫⁻ w, (1 - w.2.2 j) ∂R := by
      let f : Rec E F × ℝ × E → ℝ≥0∞ := {q | ENNReal.ofReal q.2.1 < q.1.2.2 j}ᶜ.indicator 1
      have hS : MeasurableSet {q : Rec E F × ℝ × E | ENNReal.ofReal q.2.1 < q.1.2.2 j} :=
        measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd.fst) ((hw j).comp measurable_fst)
      rw [← lintegral_indicator_one (measurable_kept j).compl]
      refine (corrected_lintegral R κ j (f := f) (measurable_one.indicator hS.compl)).trans ?_
      refine lintegral_congr_ae ?_
      filter_upwards [h.le_one] with w hw1
      have hT : MeasurableSet {u : ℝ | ENNReal.ofReal u < w.2.2 j} :=
        measurableSet_lt ENNReal.measurable_ofReal measurable_const
      have e3 : ∀ u, ∫⁻ x, f (w, u, x) ∂κ j = {u : ℝ | ENNReal.ofReal u < w.2.2 j}ᶜ.indicator 1 u := by
        intro u
        change ∫⁻ x, {u : ℝ | ENNReal.ofReal u < w.2.2 j}ᶜ.indicator 1 u ∂κ j = _
        rw [lintegral_const, measure_univ, mul_one]
      rw [lintegral_congr e3, lintegral_indicator_one hT.compl, prob_compl_eq_one_sub hT,
        unif_below (hw1 j)]
    have hbc := ae_eventually_notMem (μ := P)
      (s := fun j => {w | ENNReal.ofReal (w.2.1 j) < w.1.2.2 j}ᶜ) (by simpa only [hk] using hs)
    have hgood : ∀ᵐ w ∂P, good w.1.1 w.1.2.1 :=
      Measure.quasiMeasurePreserving_fst.ae h.good
    filter_upwards [hbc, hgood] with w h1 h2
    refine hg _ _ h2 id tendsto_id _ (h1.mono fun j hj => ?_)
    exact ite_eq_left (not_not.1 hj)

/-- **Gluing of the pieces.** -/
theorem glue {μ : ℕ → Measure E} [∀ n, IsProbabilityMeasure (μ n)] {ν : Measure F}
    [IsProbabilityMeasure ν] (hg : TailGood good) {μp : ℕ → ℕ → Measure E} {νp : ℕ → Measure F}
    (hp : ∀ m, PieceCoupling (μp m) (νp m) good) (hμ : ∀ n, Measure.sum (fun m => μp m n) ≤ μ n)
    (hν : Measure.sum νp = ν) : S09.GoodSubsequences μ ν (fun _ => good) := by
  refine ⟨by simp, fun _ r hr => ?_⟩
  have hf (m) : IsFiniteMeasure (νp m) := isFiniteMeasure_of_le ν (hν ▸ Measure.le_sum νp m)
  obtain ⟨s, hs, hA⟩ := common_subsequence hg hp hr
  choose R hR using hA
  have hsum := along_sum hμ hR
  rw [hν] at hsum
  have hl := along_loss hsum
  have hex (j : ℕ) : ∀ᶠ i in atTop, ∫⁻ w, (1 - w.2.2 i) ∂Measure.sum R < (2 : ℝ≥0∞)⁻¹ ^ j :=
    hl.eventually_lt_const (ENNReal.pow_pos (by simp) j)
  obtain ⟨t, ht, htl⟩ := extraction_forall_of_eventually hex
  -- the same coupling, read along `t`
  let Φ : Rec E F → Rec E F := fun w => (fun j => w.1 (t j), w.2.1, fun j => w.2.2 (t j))
  have hΦ : Measurable Φ :=
    (Measurable.of_eval fun j => (measurable_pi_apply (t j)).comp measurable_fst).prodMk
      (measurable_snd.fst.prodMk
        (Measurable.of_eval fun j => (measurable_pi_apply (t j)).comp measurable_snd.snd))
  have := hsum.finite
  have hw (j : ℕ) : Measurable (fun w : Rec E F => w.2.2 j) :=
    (measurable_pi_apply j).comp measurable_snd.snd
  have hx (j : ℕ) : Measurable (fun w : Rec E F => w.1 j) := (measurable_pi_apply j).comp measurable_fst
  have hA' : Along μ ν good (r ∘ s ∘ t) ((Measure.sum R).map Φ) := by
    refine ⟨?_, ?_, fun j => ?_, ?_, ?_⟩
    · rw [Measure.map_map measurable_snd.fst hΦ]; exact hsum.right
    · exact ae_map_push hΦ (hsum.le_one.mono fun w hw j => hw (t j))
    · have e : ((Measure.sum R).map Φ).withDensity (fun w => w.2.2 j) =
          ((Measure.sum R).withDensity (fun w => w.2.2 (t j))).map Φ := by
        ext A hA
        rw [withDensity_apply _ hA, Measure.map_apply hΦ hA, withDensity_apply _ (hΦ hA),
          setLIntegral_map hA (hw j) hΦ]
      rw [e, Measure.map_map (hx j) hΦ]
      exact hsum.left (t j)
    · exact ae_map_push hΦ (hsum.keep.mono fun w hw => hw.comp ht.tendsto_atTop)
    · exact ae_map_push hΦ (hsum.good.mono fun w hw =>
        hg _ _ hw t ht.tendsto_atTop _ (Eventually.of_forall fun _ => rfl))
  obtain ⟨Q, hQ, h1, h2, h3⟩ := correct hg hA' (by
    have e (j) : ∫⁻ w, (1 - w.2.2 j) ∂(Measure.sum R).map Φ = ∫⁻ w, (1 - w.2.2 (t j)) ∂Measure.sum R :=
      lintegral_map (measurable_const.sub (hw j)) hΦ
    simp only [e]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun j => (htl j).le)
    rw [ENNReal.tsum_geometric]
    simp)
  have en (m : Measure E) [IsProbabilityMeasure m] : S09.normalizedFinite m = m := by
    simp [S09.normalizedFinite]
  have en' : S09.normalizedFinite ν = ν := by simp [S09.normalizedFinite]
  refine ⟨s ∘ t, hs.comp ht, Q, hQ, fun j => ?_, ?_, h3⟩
  · rw [en]; exact h1 j
  · rw [en']; exact h2

#print axioms glue
end CriticalFK.P192
