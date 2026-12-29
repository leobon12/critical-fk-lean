import CriticalFK.P284Law
import CriticalFK.P284Dens
import CriticalFK.P284Unique

/-! P284: a short chain is unlikely: `P(length up to u ≤ x) ≤ exp(-u K x^{-b})`. So the moment of order `-b` is finite (clause 3 of `Q3_chain`)
and the law of the lengths is σ-finite. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
open CriticalFK.S41

namespace CriticalFK.P284

variable {γ b : ℝ} {ν : Measure HField}

/-- Both lengths up to `u`, of a point measure. -/
def two (γ u : ℝ) (N : Measure (ℝ × HField)) : ℝ × ℝ := ((lam γ .left u N).toReal, (lam γ .right u N).toReal)

theorem measurable_two (γ u : ℝ) : Measurable (two γ u) :=
  (measurable_lam γ .left u).ennreal_toReal.prodMk (measurable_lam γ .right u).ennreal_toReal

theorem lens_two (γ u : ℝ) (r : RawChain HField) : chainLens γ (upTo u r) = two γ u (pointMeasure r) := by
  unfold chainLens two; rw [chainLen_lam, chainLen_lam]

theorem measurable_sideLens' (γ : ℝ) : Measurable (sideLens γ) :=
  (P285.measurable_len γ .left).ennreal_toReal.prodMk (P285.measurable_len γ .right).ennreal_toReal

theorem nexp_ofReal {y : ℝ} (hy : 0 ≤ y) : POIA.nexp (ENNReal.ofReal y) = ENNReal.ofReal (Real.exp (-y)) := by
  unfold POIA.nexp
  rw [ite_eq_right ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hy]

theorem vol_Iic {u : ℝ} : (volume.restrict (Ioi (0 : ℝ))) (Iic u) = ENNReal.ofReal u := by
  rw [Measure.restrict_apply measurableSet_Iic, inter_comm, Ioi_inter_Iic, Real.volume_Ioc, sub_zero]

theorem small [SigmaFinite ν] {K : ℝ} (hK : 0 < K) {s : Side}
    (hT : ∀ z : ℝ, 0 < z → ν {h | ENNReal.ofReal z < len γ s h} = ENNReal.ofReal (K * z ^ (-b))) {u x : ℝ} (hu : 0 < u) (hx : 0 < x) :
    PP ν {r | chainLen γ s (upTo u r) ≤ ENNReal.ofReal x} ≤ ENNReal.ofReal (Real.exp (-(K * x ^ (-b) * u))) := by
  let S : Set (ℝ × HField) := Iic u ×ˢ {h | ENNReal.ofReal x < len γ s h}
  have mS : MeasurableSet S := measurableSet_Iic.prod (measurableSet_lt measurable_const (P285.measurable_len γ s))
  have h1 : S04J0.labelled ν S = ENNReal.ofReal (K * x ^ (-b) * u) := by
    rw [Measure.prod_prod, vol_Iic, hT x hx, ← ENNReal.ofReal_mul hu.le, mul_comm]
  have h2 := POIA.void (S04J0.isPoisson_poissonSeq (S04J0.labelled ν)) mS
  rw [h1, nexp_ofReal (by positivity)] at h2
  rw [← h2]
  refine measure_mono fun r hr => ?_
  refine (S04J0.pointMeasure_eq_zero mS).2 fun n q hq hS => ?_
  have h3 : len γ s q.2 ≤ chainLen γ s (upTo u r) := by
    rw [chainLen_upTo]
    refine le_trans ?_ (ENNReal.le_tsum n)
    simp only [hq, Option.elim_some, show q.1 ≤ u from hS.1, ite_true, le_refl]
  exact absurd (h3.trans hr) (not_le.2 hS.2)

/-- The moment of order `-b` is finite. -/
theorem moment_lt [SigmaFinite ν] (B : BD γ b ν) (s : Side) : ∫⁻ r, chainLen γ s (upTo 1 r) ^ (-b) ∂PP ν < ⊤ := by
  obtain ⟨K, hK, hT⟩ := B.tail s
  have hb := B.bpos
  have mw := measurable_w γ b s
  have e1 : ∫⁻ r, chainLen γ s (upTo 1 r) ^ (-b) ∂PP ν = ∫⁻ r, ENNReal.ofReal (chainLen γ s (upTo 1 r) ^ (-b)).toReal ∂PP ν := by
    refine lintegral_congr_ae ((ae_full B).mono fun r hr => (ENNReal.ofReal_toReal ?_).symm)
    exact ENNReal.rpow_ne_top_of_ne_zero (hr.len_pos s one_pos).ne' (hr.len_lt s 1).ne
  rw [e1, lintegral_eq_lintegral_meas_lt _ (.of_forall fun _ => ENNReal.toReal_nonneg) mw.ennreal_toReal.aemeasurable]
  have h1 : ∀ t ∈ Ioi (0 : ℝ), PP ν {r | t < (chainLen γ s (upTo 1 r) ^ (-b)).toReal} ≤ ENNReal.ofReal (Real.exp (-K * t)) := fun t ht => by
    have ht0 : (0 : ℝ) < t := ht
    have hx : 0 < t ^ (-b⁻¹) := Real.rpow_pos_of_pos ht0 _
    refine (measure_mono fun r hr => ?_).trans ((small hK hT one_pos hx).trans_eq ?_)
    · show chainLen γ s (upTo 1 r) ≤ _
      by_contra hc
      have h2 : chainLen γ s (upTo 1 r) ^ (-b) ≤ ENNReal.ofReal t := by
        have e : ENNReal.ofReal t = (ENNReal.ofReal (t ^ (-b⁻¹))) ^ (-b) := by
          rw [ENNReal.ofReal_rpow_of_pos hx, ← Real.rpow_mul ht0.le, neg_mul_neg, inv_mul_cancel₀ hb.ne', Real.rpow_one]
        rw [e, ENNReal.rpow_neg, ENNReal.rpow_neg]
        exact ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow (not_le.1 hc).le hb.le)
      exact absurd (show t < _ from hr) (not_lt.2 (ENNReal.toReal_le_of_le_ofReal ht0.le h2))
    · rw [← Real.rpow_mul ht0.le, neg_mul_neg, inv_mul_cancel₀ hb.ne', Real.rpow_one, mul_one, neg_mul]
  exact (setLIntegral_mono' measurableSet_Ioi h1).trans_lt (exp_neg_integrableOn_Ioi 0 hK).lintegral_lt_top

theorem moment_ne [SigmaFinite ν] (B : BD γ b ν) (s : Side) : ∫⁻ r, chainLen γ s (upTo 1 r) ^ (-b) ∂PP ν ≠ 0 := by
  intro h0
  have h1 : ∀ᵐ _r ∂PP ν, False := by
    filter_upwards [(lintegral_eq_zero_iff (measurable_w γ b s)).1 h0, ae_full B] with r h2 h3
    exact (ENNReal.rpow_pos (h3.len_pos s one_pos) (h3.len_lt s 1).ne).ne' h2
  exact absurd (measure_univ (μ := PP ν)) (by rw [ae_iff] at h1; simp at h1)

/-- **Clause 3.** -/
theorem by_props [SigmaFinite ν] (B : BD γ b ν) (s : Side) {T : ℝ} (hT : 0 < T) : IsFiniteMeasure (byν γ b ν s T) ∧ byν γ b ν s T ≠ 0 ∧
    ∀ᵐ r ∂byν γ b ν s T, Seen γ r ∧ chainLen γ s r = ENNReal.ofReal T := by
  have := std_chain
  have hb := B.bpos
  have m1 : Measurable fun r : RawChain HField => setChainLen γ s T (upTo 1 r) := (measurable_setChainLen γ s T).comp (measurable_upTo' 1)
  have hu : byν γ b ν s T univ = ENNReal.ofReal (b * T ^ (b - 1)) * ∫⁻ r, chainLen γ s (upTo 1 r) ^ (-b) ∂PP ν := by
    unfold byν
    rw [Measure.smul_apply, Measure.map_apply m1 MeasurableSet.univ, preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, smul_eq_mul]
  refine ⟨⟨by rw [hu]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (moment_lt B s)⟩, fun h0 => ?_, ?_⟩
  · have h1 : byν γ b ν s T univ = 0 := by rw [h0]; rfl
    rw [hu, mul_eq_zero] at h1
    refine h1.elim (ENNReal.ofReal_pos.2 (mul_pos hb (Real.rpow_pos_of_pos hT _))).ne' (moment_ne B s)
  · refine Measure.ae_smul_measure (ae_push' m1 ((withDensity_absolutelyContinuous _ _).ae_le ((ae_full B).mono fun r hr => ?_))) _
    refine ⟨hr.seen 1 _, ?_⟩
    have h1 := hr.len_pos s one_pos
    have h2 := hr.len_lt s 1
    have h3 := ENNReal.toReal_pos h1.ne' h2.ne
    rw [setChainLen_eq, chainLen_allShift]
    have hγ := B.γpos
    rw [show γ / 2 * (2 / γ * Real.log (T / (chainLen γ s (upTo 1 r)).toReal)) = Real.log (T / (chainLen γ s (upTo 1 r)).toReal) by field_simp,
      Real.exp_log (div_pos hT h3)]
    nth_rw 2 [← ENNReal.ofReal_toReal h2.ne]
    rw [← ENNReal.ofReal_mul (div_pos hT h3).le, div_mul_cancel₀ _ h3.ne']

/-- **Clause 1.** -/
theorem upTo_props [SigmaFinite ν] (B : BD γ b ν) : ∀ᵐ r ∂upToν ν, Seen γ r ∧ ∀ s, 0 < chainLen γ s r := by
  have := std_chain
  refine ae_push' measurable_upTo ?_
  have h1 : ∀ᵐ p ∂(volume.restrict (Ioi (0 : ℝ))).prod (PP ν), 0 < p.1 := Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
  have h2 : ∀ᵐ p ∂(volume.restrict (Ioi (0 : ℝ))).prod (PP ν), Full γ p.2 := Measure.quasiMeasurePreserving_snd.ae (ae_full B)
  filter_upwards [h1, h2] with p a c
  refine ⟨?_, fun s => c.len_pos s a⟩
  have := c.seen p.1 0
  rwa [allShift_zero] at this

/-! ## The law of the lengths -/

/-- The law of the two lengths. -/
def lawL (γ : ℝ) (ν : Measure HField) [SFinite ν] : Measure (ℝ × ℝ) := (upToν ν).map (chainLens γ)

theorem lint_lawL [SFinite ν] {g : ℝ × ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ p, g p ∂lawL γ ν = ∫⁻ u in Ioi 0, ∫⁻ r, g (chainLens γ (upTo u r)) ∂PP ν := by
  unfold lawL
  rw [lintegral_map hg (measurable_chainLens γ)]
  exact lint_upToν (F := fun r => g (chainLens γ r)) (hg.comp (measurable_chainLens γ))

theorem lawL_apply [SFinite ν] {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) :
    lawL γ ν A = ∫⁻ u in Ioi 0, PP ν {r | chainLens γ (upTo u r) ∈ A} := by
  rw [← lintegral_indicator_one hA, lint_lawL (measurable_one.indicator hA)]
  refine lintegral_congr fun u => ?_
  exact lintegral_indicator_one (μ := PP ν) (s := {r | chainLens γ (upTo u r) ∈ A}) (((measurable_chainLens γ).comp (measurable_upTo' u)) hA)

theorem Full.mem {r : RawChain HField} (H : Full γ r) {u : ℝ} (hu : 0 < u) : chainLens γ (upTo u r) ∈ quadrant :=
  ⟨ENNReal.toReal_pos (H.len_pos _ hu).ne' (H.len_lt _ u).ne, ENNReal.toReal_pos (H.len_pos _ hu).ne' (H.len_lt _ u).ne⟩

theorem lawL_compl [SigmaFinite ν] (B : BD γ b ν) : lawL γ ν quadrantᶜ = 0 := by
  rw [lawL_apply measurableSet_quadrant.compl, setLIntegral_congr_fun measurableSet_Ioi (g := fun _ => 0) fun u hu => ?_, lintegral_zero]
  exact measure_eq_zero_iff_ae_notMem.2 ((ae_full B).mono fun r hr h => h (hr.mem hu))

theorem lawL_sigmaFinite [SigmaFinite ν] (B : BD γ b ν) : SigmaFinite (lawL γ ν) := by
  obtain ⟨K, hK, hT⟩ := B.tail .left
  let S : ℕ → Set (ℝ × ℝ) := fun n => {p | p.1 ≤ (n : ℝ) + 1}
  refine Measure.sigmaFinite_of_countable (S := range S) (countable_range S) ?_ ?_
  · rintro _ ⟨n, rfl⟩
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [lawL_apply (measurableSet_le measurable_fst measurable_const)]
    have hc : 0 < K * ((n : ℝ) + 1) ^ (-b) := by positivity
    refine (setLIntegral_mono' measurableSet_Ioi (g := fun u => ENNReal.ofReal (Real.exp (-(K * ((n : ℝ) + 1) ^ (-b)) * u))) fun u hu => ?_).trans_lt
      (exp_neg_integrableOn_Ioi 0 hc).lintegral_lt_top
    rw [neg_mul]
    refine (measure_mono_ae ((ae_full B).mono fun r hr h => ?_)).trans (small hK hT hu hn)
    exact ENNReal.le_ofReal_iff_toReal_le (hr.len_lt _ u).ne hn.le |>.2 h
  · refine eq_univ_of_forall fun p => ?_
    obtain ⟨n, hn⟩ := exists_nat_ge p.1
    exact ⟨S n, ⟨n, rfl⟩, by show p.1 ≤ (n : ℝ) + 1; linarith⟩

end CriticalFK.P284
