import CriticalFK.P1911Mass
import CriticalFK.P1758Count

/-! P1911: **the lower bound for the mass of the finite weights** (`normal_lower`), from the coupling `S09.C5_19`, Borel-Cantelli and Fatou. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P1911
open ST3 (Loop LoopCollection Occurrence occurrenceLoop ParametrizedLoop loopOf)
open S08 I01
open S09 (SphereSample SphereMarked SourceLoop Source FullLoopComparison intrinsicLength finiteSphereLaw sphereSamplingLaw normalizedFinite)

theorem sphere_probability (n : ℕ) : IsProbabilityMeasure (finiteSphereLaw n) := by
  have hp : IsProbabilityMeasure (ST1.sampleMeasure ⟨n + 1, Nat.succ_pos n⟩) := P191.sampleMeasure_probability _
  exact (Measure.isProbabilityMeasure_map_iff (P191.measurable_sigma_in (E := fun n => ST1.Sample n) _).aemeasurable).2 hp

theorem sphere_size (n : ℕ) : ∀ᵐ x ∂finiteSphereLaw n, (x.1 : ℕ) = n + 1 := by
  have m : MeasurableSet {x : S09.FiniteSample | (x.1 : ℕ) = n + 1} := by
    have : Measurable fun x : S09.FiniteSample => ((x.1 : ℕ+) : ℕ) := P191.measurable_sigma_out _ fun n => (measurable_const : Measurable fun _ : ST1.Sample n => (n : ℕ))
    exact this (measurableSet_singleton _)
  exact (ae_map_iff (P191.measurable_sigma_in (E := fun n => ST1.Sample n) _).aemeasurable m).2 (Eventually.of_forall fun _ => rfl)

/-- **The mass of the finite weights, in units, is at least the mean of the limit.** -/
theorem normal_lower (h19 : S09.C5_19) (hC : S02.CLE4SphereLaw) {ℓ : ST2.State × Loop → ℝ} (hℓ : P1758.IsLength ℓ)
    (hp : ∀ᵐ T ∂P701.sphereLoops, ∀ i : Occurrence T.2, 0 < ℓ (T.1, occurrenceLoop i)) :
    ∫⁻ T, ∫⁻ l, lengthWeight (ℓ (T.1, l)) ∂loopCounting T.2 ∂P701.sphereLoops ≤
      liminf (fun k => normal k (unitScale k) / unitWeight k) atTop := by
  simp only [mass_eq]
  refine le_of_forall_gt_imp_ge_of_dense fun b hb => ?_
  -- a sequence along which the means are below b and the loops off the windows are rare
  have h1 : ∀ j : ℕ, ∃ᶠ k in atTop, ∫⁻ x, mapSum x ∂finiteSphereLaw k < b ∧
      ∀ m ∈ Finset.range (j + 1), finiteSphereLaw k {x | Off (1 / ((m : ℝ) + 2)) ((m : ℝ) + 2) x} < (1 / 2) ^ j := fun j => by
    refine (frequently_lt_of_liminf_lt (by isBoundedDefault) hb).and_eventually ((Finset.eventually_all _).2 fun m _ => ?_)
    have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h2 : 1 / ((m : ℝ) + 2) < (m : ℝ) + 2 := by
      rw [div_lt_iff₀ (by positivity)]; nlinarith
    exact (off_small (by positivity) h2).eventually_lt_const (ENNReal.pow_pos (by simp) j)
  obtain ⟨r, hr, h2⟩ := extraction_forall_of_frequently h1
  have pS : IsProbabilityMeasure sphereSamplingLaw := P191.sampling_probability _ _
  obtain ⟨s, hs, Q, pQ, h3, h4, h5⟩ := h19.2 (by rw [measure_univ]; exact one_ne_zero) r hr
  have law : ∀ j, Q.map (fun x => x.1 j) = finiteSphereLaw (r (s j)) := fun j => by
    have := sphere_probability (r (s j))
    rw [h3 j]
    unfold normalizedFinite
    rw [measure_univ, inv_one, one_smul]
  have law2 : Q.map Prod.snd = sphereSamplingLaw := by
    rw [h4]
    unfold normalizedFinite
    rw [measure_univ, inv_one, one_smul]
  have mj : ∀ j, Measurable fun x : (ℕ → S09.FiniteSample) × SphereSample => x.1 j := fun j => (measurable_pi_apply j).comp measurable_fst
  -- Borel-Cantelli
  have hoff : ∀ᵐ x ∂Q, ∀ m : ℕ, ∀ᶠ j in atTop, ¬ Off (1 / ((m : ℝ) + 2)) ((m : ℝ) + 2) (x.1 j) := by
    refine ae_all_iff.2 fun m => ?_
    refine ae_eventually_notMem (s := fun j => {x : (ℕ → S09.FiniteSample) × SphereSample | Off (1 / ((m : ℝ) + 2)) ((m : ℝ) + 2) (x.1 j)}) ?_
    have e : ∀ j, Q {x | Off (1 / ((m : ℝ) + 2)) ((m : ℝ) + 2) (x.1 j)} ≤ (if j < m then 1 else 0) + (1 / 2) ^ j := fun j => by
      by_cases hj : j < m
      · rw [ite_eq_left hj]; exact prob_le_one.trans le_self_add
      · rw [ite_eq_right hj, zero_add]
        have e2 := (h2 (s j)).2 m (Finset.mem_range.2 (by have := hs.le_apply (x := j); omega))
        rw [← law j, Measure.map_apply (mj j) (off_measurable _ _)] at e2
        exact e2.le.trans (pow_le_pow_right_of_le_one' (by simp) hs.le_apply)
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum e)
    rw [ENNReal.tsum_add]
    refine ENNReal.add_ne_top.2 ⟨?_, ?_⟩
    · rw [tsum_eq_sum (s := Finset.range m) fun j hj => ite_eq_right fun h => hj (Finset.mem_range.2 h)]
      exact ENNReal.sum_ne_top.2 fun j _ => by split_ifs <;> simp
    · rw [ENNReal.tsum_geometric]
      simp
  have hsize : ∀ᵐ x ∂Q, ∀ j, ((x.1 j).1 : ℕ) = r (s j) + 1 := ae_all_iff.2 fun j => by
    have := sphere_size (r (s j))
    rw [← law j] at this
    exact ae_of_ae_map (mj j).aemeasurable this
  have hbase : ∀ᵐ x ∂Q, x.2.1.2.IsSimpleDisjoint ∧ ∀ k : Occurrence x.2.1.2, 0 < ℓ (x.2.1.1, occurrenceLoop k) ∧
      ℓ (x.2.1.1, occurrenceLoop k) = intrinsicLength x.2.1.1 (occurrenceLoop k) := by
    have a1 : ∀ᵐ T ∂P701.sphereLoops, T.2.IsSimpleDisjoint := Measure.quasiMeasurePreserving_snd.ae hC.2.2.2.1
    have a2 : ∀ᵐ T ∂P701.sphereLoops, T.2.IsSimpleDisjoint ∧ ∀ k : Occurrence T.2, 0 < ℓ (T.1, occurrenceLoop k) ∧
      ℓ (T.1, occurrenceLoop k) = intrinsicLength T.1 (occurrenceLoop k) := by
        filter_upwards [a1, hp, hℓ.2] with T b1 b2 b3
        exact ⟨b1, fun k => ⟨b2 k, b3 k⟩⟩
    rw [← P1758.sampling_fst] at a2
    have a3 := ae_of_ae_map measurable_fst.aemeasurable a2
    rw [← law2] at a3
    exact ae_of_ae_map measurable_snd.aemeasurable a3
  have low : ∀ᵐ x ∂Q, ∫⁻ l, lengthWeight (ℓ (x.2.1.1, l)) ∂loopCounting x.2.1.2 ≤ liminf (fun j => mapSum (x.1 j)) atTop := by
    filter_upwards [hoff, hsize, hbase, h5] with x a1 a2 ⟨a3, a4⟩ ⟨H, _, _, _, a5, _⟩
    refine sum_lower a5 a3 ?_ a4 a1
    simp only [a2]
    exact (tendsto_add_atTop_nat 1).comp (hr.comp hs).tendsto_atTop
  calc ∫⁻ T, ∫⁻ l, lengthWeight (ℓ (T.1, l)) ∂loopCounting T.2 ∂P701.sphereLoops
      = ∫⁻ T, ∫⁻ l, lengthWeight (ℓ (T.1, l)) ∂loopCounting T.2 ∂((Q.map Prod.snd).map Prod.fst) := by rw [law2, P1758.sampling_fst]
    _ ≤ ∫⁻ y, ∫⁻ l, lengthWeight (ℓ (y.1.1, l)) ∂loopCounting y.1.2 ∂(Q.map Prod.snd) := lintegral_map_le _ measurable_fst.aemeasurable
    _ ≤ ∫⁻ x, ∫⁻ l, lengthWeight (ℓ (x.2.1.1, l)) ∂loopCounting x.2.1.2 ∂Q :=
        lintegral_map_le (fun y : SphereSample => ∫⁻ l, lengthWeight (ℓ (y.1.1, l)) ∂loopCounting y.1.2) measurable_snd.aemeasurable
    _ ≤ ∫⁻ x, liminf (fun j => mapSum (x.1 j)) atTop ∂Q := lintegral_mono_ae low
    _ ≤ liminf (fun j => ∫⁻ x, mapSum (x.1 j) ∂Q) atTop := lintegral_liminf_le fun j => mapSum_measurable.comp (mj j)
    _ ≤ liminf (fun _ : ℕ => b) atTop := liminf_le_liminf (Eventually.of_forall fun j => by
        change ∫⁻ x, mapSum (x.1 j) ∂Q ≤ b
        rw [← lintegral_map mapSum_measurable (mj j), law j]
        exact (h2 (s j)).1.le)
    _ = b := liminf_const b

end CriticalFK.P1911
