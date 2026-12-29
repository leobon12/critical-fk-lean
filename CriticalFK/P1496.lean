import CriticalFK.P1496Mean
import CriticalFK.P1330Plan
import CriticalFK.P1298Positive
import CriticalFK.P1426
import CriticalFK.P1427
import CriticalFK.P1428Main
import CriticalFK.P1429

/-! `P1330.Gap2`: durations of all sweeps are tight at the peeling scale. A retained duration is a
block parameter. For a nuisance sweep the mean over the blocks of the unnormalized tail is small
(`P1496Mean`), and the normalizer is bounded below for bounded rows and small discrepancies. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1496
open I01

variable {c : FiniteChartCode}

/-- The scaled mean mass of long nuisance durations is small, uniformly in the size. -/
theorem tail_scaled (hc : c.Separable) (i : Fin c.key.schema.sweeps)
    (hi : ¬ c.sweepRetained i.val) (η : ℝ) (hη : 0 < η) : ∃ R : ℝ, ∀ P : ℝ, 1 < P →
      P1298.completionScale c P *
        ∫⁻ a, tailTotal c R P a i ∂(Measure.pi fun b => referenceBlockLaw c b P) ≤
          ENNReal.ofReal η := by
  obtain ⟨x, P₁, m, hx⟩ := P552.compilable_realized c hc.1
  have hle := (P1302.ends_total hx le_rfl fun _ _ => 0).1
  obtain ⟨C, hC, hjoint⟩ := P1302.fibre_joint hc
  have hs : c.key.schema.sweeps ≠ 0 := fun h => (Fin.cast h i).elim0
  set M := 8 ^ P1302.freeChunks c * C * 8 ^ (c.firsts - 2 * c.key.schema.sweeps) *
        10 ^ (c.key.schema.sweeps - 1) with hM
  have hM0 : 0 < M := by positivity
  refine ⟨4 - Real.log (η / (2 * M)), fun P hP => ?_⟩
  have hR : 2 * Real.exp (4 - (4 - Real.log (η / (2 * M)))) = η / M := by
    rw [sub_sub_cancel, Real.exp_log (by positivity)]; field_simp
  have h1 := tail_mean hc (R := 4 - Real.log (η / (2 * M))) hP i hi (hjoint P hP)
  rw [P1302.short_order hc hx hs hle hC (by positivity) hP, hR, ← hM,
    div_mul_cancel₀ _ hM0.ne', ENNReal.ofReal_mul hη.le] at h1
  calc _ ≤ P1298.completionScale c P *
        (ENNReal.ofReal η * ENNReal.ofReal (P1302.nuisanceScale c P)) := by gcongr
    _ = ENNReal.ofReal η *
        (P1298.completionScale c P * ENNReal.ofReal (P1302.nuisanceScale c P)) := by ring
    _ ≤ _ := mul_le_of_le_one_right' (scales_le c hP)

/-- Conditional tail given the blocks, where the normalizer is not small. -/
theorem tail_conditional (hc : c.Separable) {P κ : ℝ} (hP : 1 < P) (hκ : 0 < κ) (R : ℝ)
    (a : BlockAtoms c) (ha : a ∈ P1298.supported c) (i : Fin c.key.schema.sweeps)
    (h1 : ENNReal.ofReal κ ≤ P1298.completionScale c P * ∑' n, nuisanceMass c P a n) :
    nuisanceLaw c P a {n | R * F05.peelingTime P < ((n.2.2 i).length : ℝ)} ≤
      (ENNReal.ofReal κ)⁻¹ * (P1298.completionScale c P * tailTotal c R P a i) := by
  obtain ⟨t0, t1, he⟩ := P1298.nuisance_total c hc P hP a ha
  have hsum : S13.atomicLaw (nuisanceMass c P a)
      {n | R * F05.peelingTime P < ((n.2.2 i).length : ℝ)} = tailTotal c R P a i := by
    rw [S13.atomicLaw, Measure.sum_apply _ (Set.to_countable _).measurableSet]
    refine tsum_congr fun n => ?_
    rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply]
    by_cases hn : R * F05.peelingTime P < ((n.2.2 i).length : ℝ) <;> simp [hn]
  rw [he, Measure.smul_apply, smul_eq_mul, hsum, ← mul_assoc]
  rw [← P309.atomicLaw_univ] at h1
  set T := S13.atomicLaw (nuisanceMass c P a) univ
  refine mul_le_mul' ?_ le_rfl
  have hκ0 : ENNReal.ofReal κ ≠ 0 := (ENNReal.ofReal_pos.2 hκ).ne'
  calc T⁻¹ = (ENNReal.ofReal κ)⁻¹ * ENNReal.ofReal κ * T⁻¹ := by
        rw [ENNReal.inv_mul_cancel hκ0 ENNReal.ofReal_ne_top, one_mul]
    _ ≤ (ENNReal.ofReal κ)⁻¹ * (P1298.completionScale c P * T) * T⁻¹ := by gcongr
    _ = (ENNReal.ofReal κ)⁻¹ * P1298.completionScale c P * (T * T⁻¹) := by ring
    _ = _ := by rw [ENNReal.mul_inv_cancel t0 t1, mul_one]

/-- Tail of one nuisance duration under the completed reference law. -/
theorem tail_reference (hc : c.Separable) {P κ : ℝ} (hP : 1 < P) (hκ : 0 < κ) (R : ℝ)
    (i : Fin c.key.schema.sweeps) (Q : Set (BlockAtoms c))
    (hlow : ∀ a ∈ P1298.supported c, a ∉ Q → ENNReal.ofReal κ ≤
      P1298.completionScale c P * ∑' n, nuisanceMass c P a n) :
    completedReferenceLaw c P {k | R * F05.peelingTime P < ((k.2.2.2 i).length : ℝ)} ≤
      (Measure.pi fun b => referenceBlockLaw c b P) Q +
        (ENNReal.ofReal κ)⁻¹ * (P1298.completionScale c P *
          ∫⁻ a, tailTotal c R P a i ∂(Measure.pi fun b => referenceBlockLaw c b P)) := by
  have := fun b => P1298.blockLaw_probability c b P
  have hprob := fun a => P562.nuisanceLaw_probability c P a
  have hker := S13.kernelOrZero_markov (nuisanceLaw c P) (measurable_of_countable _) hprob
  let S : Set (RawChartKey c) := {k | R * F05.peelingTime P < ((k.2.2.2 i).length : ℝ)}
  have hS : MeasurableSet S := (Set.to_countable _).measurableSet
  change completedReferenceLaw c P S ≤ _
  rw [completedReferenceLaw, Measure.compProd_apply hS]
  have hQ : MeasurableSet Q := (Set.to_countable _).measurableSet
  have hbd : ∀ᵐ a ∂(Measure.pi fun b => referenceBlockLaw c b P),
      S13.kernelOrZero (nuisanceLaw c P) a (Prod.mk a ⁻¹' S) ≤
        Q.indicator 1 a + (ENNReal.ofReal κ)⁻¹ *
          (P1298.completionScale c P * tailTotal c R P a i) := by
    have hsup : ∀ᵐ a ∂(Measure.pi fun b => referenceBlockLaw c b P), a ∈ P1298.supported c :=
      P1298.blocks_supported c hc P hP
    filter_upwards [hsup] with a ha
    rw [S13.kernelOrZero_apply _ (measurable_of_countable _)]
    by_cases hq : a ∈ Q
    · rw [indicator_of_mem hq]
      have := hprob a
      exact prob_le_one.trans le_self_add
    · exact (tail_conditional hc hP hκ R a ha i (hlow a ha hq)).trans le_add_self
  refine (lintegral_mono_ae hbd).trans (le_of_eq ?_)
  rw [lintegral_add_right _ (measurable_of_countable _), lintegral_indicator_one hQ,
    lintegral_const_mul _ (measurable_of_countable _),
    lintegral_const_mul _ (measurable_of_countable _)]

/-- A continuous reading of the block parameters has uniform tails. -/
theorem block_tails (hB : I01.BlockReadoutBorel) {Ω : Type} [MeasurableSpace Ω]
    (p : PrimaryData Ω) (F : LocalReaders) (L : BlockLimits Ω) (hex : IsBlockExtraction p F L)
    (hc : c.Separable) (f : (Fin c.blocks → BlockParameter × BlockPayload) → ℝ)
    (hf : Continuous f) (hfm : Measurable f) (g : ℝ → RawChartKey c → ℝ)
    (heq : ∀ P (r : (b : Fin c.blocks) → LocalReading c b) z,
      f (recordOf c P r z).2 = g P z.1) :
    P1330.ScalarTails (fun j => completedReferenceLaw c (p.scale j)) (fun j => g (p.scale j)) := by
  apply P1330.scalarTails_of_tight_map _ _ fun _ => measurable_of_countable _
  refine ((P1330.block_marginal_tight hB Ω p F L hex c hc).map hf).subset ?_
  rintro _ ⟨j, rfl⟩
  refine ⟨_, mem_range_self j, ?_⟩
  rw [Measure.map_map hfm measurable_snd]
  exact P1330.scalarRecord_raw_projection hB c _ _ (hex.2.1.1 j c) _
    (hfm.comp measurable_snd) _ (heq _ _)

theorem parameter_duration (P : ℝ) (b : Fin c.blocks) (a : BlockAtom c b)
    (s : Fin (compiledLayout c b).sweeps.length) :
    (blockParameter a P).1 (c.dim b + s.val) = (a.1.1.1.1 s : ℝ) / F05.peelingTime P := by
  simp only [blockParameter]
  rw [List.append_assoc, List.getElem?_append_right (by simp),
    List.getElem?_append_left (by simp)]
  simp

theorem lower_mass (hc : c.Separable) : P1298.LowerMass c :=
  P1298.lower_mass c (P1429.nuisance_limit P1426.Gap1_of P1427.Gap2_of P1428.Gap3_of c hc)

theorem Gap2_of (hB : CriticalFK.I01.BlockReadoutBorel) : CriticalFK.P1330.Gap2 := by
  intro Ω _ p F L hex c hc i
  have hP : Tendsto p.scale atTop atTop := hex.1.1.1
  by_cases hi : c.sweepRetained i.val
  · obtain ⟨b, hb⟩ := hi
    obtain ⟨s, hs, hsi⟩ := List.getElem_of_mem hb
    have h := block_tails hB p F L hex hc
      (fun e => (e b).1.1 (c.dim b + s)) (by fun_prop) (by fun_prop)
      (fun P k => (blockParameter (k.1 b) P).1 (c.dim b + s)) (fun _ _ _ => rfl)
    have he : ∀ (P : ℝ) (k : RawChartKey c), (blockParameter (k.1 b) P).1 (c.dim b + s) =
        ((keyWord c k i.val).length : ℝ) / F05.peelingTime P := by
      intro P k
      rw [← hsi, P1298.keyWord_retained c hc k b s hs, List.length_ofFn]
      exact parameter_duration P b (k.1 b) ⟨s, hs⟩
    simpa only [he] using h
  · intro ε hε
    obtain ⟨δ, hδ, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal (3 * δ) ≤ ε := by
      by_cases ht : ε = ∞
      · exact ⟨1, one_pos, ht ▸ le_top⟩
      · refine ⟨ε.toReal / 3, div_pos (ENNReal.toReal_pos hε.ne' ht) (by norm_num), ?_⟩
        rw [mul_div_cancel₀ _ (by norm_num : (3:ℝ) ≠ 0), ENNReal.ofReal_toReal ht]
    have hrow := block_tails hB p F L hex hc
      (fun e => ∑ b, ∑ i : Fin (c.dim b), |(e b).1.1 i.val|) (by fun_prop) (by fun_prop)
      (fun P k => ∑ b, ∑ i, |P1298.rowsOf c P k.1 b i|)
      (fun P r z => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ =>
        congrArg abs (P1298.parameter_row c P b (z.1.1 b) i))
    obtain ⟨K, hK⟩ := hrow (ENNReal.ofReal δ) (ENNReal.ofReal_pos.2 hδ)
    obtain ⟨κ, P₀, hκ, hlow⟩ := lower_mass hc K
    obtain ⟨R, hR⟩ := tail_scaled hc i hi (κ * δ) (by positivity)
    have hd := (ENNReal.tendsto_nhds_zero.1 ((P1298.discrepancy_vanishes c κ hκ).comp hP))
      (ENNReal.ofReal δ) (ENNReal.ofReal_pos.2 hδ)
    refine ⟨R, ?_⟩
    filter_upwards [hK, hd, hP.eventually_gt_atTop 1, hP.eventually_ge_atTop P₀] with j h1 h2 h3 h4
    have hT := P1302.peelingTime_pos h3
    let A : Set (BlockAtoms c) := 
      {a | K < abs (∑ b, ∑ i, |P1298.rowsOf c (p.scale j) a b i|)}
    let D : Set (BlockAtoms c) := {a | κ ≤ P1298.discrepancySize c (p.scale j) a}
    have hA : (Measure.pi fun b => referenceBlockLaw c b (p.scale j)) A ≤ ENNReal.ofReal δ := by
      rw [← (P562.CompletedReferenceProbability_of c hc (p.scale j) h3).2,
        Measure.map_apply measurable_fst (to_countable _).measurableSet]
      exact h1
    have h5 := tail_reference hc h3 hκ R i (A ∪ D) (by
      intro a ha hq
      rw [mem_union, not_or] at hq
      refine hlow _ h4 h3 a ha (fun b i => ?_) (not_le.1 hq.2).le
      refine le_trans ?_ ((le_abs_self _).trans (not_lt.1 hq.1))
      exact (Finset.single_le_sum (f := fun i => |P1298.rowsOf c (p.scale j) a b i|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans
        (Finset.single_le_sum (f := fun b => ∑ i, |P1298.rowsOf c (p.scale j) a b i|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ b)))
    have hset : {k : RawChartKey c |
        R < |((keyWord c k i.val).length : ℝ) / F05.peelingTime (p.scale j)|} =
        {k | R * F05.peelingTime (p.scale j) < ((k.2.2.2 i).length : ℝ)} := by
      ext k
      have hk : keyWord c k i.val = k.2.2.2 i := by
        rw [P1298.keyWord_free c k _ hi, dite_eq_left i.isLt]
      simp only [mem_ofPred_eq, hk]
      rw [abs_of_nonneg (by positivity), lt_div_iff₀ hT]
    rw [hset]
    refine (h5.trans ?_).trans hδε
    calc _ ≤ (ENNReal.ofReal δ + ENNReal.ofReal δ) +
          (ENNReal.ofReal κ)⁻¹ * ENNReal.ofReal (κ * δ) :=
          add_le_add ((measure_union_le _ _).trans (add_le_add hA h2))
            (mul_le_mul' le_rfl (hR _ h3))
      _ = ENNReal.ofReal (3 * δ) := by
          rw [ENNReal.ofReal_mul hκ.le, ← mul_assoc,
            ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hκ).ne' ENNReal.ofReal_ne_top, one_mul,
            ← ENNReal.ofReal_add hδ.le hδ.le, ← ENNReal.ofReal_add (by positivity) hδ.le]
          congr 1; ring

end CriticalFK.P1496
