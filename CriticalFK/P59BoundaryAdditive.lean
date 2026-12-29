import CriticalFK.P59BoundarySurvival
import CriticalFK.P59BoundarySenetaHeyde

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P59.Boundary
open S32

lemma test_bound {K : Set ℝ} (hK : IsCompact K) {f : C(ℝ, ℝ)}
    (hf : NonnegTest K f) : ∃ M ≥ 0, ∀ x, |f x| ≤ M := by
  obtain ⟨M, hM⟩ := (hK.image f.continuous.abs).bddAbove
  refine ⟨max M 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x ∈ K
  · exact (hM (mem_image_of_mem _ hx)).trans (le_max_left _ _)
  · simpa only [test_eq_zero_off hf hx, abs_zero] using le_max_right M 0

lemma critical_eventually (a : ℝ) :
    ∀ᶠ p : ℝ × ℝ in criticalFilter, p.1 ∈ Icc (0 : ℝ) gapMax ∧ a ≤ p.2 :=
  (show ∀ᶠ δ in 𝓝[Icc (0 : ℝ) gapMax] 0, δ ∈ Icc (0 : ℝ) gapMax from
    self_mem_nhdsWithin).prod_mk (eventually_ge_atTop a)

lemma critical_additive_scale (t₀ C M : ℝ) :
    Tendsto (fun p : ℝ × ℝ => C * M * (p.1 + 1 / Real.sqrt (p.2 - t₀)))
      criticalFilter (𝓝 0) := by
  have hδ : Tendsto (fun p : ℝ × ℝ => p.1) criticalFilter (𝓝 (0 : ℝ)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).comp tendsto_fst
  have ht : Tendsto (fun p : ℝ × ℝ => p.2 - t₀) criticalFilter atTop := by
    apply tendsto_atTop.2
    intro a
    filter_upwards [critical_eventually (a + t₀)] with p hp
    linarith [hp.2]
  have hi := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp ht)
  simpa only [Function.comp_def, one_div, add_zero, mul_zero] using (hδ.add hi).const_mul (C * M)

lemma killedMass_integrable (hR : S31.A3_Regularity) (hA : S32.C0_Masses)
    {z : ℝ} {r : ℝ} {K : Set ℝ} {t₀ b T δ : ℝ}
    (ha : Admissible z r K t₀) (hb : 0 < b) (hT : t₀ ≤ T)
    (hδ : δ ∈ Icc (0 : ℝ) gapMax) (f : C(ℝ, ℝ)) (hf : NonnegTest K f) :
    Integrable (mass f (fun h x => if aliveEvent b t₀ T h x then
      exponential (U := S01.diskWindow z r) (criticalExponent - δ) T h x else 0)) (S01.diskLaw z r) := by
  have hmass := ((hA z r K t₀ ha b hb).2 t₀ le_rfl T hT δ hδ).2 f hf
    (exponential (criticalExponent - δ) T) (by simp)
  apply hmass.2.2.mono' (killedMass_aemeasurable hR ha hT f hf).aestronglyMeasurable
  filter_upwards [hmass.2.1] with h hh
  rw [Real.norm_eq_abs, abs_of_nonneg (killedMass_nonneg hf b t₀ T δ h)]
  exact killedMass_le_addMass hf b t₀ T δ h hh

lemma addMass_eq_killed_on_ceiling {U : Window} {K : Set ℝ} {f : C(ℝ, ℝ)}
    (hf : NonnegTest K f) {b t₀ T δ : ℝ} {h : Fld U}
    (hh : h ∈ ceiling K t₀ b) :
    addMass δ T f h = mass f (fun h x => if aliveEvent b t₀ T h x then
      exponential (criticalExponent - δ) T h x else 0) h := by
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    by_cases hx : x ∈ K
    · have halive : aliveEvent b t₀ T h x := by
        intro s hs
        have hs' := hh x hx s hs.1
        dsimp [S32.Kernel.deficit]
        linarith
      simp only [halive, if_pos]
    · simp only [test_eq_zero_off hf hx, zero_mul]

/-- Killing is removed only after its exceptional probability has been made
arbitrarily small. The deterministic bound tends to zero on the full joint filter. -/
theorem E0_JointAdditiveZero_from_inputs (hR : CriticalFK.S31.A3_Regularity)
    (hA : CriticalFK.S32.C0_Masses) (hD : CriticalFK.S32.D1_Ceilings)
    (hK : CriticalFK.S32.D3_KilledAdditive) : CriticalFK.S32.E0_JointAdditiveZero := by
  intro z r hr K hcompact hKD f hf
  letI := diskLaw_probability z r
  obtain ⟨t₀, ha, hceil⟩ := hD z r hr K hcompact hKD
  obtain ⟨M, hM, hfM⟩ := test_bound hcompact hf
  apply inMeasure_localize
  intro η hη
  have hc : Tendsto (fun b => 1 - S01.diskLaw z r (ceiling K t₀ b)) atTop (𝓝 0) := by
    simpa only [tsub_self] using
      ENNReal.Tendsto.sub
        (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ≥0∞)) atTop (𝓝 1))
        hceil (Or.inl (by simp))
  obtain ⟨b, hb, hsmall⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (hc.eventually (gt_mem_nhds hη))).exists
  obtain ⟨C, hC, hbound⟩ := hK z r K t₀ ha b hb
  refine ⟨ceiling K t₀ b,
    fun p : ℝ × ℝ => mass f (fun h x => if aliveEvent b t₀ p.2 h x then
      exponential (criticalExponent - p.1) p.2 h x else 0), ?_, ?_, ?_⟩
  · rw [measure_compl₀ (hA z r K t₀ ha b hb).1 (measure_ne_top _ _), measure_univ]
    exact hsmall.le
  · apply inMeasure_of_l1_bound (integrable_const (0 : ℝ))
      (b := fun p => C * M * (p.1 + 1 / Real.sqrt (p.2 - t₀)))
      ?_ (critical_additive_scale t₀ C M)
    filter_upwards [critical_eventually (2 * t₀ + 2)] with p hp
    have ht : t₀ ≤ p.2 := by linarith [ha.2.2.2.1, hp.2]
    refine ⟨killedMass_integrable hR hA ha hb ht hp.1 f hf, ?_⟩
    simpa only [sub_zero, abs_of_nonneg (killedMass_nonneg hf b t₀ p.2 p.1 _)] using
      hbound p.2 hp.2 p.1 hp.1 f hf M hM hfM
  · exact Filter.Eventually.of_forall fun p =>
      Filter.Eventually.of_forall fun h hh => addMass_eq_killed_on_ceiling hf hh

end CriticalFK.P59.Boundary
