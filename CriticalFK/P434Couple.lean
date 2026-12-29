import CriticalFK.P434Density
import Mathlib.Probability.ProductMeasure

/-! P434, part 4: a coupling lemma. Samples `Y n` which have the law `ν n` under densities tending to 1 are put on one probability space, with
their exact laws, so that almost surely the `n`-th sample is `Y n` for all large `n`; and the diagonal choice of the radii. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.P434

/-- The uniform law on `(0,1)`. -/
def unif : Measure ℝ := volume.restrict (Ioo 0 1)

instance : IsProbabilityMeasure unif := ⟨by simp [unif]⟩

theorem unif_le {a : ℝ≥0∞} (ha : a ≤ 1) : unif {u | ENNReal.ofReal u ≤ a} = a := by
  have hat : a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top ha
  have h1 : a.toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top ha
  have e : {u : ℝ | ENNReal.ofReal u ≤ a} = Iic a.toReal := by
    ext u; exact ENNReal.ofReal_le_iff_le_toReal hat
  rw [e, unif, Measure.restrict_apply measurableSet_Iic, ← ENNReal.ofReal_toReal hat]
  have h2 : volume (Ioo (0 : ℝ) a.toReal) = ENNReal.ofReal a.toReal := by simp
  have h3 : volume (Ioc (0 : ℝ) a.toReal) = ENNReal.ofReal a.toReal := by simp
  simp only [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
  refine le_antisymm ?_ ?_
  · rw [← h3]; exact measure_mono fun u hu => ⟨hu.2.1, hu.1⟩
  · rw [← h2]; exact measure_mono fun u hu => ⟨hu.2.le, hu.1, hu.2.trans_le h1⟩

theorem couple {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S] (P : Measure Ω) [IsProbabilityMeasure P] {ν : ℕ → Measure S}
    [∀ n, IsProbabilityMeasure (ν n)] {a : ℕ → Ω → ℝ≥0∞} (ha : ∀ n, Measurable (a n)) (ha1 : ∀ n ω, a n ω ≤ 1) {Y : ℕ → Ω → S}
    (hY : ∀ n, Measurable (Y n)) (h : ∀ n, (P.withDensity (a n)).map (Y n) ≤ ν n) (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => a n ω) atTop (𝓝 1)) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (_ : IsProbabilityMeasure P') (π : Ω' → Ω) (W : ℕ → Ω' → S),
      MeasurePreserving π P' P ∧ (∀ n, Measurable (W n) ∧ P'.map (W n) = ν n) ∧
      ∀ᵐ x ∂P', ∀ᶠ n in atTop, W n x = Y n (π x) ∧ 0 < a n (π x) := by
  classical
  set μ : ℕ → Measure S := fun n => (P.withDensity (a n)).map (Y n) with hμ
  have hμf : ∀ n, IsFiniteMeasure (μ n) := fun n => ⟨(h n univ).trans_lt (by simp)⟩
  set r : ℕ → Measure S := fun n => ν n - μ n with hr
  have hrs : ∀ n, r n + μ n = ν n := fun n => Measure.sub_add_cancel_of_le (h n)
  have hrf : ∀ n, r n univ ≠ ⊤ := fun n => ne_top_of_le_ne_top (measure_ne_top (ν n) univ) (by rw [← hrs n]; simp)
  set ρ : ℕ → Measure S := fun n => if r n univ = 0 then ν n else (r n univ)⁻¹ • r n with hρ
  have hρp : ∀ n, IsProbabilityMeasure (ρ n) := fun n => by
    simp only [hρ]
    by_cases h0 : r n univ = 0
    · rw [ite_eq_left h0]; infer_instance
    · rw [ite_eq_right h0]; exact ⟨by simp [ENNReal.inv_mul_cancel h0 (hrf n)]⟩
  have hρr : ∀ n, r n univ • ρ n = r n := fun n => by
    simp only [hρ]
    by_cases h0 : r n univ = 0
    · rw [h0, zero_smul, Measure.measure_univ_eq_zero.1 h0]
    · rw [ite_eq_right h0, smul_smul, ENNReal.mul_inv_cancel h0 (hrf n), one_smul]
  have hμu : ∀ n, μ n univ = ∫⁻ ω, a n ω ∂P := fun n => by
    simp only [hμ]; rw [Measure.map_apply (hY n) MeasurableSet.univ, preimage_univ, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  set P' := (P.prod unif).prod (Measure.infinitePi ρ) with hP'
  set A : ℕ → Set ((Ω × ℝ) × (ℕ → S)) := fun n => {x | ENNReal.ofReal x.1.2 ≤ a n x.1.1} with hA
  have hAm : ∀ n, MeasurableSet (A n) := fun n =>
    measurableSet_le (ENNReal.measurable_ofReal.comp measurable_fst.snd) ((ha n).comp measurable_fst.fst)
  set W : ℕ → (Ω × ℝ) × (ℕ → S) → S := fun n x => if x ∈ A n then Y n x.1.1 else x.2 n with hW
  have hWm : ∀ n, Measurable (W n) := fun n =>
    Measurable.ite (hAm n) ((hY n).comp measurable_fst.fst) ((measurable_pi_apply n).comp measurable_snd)
  have hπ : MeasurePreserving (fun x : (Ω × ℝ) × (ℕ → S) => x.1.1) P' P := measurePreserving_fst.comp measurePreserving_fst
  refine ⟨_, inferInstance, P', inferInstance, fun x => x.1.1, W, hπ, fun n => ⟨hWm n, ?_⟩, ?_⟩
  · refine Measure.ext_of_lintegral _ fun F hF => ?_
    rw [lintegral_map hF (hWm n)]
    set J := ∫⁻ s, F s ∂ρ n with hJ
    have hin : ∀ y : Ω × ℝ, ∫⁻ s, F (W n (y, s)) ∂Measure.infinitePi ρ =
        {u | ENNReal.ofReal u ≤ a n y.1}.indicator (fun _ => F (Y n y.1)) y.2 + {u | ENNReal.ofReal u ≤ a n y.1}ᶜ.indicator (fun _ => J) y.2 := by
      intro y
      by_cases hy : ENNReal.ofReal y.2 ≤ a n y.1
      · have : ∀ s, W n (y, s) = Y n y.1 := fun s => ite_eq_left hy
        simp [this, hy]
      · have : ∀ s, W n (y, s) = s n := fun s => ite_eq_right hy
        simp only [this]
        rw [(measurePreserving_eval_infinitePi ρ n).lintegral_comp hF]
        simp [hy, hJ]
    have hB : ∀ ω, MeasurableSet {u : ℝ | ENNReal.ofReal u ≤ a n ω} := fun ω => measurableSet_le ENNReal.measurable_ofReal measurable_const
    have hFW : Measurable fun x => F (W n x) := hF.comp (hWm n)
    rw [hP', lintegral_prod _ hFW.aemeasurable, lintegral_prod _ hFW.lintegral_prod_right'.aemeasurable]
    have h2 : ∀ ω, ∫⁻ u, ∫⁻ s, F (W n ((ω, u), s)) ∂Measure.infinitePi ρ ∂unif = a n ω * F (Y n ω) + (1 - a n ω) * J := by
      intro ω
      simp only [hin (ω, _)]
      rw [lintegral_add_left (measurable_const.indicator (hB ω)), lintegral_indicator_const (hB ω), lintegral_indicator_const (hB ω).compl,
        measure_compl (hB ω) (measure_ne_top _ _), unif_le (ha1 n ω), measure_univ, mul_comm, mul_comm J]
    have h1a : Measurable fun ω => 1 - a n ω := measurable_const.sub (ha n)
    have hint : ∫⁻ ω, a n ω ∂P ≠ ⊤ := by rw [← hμu]; exact measure_ne_top _ _
    have hru : ∫⁻ ω, (1 - a n ω) ∂P = r n univ := by
      rw [lintegral_sub (ha n) hint (ae_of_all _ (ha1 n)), lintegral_const, measure_univ, mul_one, ← hμu]
      have := congrArg (fun m : Measure S => m univ) (hrs n)
      simp only [Measure.add_apply, measure_univ] at this
      rw [← this, ENNReal.add_sub_cancel_right (measure_ne_top _ _)]
    calc ∫⁻ ω, ∫⁻ u, ∫⁻ s, F (W n ((ω, u), s)) ∂Measure.infinitePi ρ ∂unif ∂P
        = ∫⁻ ω, (a n ω * F (Y n ω) + (1 - a n ω) * J) ∂P := lintegral_congr h2
      _ = ∫⁻ s, F s ∂μ n + r n univ * J := by
          rw [lintegral_add_left (show Measurable fun ω => a n ω * F (Y n ω) from (ha n).mul (hF.comp (hY n))), lintegral_mul_const _ h1a, hru]
          congr 1
          simp only [hμ]
          rw [lintegral_map hF (hY n), lintegral_withDensity_eq_lintegral_mul _ (ha n) (show Measurable fun ω => F (Y n ω) from hF.comp (hY n))]
          rfl
      _ = ∫⁻ s, F s ∂ν n := by
          rw [hJ, ← smul_eq_mul, ← lintegral_smul_measure, hρr, add_comm, ← lintegral_add_measure, hrs]
  · have hu : ∀ᵐ x ∂P', x.1.2 ∈ Ioo (0 : ℝ) 1 :=
      (measurePreserving_snd.comp measurePreserving_fst : MeasurePreserving (fun x : (Ω × ℝ) × (ℕ → S) => x.1.2) P' unif).quasiMeasurePreserving.ae
        (ae_restrict_mem measurableSet_Ioo)
    filter_upwards [hu, hπ.quasiMeasurePreserving.ae hlim] with x hx hl
    have h1 : ENNReal.ofReal x.1.2 < 1 := by rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 hx.2
    filter_upwards [hl.eventually (lt_mem_nhds h1)] with n hn
    exact ⟨ite_eq_left (show x ∈ A n from hn.le), lt_of_le_of_lt zero_le hn⟩

/-- **The diagonal choice.** -/
theorem diagonal {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {Z : ℕ → ℕ → Ω → ℝ} (hZ : ∀ m n, Measurable (Z m n))
    (h : ∀ m, ∀ᵐ ω ∂P, Tendsto (fun n => Z m n ω) atTop (𝓝 1)) {p : ℕ → ℕ → Prop} (hp : ∀ m, ∀ᶠ n in atTop, p m n) :
    ∃ m : ℕ → ℕ, Tendsto m atTop atTop ∧ (∀ᶠ n in atTop, p (m n) n) ∧ ∀ᵐ ω ∂P, Tendsto (fun n => Z (m n) n ω) atTop (𝓝 1) := by
  classical
  set ε : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1) with hε
  have hε0 : ∀ m, 0 < ε m := fun m => by simp only [hε]; positivity
  have hεl : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  set A : ℕ → ℕ → Set Ω := fun m N => ⋃ n ≥ N, {ω | ε m ≤ |Z m n ω - 1|} with hA
  have hAm : ∀ m N, MeasurableSet (A m N) := fun m N => MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ =>
    measurableSet_le measurable_const ((hZ m n).sub_const 1).abs
  have hAl : ∀ m, Tendsto (fun N => P (A m N)) atTop (𝓝 0) := by
    intro m
    have hanti : Antitone (A m) := fun N N' hN => by
      simp only [hA]
      exact iUnion₂_subset fun n hn => subset_iUnion₂_of_subset n (le_trans hN hn) subset_rfl
    have h0 : P (⋂ N, A m N) = 0 := by
      refine measure_mono_null (t := {ω | ¬ Tendsto (fun n => Z m n ω) atTop (𝓝 1)}) (fun ω hω hl => ?_) (ae_iff.1 (h m))
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hl (ε m) (hε0 m)
      obtain ⟨n, hn, hh⟩ := mem_iUnion₂.1 (mem_iInter.1 hω N)
      exact absurd (hN n hn) (not_lt.2 hh)
    rw [← h0]
    exact tendsto_measure_iInter_atTop (fun N => (hAm m N).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  have hex : ∀ m, ∀ᶠ N in atTop, P (A m N) ≤ (2⁻¹ : ℝ≥0∞) ^ m ∧ ∀ n ≥ N, p m n := fun m =>
    ((hAl m).eventually (ge_mem_nhds (ENNReal.pow_pos (by simp) m))).and (eventually_atTop.2 (by
      obtain ⟨N, hN⟩ := eventually_atTop.1 (hp m)
      exact ⟨N, fun N' hN' n hn => hN n (le_trans hN' hn)⟩))
  obtain ⟨φ, hφ, hφ2⟩ := extraction_forall_of_eventually hex
  have hle : ∀ n ≥ φ 0, φ (Nat.findGreatest (fun k => φ k ≤ n) n) ≤ n := fun n hn =>
    Nat.findGreatest_spec (P := fun k => φ k ≤ n) (Nat.zero_le n) hn
  have hge : ∀ k, ∀ n ≥ φ k, k ≤ Nat.findGreatest (fun k => φ k ≤ n) n := fun k n hn =>
    Nat.le_findGreatest ((hφ.id_le k).trans hn) hn
  have hm : Tendsto (fun n => Nat.findGreatest (fun k => φ k ≤ n) n) atTop atTop := tendsto_atTop_atTop.2 fun k => ⟨φ k, hge k⟩
  refine ⟨_, hm, eventually_atTop.2 ⟨φ 0, fun n hn => (hφ2 _).2 n (hle n hn)⟩, ?_⟩
  have hBC := ae_eventually_notMem (μ := P) (s := fun m => A m (φ m)) (ne_top_of_le_ne_top (by simp [ENNReal.tsum_geometric])
    (ENNReal.tsum_le_tsum fun m => (hφ2 m).1))
  filter_upwards [hBC] with ω hω
  have h1 : ∀ᶠ n in atTop, |Z (Nat.findGreatest (fun k => φ k ≤ n) n) n ω - 1| ≤ ε (Nat.findGreatest (fun k => φ k ≤ n) n) := by
    filter_upwards [hm.eventually hω, eventually_ge_atTop (φ 0)] with n hn h0
    by_contra hc
    exact hn (mem_iUnion₂.2 ⟨n, hle n h0, (not_le.1 hc).le⟩)
  exact tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) h1 (hεl.comp hm))

end CriticalFK.P434
