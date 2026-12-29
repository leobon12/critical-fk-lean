import CriticalFK.P61BoundaryCellMoments
import CriticalFK.P61BoundaryCovering
import CriticalFK.P61BoundaryTests
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint Metric
open scoped ENNReal NNReal Classical
namespace CriticalFK.P61.Boundary
open S32

lemma diagonal_integral_tendsto {K : Set ℝ} {H : ℝ × ℝ → ℝ}
    (hH : Integrable H (pairVolume K)) {d : ℕ → ℝ} (hd : Tendsto d atTop (𝓝 0)) :
    Tendsto (fun k => ∫ q in {q : ℝ × ℝ | ‖q.1-q.2‖ ≤ d k}, H q ∂pairVolume K)
      atTop (𝓝 0) := by
  have hm k : MeasurableSet {q : ℝ × ℝ | ‖q.1-q.2‖ ≤ d k} :=
    (isClosed_le (continuous_fst.sub continuous_snd).norm continuous_const).measurableSet
  simp_rw [← integral_indicator (hm _)]
  have ht := tendsto_integral_of_dominated_convergence (fun q => ‖H q‖)
    (fun k => hH.aestronglyMeasurable.indicator (hm k)) hH.norm
    (fun k => ae_of_all _ fun q => norm_indicator_le_norm_self _ _)
    (show ∀ᵐ q ∂pairVolume K, Tendsto
      (fun k => {q : ℝ × ℝ | ‖q.1-q.2‖ ≤ d k}.indicator H q) atTop (𝓝 (0 : ℝ)) from ?_)
  · simpa using ht
  filter_upwards [pairVolume_ae_ne K] with q hq
  have hp : 0 < ‖q.1-q.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hq)
  apply tendsto_const_nhds.congr'
  filter_upwards [hd.eventually (gt_mem_nhds hp)] with k hk
  exact (indicator_of_notMem (show q ∉ {q : ℝ × ℝ | ‖q.1-q.2‖ ≤ d k}
    from not_le.mpr hk) H).symm

lemma singleton_integral_le {U : Set ℝ} {μ : Measure ℝ} (hμ : S04.LocalFiniteOn U μ)
    {K : Set ℝ} (hK : IsCompact K) (hKU : K ⊆ U)
    {f : C(ℝ, ℝ)} (hf : NonnegTest K f) (x : ℝ) :
    μ.real {x} * f x ≤ ∫ y, f y ∂μ := by
  have hi := integrable_test hμ
    (show TestIn U f from
      ⟨hK.of_isClosed_subset (isClosed_tsupport _) hf.1, hf.1.trans hKU⟩)
  simpa only [integral_singleton, smul_eq_mul] using
    (setIntegral_le_integral (s := {x}) hi (ae_of_all _ hf.2))

lemma atom_ceiling_bound (hF : F0_CellControl) {N : ℕ} {τ : ℝ}
    (hτ : 1 < τ) (hN : IsEmpty (Besicovitch.SatelliteConfig ℝ N τ))
    {z : ℝ} {r : ℝ} {K L : Set ℝ} {t₀ : ℝ} (hA : Admissible z r K t₀)
    (hL : IsCompact L) {e : ℝ} (he : 0 < e)
    (hLK : ∀ x ∈ L, closedBall x e ⊆ K) {b : ℝ} (hb : 0 < b) {η : ℝ} (hη : 0 < η) :
    S01.diskLaw z r {h | h ∈ ceiling K t₀ b ∧
      ∃ x ∈ L, η < (diskChaos z r h).real {x}} = 0 := by
  let P := S01.diskLaw z r
  let A := {h : Fld (S01.diskWindow z r) | h ∈ ceiling K t₀ b ∧
    ∃ x ∈ L, η < (diskChaos z r h).real {x}}
  let ε := η / (2 * ((N : ℝ) + 1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨C, hC, H, hH⟩ := hF z r K t₀ hA b hb
  have hnBound : ∀ n ≥ 2*t₀+2, P A ≤ ENNReal.ofReal (C*n^(-1/8:ℝ)/ε) := by
    intro n hn
    let ρ : ℕ → ℝ := fun k => min e (1 / ((k : ℝ) + 1))
    have hρ k : 0 < ρ k := lt_min he (by positivity)
    have hρt : Tendsto ρ atTop (𝓝 0) := by
      have ht : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa only [ρ, min_eq_right he.le] using
        (tendsto_const_nhds (x := e)).min ht
    have hdiag := diagonal_integral_tendsto (hH n hn).1
      (by simpa only [mul_zero] using hρt.const_mul 2)
    have hlim : Tendsto (fun k => ENNReal.ofReal
        (C*n^(-1/8:ℝ)/ε + C/ε^2 * ∫ q in {q : ℝ × ℝ | ‖q.1-q.2‖ ≤ 2*ρ k},
          H n q ∂pairVolume K)) atTop (𝓝 (ENNReal.ofReal (C*n^(-1/8:ℝ)/ε))) := by
      simpa only [Function.comp_def, mul_zero, add_zero] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_const_nhds.add (hdiag.const_mul (C/ε^2)))
    apply ge_of_tendsto hlim
    exact Eventually.of_forall fun k => by
      obtain ⟨m, f, hf, hfs, hdiam, hcover⟩ := small_test_cover hτ hN hL (hρ k)
        (fun x hx => (closedBall_subset_closedBall (min_le_left _ _)).trans (hLK x hx))
      apply le_trans (measure_mono_ae ?_)
        ((hH n hn).2.2 m f hf hfs (2*ρ k) (by positivity) hdiam ε hε)
      filter_upwards [diskChaos_local z r] with h hh hA'
      obtain ⟨hxA, x, hx, hmass⟩ := hA'
      obtain ⟨j, hj⟩ := hcover x hx
      refine ⟨hxA, j, ?_⟩
      have hi := singleton_integral_le hh hA.2.1 hA.2.2.1 (hf j) x
      rw [hj] at hi
      have ht : 2*ε < (diskChaos z r h).real {x} * (1 / ((N : ℝ)+1)) := by
        dsimp [ε]
        have hp := mul_lt_mul_of_pos_right hmass (by positivity : 0 < 1/((N:ℝ)+1))
        calc
          2 * (η / (2 * ((N:ℝ)+1))) = η * (1 / ((N:ℝ)+1)) := by field_simp <;> ring
          _ < _ := hp
      exact ht.trans_le hi
  have ht : Tendsto (fun n : ℝ => ENNReal.ofReal (C*n^(-1/8:ℝ)/ε)) atTop (𝓝 0) := by
    have ht := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/8)).const_mul C
    simpa only [Function.comp_def, mul_zero, zero_div, ENNReal.ofReal_zero, neg_div] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (ht.div_const ε)
  exact le_antisymm (ge_of_tendsto ht ((eventually_ge_atTop _).mono fun n hn => hnBound n hn)) bot_le

end CriticalFK.P61.Boundary
