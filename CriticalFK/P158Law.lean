import CriticalFK.P158Geo
import CriticalFK.P158Phi
import CriticalFK.P81Laplace
import CriticalFK.P98LocalArea
import CriticalFK.P99Limit
import CriticalFK.P149BoundaryLaw
import CriticalFK.P131Data
import CriticalFK.P101DiskLaw
import CriticalFK.S04DefsChecks

/-! The critical disk of a given perimeter: its field is good, its area is that of the field,
and the Laplace transform of its total area at one is `phi`. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P158
open S01

/-- Lemma 4.4 is a theorem. -/
theorem l44 : S04.L4_4_limit :=
  P99.L4_4_limit_of P149.local_chaos P149.untilted_limit P149.vanishing_tilt

variable {s : ℝ}

/-- Positive recorded area excludes the fallback. -/
theorem finite_of_pos {h : S04.StripField} (h1 : 0 < ((S04.diskState 2 h).2.1 : Measure ℂ) univ) :
    IsFiniteMeasure ((criticalChaos h).map S04.compactify) := by
  by_contra hn
  have e : S04.stripArea 2 h = criticalChaos h := ite_eq_left rfl
  have e2 : (S04.diskState 2 h).2.1 = 0 := by
    change S04.finiteVersion ((S04.stripArea 2 h).map S04.compactify) = 0
    rw [e]; unfold S04.finiteVersion; exact dite_eq_right hn
  rw [e2] at h1
  simp at h1

theorem crit_map (s : ℝ) : S04.criticalDisk s =
    (S04.shapeLaw 2).map (fun ω => S04.diskState 2 (S04.diskField 2 s ω)) := rfl

theorem meas_gen (γ s : ℝ) : Measurable fun ω : S04.StripNoise => S04.diskState γ (S04.diskField γ s ω) := by
  have h := P101.measurable_state γ
  generalize S04.diskState γ = D at *
  have h2 : Measurable ((fun p : ℝ × S04.StripNoise => D (S04.diskField γ p.1 p.2)) ∘ Prod.mk s) :=
    h.comp measurable_prodMk_left
  exact h2

theorem meas_state (s : ℝ) : Measurable fun ω : S04.StripNoise => S04.diskState 2 (S04.diskField 2 s ω) :=
  meas_gen 2 s

theorem sample_good (s : ℝ) : ∀ᵐ ω ∂S04.shapeLaw 2, P47.CriticalGood (S04.diskField 2 s ω) := by
  have hsh : ∀ᵐ ω ∂S04.shapeLaw 2, P47.CriticalGood (S04.stripShape 2 ω) := by
    rw [S04.shapeLaw, ite_eq_left rfl]; exact P98.shape_critical.mono fun ω h => h.1
  exact hsh.mono fun ω h2 => P47.criticalGood_add h2 continuousOn_const

theorem sample_fine (hs : 0 < s) :
    ∀ᵐ ω ∂S04.shapeLaw 2, Fine (S04.diskState 2 (S04.diskField 2 s ω)) := by
  have hp : ∀ᵐ d ∂S04.criticalDisk s, 0 < (d.2.1 : Measure ℂ) univ := (l44 s hs).2.1.mono fun d hd => hd.2.1
  rw [crit_map] at hp
  have hpos := ae_of_ae_map (meas_state s).aemeasurable hp
  filter_upwards [hpos, sample_good s] with ω h1 h2
  exact fine_state h2 (finite_of_pos h1)

theorem disk_fine (hs : 0 < s) : ∀ᵐ d ∂S04.criticalDisk s, Fine d := by
  have := P101.shape_prob (γ := 2) (Or.inr rfl)
  rw [crit_map]
  exact P131.ae_push (meas_state s) (sample_fine hs)

theorem K_fst (hs : 0 < s) : (S05.K 2 s).map Prod.fst = S04.criticalDisk s := by
  have H : ∀ᵐ d ∂S04.diskLaw 2 s, S04.CircleLength d.2.2 s := (l44 s hs).2.1.mono fun d hd => hd.1
  change (S04.sampledRootLaw 2 s).map Prod.fst = S04.diskLaw 2 s
  rw [P91.sampled_eq]
  exact P91.graph_fst _ (H.mono fun d hd => P91.lenOf_one hs id measurable_id hd)

theorem K_fine (hs : 0 < s) : ∀ᵐ d ∂S05.K 2 s, Fine d.1 :=
  ae_of_ae_map measurable_fst.aemeasurable ((K_fst hs).symm ▸ disk_fine hs)

/-- Total area. -/
def ar (d : S05.D) : ℝ := (d.1.2.1 : Measure ℂ).real univ

lemma meas_ar : Measurable ar := by
  have h : Measurable fun d : S05.D => ((d.1.2.1 : Measure ℂ)) univ :=
    (Measure.measurable_coe MeasurableSet.univ).comp (measurable_subtype_coe.comp measurable_fst.snd.fst)
  exact h.ennreal_toReal

lemma ar_nonneg (d : S05.D) : 0 ≤ ar d := measureReal_nonneg

theorem K_ar (hs : 0 < s) : (S05.K 2 s).map ar = S03.exponentialLaw.map (fun u : ℝ => s ^ 2 / u) := by
  have h1 := (l44 s hs).2.2.1
  have hm : Measurable fun d : S04.DiskState => (d.2.1 : Measure ℂ).real univ :=
    ((Measure.measurable_coe MeasurableSet.univ).comp
      (measurable_subtype_coe.comp measurable_snd.fst)).ennreal_toReal
  rw [← K_fst hs, Measure.map_map hm measurable_fst, S04.diskAreaLaw_one] at h1
  exact h1.trans (P81.exponential_map hs).symm

/-- Laplace transform of the area at one. -/
theorem K_laplace (hs : 0 < s) : ∫⁻ d, ENNReal.ofReal (Real.exp (-ar d)) ∂S05.K 2 s =
    ENNReal.ofReal (phi (s ^ 2)) := by
  have hf : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (-x)) := by fun_prop
  have hg : Measurable fun u : ℝ => s ^ 2 / u := by fun_prop
  have hd : Measurable fun y : ℝ => ENNReal.ofReal (if 0 < y then Real.exp (-y) else 0) :=
    (Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const).ennreal_ofReal
  have h2 := lintegral_withDensity_eq_lintegral_mul volume hd (hf.comp hg)
  rw [← lintegral_map hf meas_ar, K_ar hs, lintegral_map hf hg, S03.exponentialLaw]
  refine h2.trans ?_
  rw [phi, ofReal_integral_eq_lintegral_ofReal (phi_int (sq_nonneg s)) (.of_forall fun u => (Real.exp_pos _).le),
    ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr fun u => ?_
  simp only [Pi.mul_apply, Function.comp_apply, indicator, mem_Ioi]
  by_cases hu : 0 < u
  · simp only [ite_eq_left hu]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, sub_eq_add_neg]
  · simp only [ite_eq_right hu]; simp

/-- The total area has no atom. -/
theorem K_atom (hs : 0 < s) (a : ℝ) : ∀ᵐ d ∂S05.K 2 s, ar d ≠ a := by
  have h : (S05.K 2 s).map ar {a} = 0 := by
    rw [K_ar hs, P81.exponential_map hs, S03.inverseExponentialLaw]
    exact withDensity_absolutelyContinuous _ _ (by simp)
  rw [Measure.map_apply meas_ar (measurableSet_singleton a)] at h
  exact measure_eq_zero_iff_ae_notMem.1 h

end CriticalFK.P158
