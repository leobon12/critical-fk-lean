import CriticalFK.P45ZeroKernel
import CriticalFK.P45Markov

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P45
open S31

lemma alive_elapsed {δ a T R : ℝ} (hT : a ≤ T) :
    brownAlive δ a T R = brownAlive δ 0 (T-a) R := by
  rw [P41.alive_eq_preimage hT, P41.alive_eq_preimage (sub_nonneg.mpr hT)]
  simp only [sub_zero]

lemma alive_height {a T R K : ℝ} (hK : 0 ≤ K) :
    brownAlive 0 a T (R-K) ⊆ brownAlive 0 a T R := by
  intro w hw s hs
  have hp := hw s hs
  simp only [brownRho, zero_mul, add_zero] at hp ⊢
  linarith

lemma prob_mono {A B : Set MoT.HalfPath} (h : A ⊆ B) :
    (brownLaw A).toReal ≤ (brownLaw B).toReal :=
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono h)

def constantLow (a T K R : ℝ) : Set MoT.HalfPath :=
  brownAlive 0 a T R ∩ {w | ∃ s ∈ Icc a T, brownRho 0 a R w s < K}

lemma measurableSet_constantLow (a T K R : ℝ) : MeasurableSet (constantLow a T K R) :=
  (P41.measurableSet_alive _ _ _ _).inter (P41.measurableSet_low _ _ _ _ _ (fun _ => K))

lemma measurableSet_joint_constantLow (a T K : ℝ) :
    MeasurableSet {p : ℝ × MoT.HalfPath | p.2 ∈ constantLow a T K p.1} :=
  (measurableSet_joint_alive 0 a T).inter (P41.isOpen_low 0 a a T (fun _ => K)).measurableSet

lemma constantLow_bound (h : S31.B2_KilledDensity) {a T K R : ℝ}
    (hT : a < T) (hK : 0 < K) (hR : 0 < R) :
    (brownLaw (constantLow a T K R)).toReal ≤ 2*K / Real.sqrt (2*Real.pi*(T-a)) := by
  rcases le_or_gt R K with hRK | hKR
  · refine (prob_mono inter_subset_left).trans ?_
    rw [alive_elapsed hT.le]
    have hb := survival_bound h (δ := 0) (by norm_num) (sub_pos.mpr hT) hR
    simp only [mul_zero, zero_mul, add_zero] at hb
    refine hb.trans ?_
    gcongr
  · have hsub := alive_height (a := a) (T := T) (R := R) hK.le
    have hset : constantLow a T K R ⊆ brownAlive 0 a T R \ brownAlive 0 a T (R-K) := by
      rintro w ⟨ha, s, hs, hl⟩
      refine ⟨ha, fun hd => ?_⟩
      have hp := hd s hs
      simp only [brownRho, zero_mul, add_zero] at hp hl
      linarith
    refine (prob_mono hset).trans ?_
    rw [measure_diff hsub (P41.measurableSet_alive _ _ _ _).nullMeasurableSet (measure_ne_top _ _),
      ENNReal.toReal_sub_of_le (measure_mono hsub) (measure_ne_top _ _),
      alive_elapsed hT.le, alive_elapsed hT.le]
    have hb := survival_zero_sub_le h (sub_pos.mpr hT) (show 0 < R-K by linarith)
      (show R-K ≤ R by linarith)
    simpa only [sub_sub_cancel] using hb

end CriticalFK.P45
