import CriticalFK.P61Probability
import Mathlib.MeasureTheory.Integral.Bochner.Set

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P61

lemma mean_tail_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {G Y : Ω → ℝ} (hG : Integrable G P)
    (hG2 : Integrable (fun ω => G ω ^ 2) P) (hY : AEMeasurable Y P)
    (hGY : ∀ᵐ ω ∂P, 0 ≤ G ω ∧ G ω ≤ Y ω) {e A : ℝ} (he : 0 < e) (hA : 0 < A) :
    (∫ ω, G ω ∂P) ≤ e + (∫ ω, G ω ^ 2 ∂P) / A +
      A * P.real {ω | e ≤ ‖Y ω‖} := by
  let s := {ω | e ≤ ‖Y ω‖}
  have hs : NullMeasurableSet s P := nullMeasurableSet_le aemeasurable_const hY.norm
  have hi : Integrable (s.indicator (fun _ : Ω => A)) P := (integrable_const A).indicator₀ hs
  have hle : ∀ᵐ ω ∂P, G ω ≤ e + G ω ^ 2 / A + s.indicator (fun _ => A) ω := by
    filter_upwards [hGY] with ω hh
    by_cases hg : G ω ≤ e
    · have h0 : 0 ≤ s.indicator (fun _ => A) ω := indicator_nonneg (fun _ _ => hA.le) _
      have h2 : 0 ≤ G ω ^ 2 / A := div_nonneg (sq_nonneg _) hA.le
      linarith
    · have hy : ω ∈ s := by
        dsimp [s]
        exact (le_of_not_ge hg).trans (hh.2.trans (le_abs_self _))
      rw [indicator_of_mem hy]
      by_cases ha : G ω ≤ A
      · have h2 : 0 ≤ G ω ^ 2 / A := div_nonneg (sq_nonneg _) hA.le
        linarith
      · have hq : G ω ≤ G ω ^ 2 / A := (le_div_iff₀ hA).mpr (by nlinarith)
        linarith
  have hei : Integrable (fun ω => e + G ω ^ 2 / A) P :=
    (integrable_const e).add (hG2.div_const A)
  have h := integral_mono_ae hG (hei.add hi) hle
  have heq : (∫ ω, e + G ω ^ 2 / A + s.indicator (fun _ => A) ω ∂P) =
      (∫ ω, e + G ω ^ 2 / A ∂P) + ∫ ω, s.indicator (fun _ => A) ω ∂P :=
    integral_add hei hi
  have heq' : (∫ ω, e + G ω ^ 2 / A ∂P) = e + (∫ ω, G ω ^ 2 ∂P) / A := by
    calc
      _ = (∫ _ : Ω, e ∂P) + ∫ ω, G ω ^ 2 / A ∂P :=
        integral_add (integrable_const e) (hG2.div_const A)
      _ = _ := by rw [integral_const, integral_div]; simp
  change (∫ ω, G ω ∂P) ≤ ∫ ω, e + G ω ^ 2 / A + s.indicator (fun _ => A) ω ∂P at h
  rw [heq, heq', integral_indicator₀ hs] at h
  simpa [s, mul_comm] using h

lemma no_positive_mean_under_L2 {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {l : Filter ι} [NeBot l] {G Y : ι → Ω → ℝ}
    {m B : ℝ} (hm : 0 < m) (hB : 0 ≤ B)
    (hc : TendstoInMeasure P Y l (fun _ => 0))
    (h : ∀ᶠ i in l, Integrable (G i) P ∧ Integrable (fun ω => G i ω ^ 2) P ∧
      AEMeasurable (Y i) P ∧ (∀ᵐ ω ∂P, 0 ≤ G i ω ∧ G i ω ≤ Y i ω) ∧
      m/2 ≤ ∫ ω, G i ω ∂P ∧ (∫ ω, G i ω ^ 2 ∂P) ≤ B) : False := by
  let A := 8 * (B+1) / m
  have hA : 0 < A := by dsimp [A]; positivity
  have hAm : A * m = 8 * (B+1) := by dsimp [A]; field_simp
  have hBA : B/A < m/8 := (div_lt_iff₀ hA).mpr (by nlinarith)
  have he : 0 < m/8 := by positivity
  have ht := (tendstoInMeasure_iff_measureReal_norm.mp hc) (m/8) he
  simp only [sub_zero] at ht
  have hp := ht.eventually (gt_mem_nhds (show 0 < m/(8*A) by positivity))
  obtain ⟨i, hi, hpi⟩ := (h.and hp).exists
  have hb := mean_tail_bound hi.1 hi.2.1 hi.2.2.1 hi.2.2.2.1 he hA
  have ht' : A * P.real {ω | m/8 ≤ ‖Y i ω‖} < m/8 := by
    have := (lt_div_iff₀ (show 0 < 8*A by positivity)).mp hpi
    nlinarith
  have hsq := div_le_div_of_nonneg_right hi.2.2.2.2.2 hA.le
  linarith [hi.2.2.2.2.1]

end CriticalFK.P61
