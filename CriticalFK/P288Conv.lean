import CriticalFK.P288Paths
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! P288, 1b: if the gaps converge, so do the integrals of their reciprocals, hence the driving function. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.P288

variable {p q : ℝ → ℝ} {pn qn : ℕ → ℝ → ℝ}

theorem pos_part_lim {a : ℝ → ℝ} {an : ℕ → ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) (ha : IntervalIntegrable a volume 0 T) (ha0 : ∀ s, 0 ≤ a s)
    (han : ∀ n, IntervalIntegrable (an n) volume 0 T) (h0 : ∀ n s, 0 ≤ an n s)
    (hl : ∀ᵐ s ∂volume.restrict (Ioc 0 T), Tendsto (fun n => an n s) atTop (𝓝 (a s))) :
    Tendsto (fun n => ∫ s in (0 : ℝ)..T, max (a s - an n s) 0) atTop (𝓝 0) := by
  have h := intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume) (a := 0) (b := T) (l := atTop)
    (F := fun n s => max (a s - an n s) 0) (f := fun _ => 0) a
    (Eventually.of_forall fun n => by
      have := ((ha.sub (han n)).1.aestronglyMeasurable).sup (aestronglyMeasurable_const (b := (0 : ℝ)))
      rw [uIoc_of_le hT]; exact this)
    (Eventually.of_forall fun n => Eventually.of_forall fun s _ => by
      rw [Real.norm_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith [h0 n s]) (ha0 s)) ha
    ((ae_restrict_iff' measurableSet_Ioc).1 hl |>.mono fun s hs hs' => by
      rw [uIoc_of_le hT] at hs'
      have h1 := ((tendsto_const_nhds (x := a s)).sub (hs hs')).max (tendsto_const_nhds (x := (0 : ℝ)))
      simpa using h1)
  simpa using h

/-- **Convergence of the reciprocals in the mean.** -/
theorem recip_lim (h : Gaps p q) (hn : ∀ n, Gaps (pn n) (qn n)) {T : ℝ} (hT : 0 ≤ T)
    (hp : ∀ s ∈ Icc 0 T, Tendsto (fun n => pn n s) atTop (𝓝 (p s))) (hq : ∀ s ∈ Icc 0 T, Tendsto (fun n => qn n s) atTop (𝓝 (q s))) :
    Tendsto (fun n => (∫ s in (0 : ℝ)..T, |2 / pn n s - 2 / p s|) + ∫ s in (0 : ℝ)..T, |2 / qn n s - 2 / q s|) atTop (𝓝 0) := by
  have hsub : Ioc 0 T ⊆ Ici (0 : ℝ) := fun r hr => hr.1.le
  have lim : ∀ {a : ℝ → ℝ} {an : ℕ → ℝ → ℝ}, (∀ᵐ s ∂volume.restrict (Ici (0 : ℝ)), 0 < a s) →
      (∀ s ∈ Icc 0 T, Tendsto (fun n => an n s) atTop (𝓝 (a s))) →
      ∀ᵐ s ∂volume.restrict (Ioc 0 T), Tendsto (fun n => 2 / an n s) atTop (𝓝 (2 / a s)) := fun h1 h2 => by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub h1, ae_restrict_mem measurableSet_Ioc] with s h3 h4
    exact tendsto_const_nhds.div (h2 s ⟨h4.1.le, h4.2⟩) h3.ne'
  have n1 : ∀ s, 0 ≤ 2 / p s := fun s => div_nonneg zero_le_two (h.p0 s)
  have n2 : ∀ s, 0 ≤ 2 / q s := fun s => div_nonneg zero_le_two (h.q0 s)
  have m1 : ∀ n s, 0 ≤ 2 / pn n s := fun n s => div_nonneg zero_le_two ((hn n).p0 s)
  have m2 : ∀ n s, 0 ≤ 2 / qn n s := fun n s => div_nonneg zero_le_two ((hn n).q0 s)
  have l1 := pos_part_lim hT (h.ip T hT) n1 (fun n => (hn n).ip T hT) m1 (lim h.pp hp)
  have l2 := pos_part_lim hT (h.iq T hT) n2 (fun n => (hn n).iq T hT) m2 (lim h.pq hq)
  have l3 := (hp T ⟨hT, le_rfl⟩).add (hq T ⟨hT, le_rfl⟩)
  have l4 := ((l1.const_mul 2).add (l2.const_mul 2)).add (l3.sub_const (p T + q T))
  simp only [mul_zero, add_zero, sub_self] at l4
  refine l4.congr fun n => ?_
  have e : ∀ {a b : ℝ → ℝ}, IntervalIntegrable a volume 0 T → IntervalIntegrable b volume 0 T →
      ∫ s in (0 : ℝ)..T, |b s - a s| = 2 * (∫ s in (0 : ℝ)..T, max (a s - b s) 0) + ((∫ s in (0 : ℝ)..T, b s) - ∫ s in (0 : ℝ)..T, a s) := by
    intro a b ha hb
    have hm : IntervalIntegrable (fun s => max (a s - b s) 0) volume 0 T :=
      ⟨(ha.sub hb).1.sup (integrable_zero _ _ _), (ha.sub hb).2.sup (integrable_zero _ _ _)⟩
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hb ha, ← intervalIntegral.integral_add (hm.const_mul 2) (hb.sub ha)]
    congr 1; funext s
    rcases le_total (a s) (b s) with h1 | h1
    · rw [max_eq_right (by linarith), abs_of_nonneg (by linarith)]; ring
    · rw [max_eq_left (by linarith), abs_of_nonpos (by linarith)]; ring
  rw [e (h.ip T hT) ((hn n).ip T hT), e (h.iq T hT) ((hn n).iq T hT), h.sum T hT, (hn n).sum T hT]
  ring

/-- The force points converge uniformly. -/
theorem mark_lim {a b : ℝ → ℝ} {T : ℝ} (ha : IntervalIntegrable a volume 0 T) (hb : IntervalIntegrable b volume 0 T) {s : ℝ}
    (hs : s ∈ Icc 0 T) : |(∫ r in (0 : ℝ)..s, a r) - ∫ r in (0 : ℝ)..s, b r| ≤ ∫ r in (0 : ℝ)..T, |a r - b r| := by
  have hsub : uIcc 0 s ⊆ uIcc 0 T := by
    rw [uIcc_of_le hs.1, uIcc_of_le (hs.1.trans hs.2)]; exact Icc_subset_Icc le_rfl hs.2
  rw [← intervalIntegral.integral_sub (ha.mono_set hsub) (hb.mono_set hsub)]
  refine (intervalIntegral.abs_integral_le_integral_abs hs.1).trans ?_
  exact intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2 (Eventually.of_forall fun r => abs_nonneg _) (ha.sub hb).abs

end CriticalFK.P288
