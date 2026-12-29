import CriticalFK.P966Cut
import CriticalFK.P574Raw

/-! P966: the paths of a compact set, stopped at bounded times, stay in a compact set of the J1 topology. Stopped
paths are not a continuous image; a limit is the path stopped just before or just after a jump. -/
noncomputable section
open Set Filter Topology
open scoped NNReal Classical
namespace CriticalFK.P966
open S12

theorem closure_compact {E : Type*} [TopologicalSpace E] [TopologicalSpace.MetrizableSpace E] {S : Set E}
    (h : ∀ y : ℕ → E, (∀ n, y n ∈ S) → ∃ z, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (y ∘ φ) atTop (𝓝 z)) : IsCompact (closure S) := by
  let _ : MetricSpace E := TopologicalSpace.metrizableSpaceMetric E
  rw [isCompact_iff_isSeqCompact]
  intro y hy
  have h1 : ∀ n, ∃ w ∈ S, dist (y n) w < 1 / ((n : ℝ) + 1) := fun n => Metric.mem_closure_iff.1 (hy n) _ (by positivity)
  choose w hw hd using h1
  obtain ⟨z, φ, hφ, hz⟩ := h w hw
  refine ⟨z, mem_closure_of_tendsto hz (.of_forall fun n => hw _), φ, hφ, ?_⟩
  refine hz.congr_dist ?_
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop)
  rw [Function.comp, dist_comm]
  exact (hd _).le

/-- The increments of a path up to a time. -/
def stopPath (x : SidePath) (t : ℝ≥0) : SidePath := ⟨fun u => x (min u t) - x 0, by
  refine ⟨fun u => ?_, fun u => ?_⟩
  · refine ContinuousWithinAt.sub ?_ continuousWithinAt_const
    by_cases hu : u < t
    · have h1 : (fun u => x (min u t)) =ᶠ[𝓝[>] u] fun u => x u := by
        filter_upwards [(gt_mem_nhds hu).filter_mono nhdsWithin_le_nhds] with v hv
        rw [min_eq_left hv.le]
      exact (x.cadlag.1 u).congr_of_eventuallyEq h1 (by simp [min_eq_left hu.le])
    · refine (continuousWithinAt_const (b := x t)).congr (fun v hv => ?_) ?_
      · rw [min_eq_right ((not_lt.1 hu).trans (le_of_lt hv))]
      · rw [min_eq_right (not_lt.1 hu)]
  · by_cases hu : u ≤ t
    · obtain ⟨l, hl⟩ := x.cadlag.2 u
      refine ⟨l - x 0, (hl.congr' ?_).sub tendsto_const_nhds⟩
      filter_upwards [self_mem_nhdsWithin] with v hv
      rw [min_eq_left ((le_of_lt hv).trans hu)]
    · refine ⟨x t - x 0, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [(lt_mem_nhds (not_le.1 hu)).filter_mono nhdsWithin_le_nhds] with v hv
      rw [min_eq_right hv.le]⟩

theorem stopPath_apply (x : SidePath) (t u : ℝ≥0) : stopPath x t u = x (min u t) - x 0 := rfl

theorem stop_tendsto {z : ℕ → SidePath} {x : SidePath} {B : ℕ → ℝ≥0} {t : ℝ≥0} (hB : Tendsto B atTop (𝓝 t))
    (H : ∀ ε : ℝ, 0 < ε → ∀ T : ℝ≥0, ∀ᶠ j in atTop, ∃ l : ℝ≥0 ≃o ℝ≥0, (∀ u, |(l u : ℝ) - u| ≤ ε) ∧
      (∀ u ≤ T, dist (z j (l u)) (x u) ≤ ε) ∧ l t ≤ B j) :
    Tendsto (fun j => stopPath (z j) (B j)) atTop (𝓝 (stopPath x t)) := by
  rw [GMCTilings.CadlagPath.tendsto_iff_forall_timeChange]
  intro η hη _
  obtain ⟨ρ, hρ, h1⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ∀ r : ℝ≥0, t ≤ r → (r : ℝ) - t < ρ → dist (x r) (x t) ≤ η / 4 := by
    obtain ⟨ρ, hρ, h1⟩ := Metric.mem_nhdsWithin_iff.1
      ((continuousWithinAt_Ioi_iff_Ici.1 (x.cadlag.1 t)) (Metric.closedBall_mem_nhds _ (show 0 < η / 4 by positivity)))
    refine ⟨ρ, hρ, fun r hr h => h1 ⟨?_, hr⟩⟩
    rw [Metric.mem_ball, NNReal.dist_eq, abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast hr))]
    exact h
  set ε : ℝ := min (η / 4) (min (ρ / 4) (1 / 2)) with hε
  have hε0 : 0 < ε := by positivity
  have e1 : ε ≤ η / 4 := min_le_left _ _
  have e2 : ε ≤ ρ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have e3 : ε ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have h2 : ∀ᶠ j in atTop, |(B j : ℝ) - t| < ε := by
    filter_upwards [Metric.tendsto_nhds.1 hB ε hε0] with j hj
    rwa [NNReal.dist_eq] at hj
  filter_upwards [H ε hε0 (t + 2), h2] with j ⟨l, l1, l2, l3⟩ h2
  refine ⟨l, fun u => (l1 u).trans (e1.trans (by linarith)), fun u _ => ?_⟩
  have l0 : l 0 = 0 := l.map_bot
  have h0 : dist (z j 0) (x 0) ≤ η / 4 := by
    have := l2 0 (zero_le (a := t + 2)); rw [l0] at this; exact this.trans e1
  have key : dist (z j (min (l u) (B j))) (x (min u t)) ≤ η / 2 := by
    rcases le_total u t with hu | hu
    · rw [min_eq_left hu, min_eq_left ((l.monotone hu).trans l3)]
      exact (l2 u (hu.trans (le_self_add))).trans (e1.trans (by linarith))
    · rw [min_eq_right hu]
      set r := l.symm (min (l u) (B j)) with hr
      have hlr : l r = min (l u) (B j) := l.apply_symm_apply _
      have htr : t ≤ r := by rw [← l.le_iff_le, hlr]; exact le_min (l.monotone hu) l3
      have hrB : (r : ℝ) - t < ρ := by
        have a1 := abs_le.1 (l1 r)
        have a2 : (l r : ℝ) ≤ B j := by rw [hlr]; exact_mod_cast min_le_right _ _
        have a3 := abs_lt.1 h2
        linarith
      have hrT : r ≤ t + 2 := by
        have a1 := abs_le.1 (l1 r)
        have a2 : (l r : ℝ) ≤ B j := by rw [hlr]; exact_mod_cast min_le_right _ _
        have a3 := abs_lt.1 h2
        rw [← NNReal.coe_le_coe]; push_cast; linarith
      rw [← hlr]
      calc _ ≤ dist (z j (l r)) (x r) + dist (x r) (x t) := dist_triangle _ _ _
        _ ≤ η / 4 + η / 4 := add_le_add ((l2 r hrT).trans e1) (h1 r htr hrB)
        _ = η / 2 := by ring
  change dist (z j (min (l u) (B j)) - z j 0) (x (min u t) - x 0) ≤ η
  calc _ ≤ dist (z j (min (l u) (B j))) (x (min u t)) + dist (z j 0) (x 0) := dist_sub_sub_le _ _ _ _
    _ ≤ η := by linarith

/-- **Stopping a compact set of paths.** -/
theorem stop_compact {K : Set SidePath} (hK : IsCompact K) (C : ℝ≥0) :
    ∃ K' : Set SidePath, IsCompact K' ∧ ∀ x ∈ K, ∀ t ≤ C, stopPath x t ∈ K' := by
  have : TopologicalSpace.MetrizableSpace SidePath := P574.path_metrizable
  refine ⟨closure {y | ∃ x ∈ K, ∃ t ≤ C, stopPath x t = y}, closure_compact fun y hy => ?_,
    fun x hx t ht => subset_closure ⟨x, hx, t, ht, rfl⟩⟩
  choose z hz B hB he using hy
  obtain ⟨⟨x, t⟩, -, φ, hφ, hl⟩ := (hK.prod (isCompact_Icc (a := (0 : ℝ≥0)) (b := C))).tendsto_subseq
    (x := fun n => (z n, B n)) fun n => ⟨hz n, zero_le, hB n⟩
  have hx : Tendsto (fun n => z (φ n)) atTop (𝓝 x) := (continuous_fst.tendsto _).comp hl
  have ht : Tendsto (fun n => B (φ n)) atTop (𝓝 t) := (continuous_snd.tendsto _).comp hl
  rw [GMCTilings.CadlagPath.tendsto_iff_forall_timeChange] at hx
  let close (k j : ℕ) (l : ℝ≥0 ≃o ℝ≥0) : Prop := (∀ u, |(l u : ℝ) - u| ≤ 1 / ((k : ℝ) + 1)) ∧
    ∀ u ≤ (k : ℝ≥0), dist (z (φ j) (l u)) (x u) ≤ 1 / ((k : ℝ) + 1)
  have hc : ∀ k, ∀ᶠ j in atTop, ∃ l, close k j l := fun k => hx _ (by positivity) k
  have small : ∀ ε : ℝ, 0 < ε → ∀ T : ℝ≥0, ∃ k₀ : ℕ, ∀ k ≥ k₀, 1 / ((k : ℝ) + 1) ≤ ε ∧ T ≤ k := by
    intro ε hε T
    obtain ⟨a, ha⟩ := exists_nat_ge (1 / ε)
    obtain ⟨b, hb⟩ := exists_nat_ge T
    refine ⟨max a b, fun k hk => ⟨?_, hb.trans (by exact_mod_cast (le_max_right a b).trans hk)⟩⟩
    have : (a : ℝ) ≤ k := by exact_mod_cast (le_max_left a b).trans hk
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hε] at ha
    nlinarith
  by_cases hQ : ∀ k, ∃ᶠ j in atTop, ∃ l, close k j l ∧ B (φ j) < l t
  · obtain ⟨ψ, hψ, H⟩ := extraction_forall_of_frequently hQ
    refine ⟨cutPath x 0 t, φ ∘ ψ, hφ.comp hψ, ?_⟩
    refine cut_tendsto (z := fun n => z (φ (ψ n))) (A := fun _ => 0) (B := fun n => B (φ (ψ n))) (zero_le (a := t))
      (ht.comp hψ.tendsto_atTop) (fun ε hε T => ?_) (.of_forall fun n u => ?_)
    · obtain ⟨k₀, hk⟩ := small ε hε T
      filter_upwards [eventually_ge_atTop k₀] with n hn
      obtain ⟨l, ⟨l1, l2⟩, l3⟩ := H n
      exact ⟨l, fun u => (l1 u).trans (hk n hn).1, fun u hu => (l2 u (hu.trans (hk n hn).2)).trans (hk n hn).1,
        l.map_bot, fun _ => l3⟩
    · simp only [Function.comp, ← he, stopPath_apply, zero_add]
  · push Not at hQ
    obtain ⟨k₁, h1⟩ := hQ
    refine ⟨stopPath x t, φ, hφ, ?_⟩
    have e : y ∘ φ = fun n => stopPath (z (φ n)) (B (φ n)) := funext fun n => (he _).symm
    rw [e]
    refine stop_tendsto ht fun ε hε T => ?_
    obtain ⟨k₀, hk⟩ := small ε hε T
    filter_upwards [hc (max k₀ k₁), h1] with n ⟨l, l1, l2⟩ h3
    have hk' := hk _ (le_max_left k₀ k₁)
    refine ⟨l, fun u => (l1 u).trans hk'.1, fun u hu => (l2 u (hu.trans hk'.2)).trans hk'.1, ?_⟩
    have hle : (k₁ : ℝ) ≤ (max k₀ k₁ : ℕ) := by exact_mod_cast le_max_right k₀ k₁
    have h4 : 1 / (((max k₀ k₁ : ℕ) : ℝ) + 1) ≤ 1 / ((k₁ : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) (by linarith)
    exact h3 l ⟨fun u => (l1 u).trans h4, fun u hu => (l2 u (hu.trans (by exact_mod_cast le_max_right k₀ k₁))).trans h4⟩

end CriticalFK.P966
