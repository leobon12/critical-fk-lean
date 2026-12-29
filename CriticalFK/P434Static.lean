import IGBlueprint.Lib.N8_3FinRet
import IGBlueprint.Lib.N8_3FinSep
import IGBlueprint.Lib.N8_3FinEvt
import IGBlueprint.Lib.N8_2Up

/-! P434, part 6: the restarted curve does not come back. Uniformly in the far mark `x`, given the driver up to a time `t` at which the images of
`0-` and `0+` are far from the tip, the curve restarted at `t` comes close to one of these images with small conditional probability. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.P434

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.StageMarkov IGBlueprint.Lib.N61_1 InteractingSLE.LawUnique
open IGBlueprint.Lib.N8_3Fin (Hit measurableSet_hit Near near_mirror measurable_W_at measurable_V_at cum_wd_left cum_wd_right)

theorem ord4 : ordinary 4 := by constructor <;> norm_num

/-- The word of the line, with two idle marks at 0. -/
def wBase : Word := N6_3.seeded ⟨[], [(0, -1)]⟩
/-- The same word with the force -1 beyond the far left mark `x`. -/
def wFar (x : ℝ) : Word := N8_2Up.farLeft wBase x (-1)

theorem hit_small (Δ : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ K : ℝ, 0 < K ∧ ∀ u : Word, u.ready →
    (∀ s z, 0 ≤ z → -1 ≤ u.cum s z ∧ u.cum s z ≤ 0) → ∀ p, K ≤ p →
      chordal 4 u (Hit p Δ) ≤ ENNReal.ofReal ε ∧ chordal 4 u (Hit (-p) Δ) ≤ ENNReal.ofReal ε := by
  obtain ⟨a, ha, hC⟩ := N10_1.uniform_cap_estimate 4 (-1) (-1) ord4 (by norm_num)
  obtain ⟨C, hC0, hcap⟩ := hC 0 le_rfl
  have hlim : Tendsto (fun h : ℝ => C * h ^ a) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun h : ℝ => C * h ^ a) (𝓝 0) (𝓝 (C * 0 ^ a)) := (tendsto_id.rpow_const (Or.inr ha.le)).const_mul C
    rw [Real.zero_rpow ha.ne', mul_zero] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  obtain ⟨h, ⟨h1, h2⟩, h3⟩ := ((hlim.eventually (gt_mem_nhds hε)).and
    (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (show (0 : ℝ) < 1 / 8 by norm_num))) |>.and self_mem_nhdsWithin).exists
  have h0 : 0 < h := h3
  have key : ∀ u : Word, u.ready → (∀ s z, 0 ≤ z → -1 ≤ u.cum s z ∧ u.cum s z ≤ 0) → ∀ p, 0 < p →
      chordal 4 u (N9_2.approaches p h) ≤ ENNReal.ofReal ε := fun u hu hc p hp => by
    have : IsProbabilityMeasure (chordal 4 u) := StageLaw.isProbabilityMeasure_chordal ord4.1 hu.1
    rw [← ENNReal.ofReal_toReal (measure_ne_top (chordal 4 u) _)]
    exact ENNReal.ofReal_le_ofReal ((hcap u hu (fun z hz => (hc .left z hz).2) p hp (fun z hz => (hc .right z hz.1).1)
      (fun z hz => (hc .right z (by linarith)).1) h ⟨h0, h2⟩).trans h1.le)
  refine ⟨|Δ| / h + 1, by positivity, fun u hu hc p hp => ?_⟩
  have hp0 : 0 < p := lt_of_lt_of_le (by positivity) hp
  have hΔ : |Δ| < h * p := by
    have : |Δ| / h < p := by linarith
    rwa [div_lt_iff₀ h0, mul_comm] at this
  have hΔ' : Δ < h * p := (le_abs_self Δ).trans_lt hΔ
  have hnear : ∀ c, c ∈ Near p Δ → c ∈ N9_2.approaches p h := by
    rintro c ⟨z, hz, hzp⟩
    refine ⟨z, hz, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm, abs_of_pos hp0]
    exact hzp.trans_lt hΔ'
  refine ⟨(measure_mono fun c hc => ?_).trans (key u hu hc p hp0), ?_⟩
  · obtain ⟨z, hz, -, hzp⟩ := hc
    exact hnear c ⟨z, hz, hzp.le⟩
  · have hus := N5_4.swap_ready _ hu
    have hme : Measurable (N1_1.cmap N1_1.iso_mirror) := (N1_1.continuous_cmap _).measurable
    calc chordal 4 u (Hit (-p) Δ) ≤ chordal 4 u (N1_1.cmap N1_1.iso_mirror ⁻¹' N9_2.approaches p h) := by
          refine measure_mono fun c hc => ?_
          obtain ⟨z, hz, -, hzp⟩ := hc
          exact hnear _ (near_mirror ⟨z, hz, hzp.le⟩)
      _ = chordal 4 u.swap (N9_2.approaches p h) := by
          rw [N15_3.chordal_swap ord4.1 hu.1, Measure.map_apply hme (N10_1.measurableSet_approaches _ _)]
      _ ≤ ENNReal.ofReal ε := key _ hus (fun s z hz => by rw [N5_4.cum_swap]; exact hc _ z hz) p hp0

/-! ## The past -/

/-- What is kept of the past: the driver up to `t` at rational times, and the two images of 0 at `t`. -/
abbrev Past : Type := (ℚ → ℝ) × ℝ × ℝ

def past (t : ℝ≥0) (a : Stage) : Past := (fun q => a.W (min (q : ℝ).toNNReal t), a.V .left 0 t, a.V .right 0 t)

theorem measurable_past (t : ℝ≥0) : Measurable (past t) :=
  (measurable_pi_iff.2 fun _ => measurable_W_at _).prodMk ((measurable_V_at _ _ _).prodMk (measurable_V_at _ _ _))

/-- The restarted curve comes close to an image of 0, and both images are far. -/
def Bad (v : Word) (t : ℝ≥0) (K Δ : ℝ) : Set Stage :=
  {a | (K ≤ a.V .right 0 t - a.W t ∧ K ≤ a.W t - a.V .left 0 t) ∧
    rpath v t a ∈ Hit (a.V .right 0 t - a.W t) Δ ∪ Hit (a.V .left 0 t - a.W t) Δ}

theorem measurableSet_bad (v : Word) (t : ℝ≥0) (K Δ : ℝ) : MeasurableSet (Bad v t K Δ) := by
  have h1 : Measurable fun a : Stage => a.V .right 0 t - a.W t := (measurable_V_at _ _ _).sub (measurable_W_at _)
  have h2 : Measurable fun a : Stage => a.V .left 0 t - a.W t := (measurable_V_at _ _ _).sub (measurable_W_at _)
  have h2' : Measurable fun a : Stage => a.W t - a.V .left 0 t := (measurable_W_at _).sub (measurable_V_at _ _ _)
  have h3 := N61_1.measurable_rpath v t
  exact ((measurableSet_le measurable_const h1).inter (measurableSet_le measurable_const h2')).inter
    (((h1.prodMk h3) (measurableSet_hit Δ)).union ((h2.prodMk h3) (measurableSet_hit Δ)))

/-- `f a` before the lifetime, and 0 after it, is seen in the past, for a value of the drive at a time `r ≤ t`. -/
theorem past_W (v : Word) {r t : ℝ≥0} (hr : r ≤ t) :
    Measurable[pσ v t] fun a : Stage => if (t : ℝ≥0∞) < a.life then a.W r else 0 := by
  have h2 := past_life v t
  have h1 : ∀ A : Set ℝ, MeasurableSet A → MeasurableSet[pσ v t] {a : Stage | (t : ℝ≥0∞) < a.life ∧ a.W r ∈ A} := fun A hA => by
    have h := MeasurableSpace.measurableSet_generateFrom (s := {B | ∃ u ≤ t, ∃ A, MeasurableSet A ∧ B = {a : Stage | (u : ℝ≥0∞) < a.life ∧
      (a.W u, fun i => a.toDrive.left v i u, fun j => a.toDrive.right v j u) ∈ A}}) ⟨r, hr, Prod.fst ⁻¹' A, measurable_fst hA, rfl⟩
    have e : {a : Stage | (t : ℝ≥0∞) < a.life ∧ a.W r ∈ A} = {a : Stage | (t : ℝ≥0∞) < a.life} ∩ {a : Stage | (r : ℝ≥0∞) < a.life ∧
        (a.W r, fun i => a.toDrive.left v i r, fun j => a.toDrive.right v j r) ∈ Prod.fst ⁻¹' A} := by
      ext a
      exact ⟨fun h => ⟨h.1, lt_of_le_of_lt (ENNReal.coe_le_coe.2 hr) h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
    rw [e]
    exact @MeasurableSet.inter _ (pσ v t) _ _ h2 h
  intro A hA
  by_cases h0 : (0 : ℝ) ∈ A
  · convert (h1 A hA).union h2.compl using 1
    ext a
    by_cases ha : (t : ℝ≥0∞) < a.life <;> simp [ha, h0]
  · convert h1 A hA using 1
    ext a
    by_cases ha : (t : ℝ≥0∞) < a.life <;> simp [ha, h0]

open Classical in
/-- What is kept of the past, 0 after the lifetime, on the stages with the past σ-algebra. -/
def pastK (v : Word) (t : ℝ≥0) (x : PSt v t) : Past :=
  let a : Stage := x
  if (t : ℝ≥0∞) < a.life then past t a else 0

theorem past_killed (v : Word) (hl : 0 < v.left.length) (hr : 0 < v.right.length) (t : ℝ≥0) : Measurable (pastK v t) := by
  classical
  have hk : Measurable fun x : PSt v t => kv v t x := measurable_kv v t
  have hW : ∀ q : ℚ, Measurable fun x : PSt v t => (fun a : Stage => if (t : ℝ≥0∞) < a.life then a.W (min (q : ℝ).toNNReal t) else 0) x :=
    fun q => past_W v (min_le_right _ _)
  have hL : Measurable fun x : PSt v t => (kv v t x).2.1 ⟨0, hl⟩ := (measurable_pi_apply _).comp (measurable_fst.comp (measurable_snd.comp hk))
  have hR : Measurable fun x : PSt v t => (kv v t x).2.2 ⟨0, hr⟩ := (measurable_pi_apply _).comp (measurable_snd.comp (measurable_snd.comp hk))
  have e : pastK v t = fun x : PSt v t =>
      ((fun q : ℚ => (fun a : Stage => if (t : ℝ≥0∞) < a.life then a.W (min (q : ℝ).toNNReal t) else 0) x),
        (kv v t x).2.1 ⟨0, hl⟩, (kv v t x).2.2 ⟨0, hr⟩) := by
    funext x
    by_cases ha : (t : ℝ≥0∞) < Drive.life (Stage.toDrive x)
    · simp only [pastK, ha, ite_true, kv]; rfl
    · simp only [pastK, ha, ite_false, kv]; rfl
  rw [e]
  exact (measurable_pi_iff.2 hW).prodMk (hL.prodMk hR)

end CriticalFK.P434
