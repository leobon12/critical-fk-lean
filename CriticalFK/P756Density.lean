import CriticalFK.P149CornerLaw
import CriticalFK.F04BoundaryPolarity
import CriticalFK.F04ExitMeasurability

/-! The mass of the paths which survive up to `T` with a total length at least `ε`
is continuous along starts with a fixed total length. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P756
open S07 F04

/-- Survival up to `T`, away from the corner. -/
def Big (T : ℝ≥0) (ε : ℝ) : Set CornerPath := {v | (T : ℝ≥0∞) < v.1 ∧ ε ≤ perimeter v T}

theorem measurable_perimeter (T : ℝ≥0) : Measurable fun v : CornerPath => perimeter v T := by
  have h : Measurable fun v : CornerPath => v.2.val T :=
    (measurable_pi_apply (X := fun _ : ℝ≥0 => ℝ × ℝ) T).comp
      (measurable_subtype_coe.comp measurable_snd)
  exact h.fst.add h.snd

theorem measurable_Big (T : ℝ≥0) (ε : ℝ) : MeasurableSet (Big T ε) :=
  (measurableSet_lt measurable_const measurable_fst).inter
    (measurableSet_le measurable_const (measurable_perimeter T))

/-- The survival density cut off near the corner. -/
def cutDensity (z : ℝ × ℝ) (T : ℝ≥0) (ε : ℝ) (w : RawPath) : ℝ≥0∞ :=
  {w : RawPath | ε ≤ (translatedPath z w T).1 + (translatedPath z w T).2}.indicator
    (survivingDensity z T) w

theorem cutDensity_eq (z : ℝ × ℝ) (T : ℝ≥0) (ε : ℝ) (w : RawPath) : cutDensity z T ε w =
    if ε ≤ (translatedPath z w T).1 + (translatedPath z w T).2 then survivingDensity z T w
    else 0 := by
  unfold cutDensity
  rw [indicator_apply]
  rfl

theorem lt_exit_iff {w w' : CoordinatePath} {T : ℝ≥0}
    (h : ∀ t ≤ T + 1, (w t ∈ positiveQuadrant ↔ w' t ∈ positiveQuadrant)) :
    (T : ℝ≥0∞) < quadrantExit w → (T : ℝ≥0∞) < quadrantExit w' := by
  intro hT
  have hT1 : (T : ℝ≥0∞) < ((T + 1 : ℝ≥0) : ℝ≥0∞) := ENNReal.coe_lt_coe.2 (lt_add_one T)
  refine (lt_min hT hT1).trans_le (le_iInf fun t => ?_)
  rcases le_total t.val (T + 1) with ht | ht
  · exact (min_le_left _ _).trans (quadrantExit_le fun hc => t.property ((h _ ht).1 hc))
  · exact (min_le_right _ _).trans (ENNReal.coe_le_coe.2 ht)

theorem density_eq {P : Measure RawPath} (hP : IsCauchyPairLaw P) {z : ℝ × ℝ}
    (hz : z ∈ positiveQuadrant) {q : ℕ → ℝ} (hq : Tendsto q atTop (𝓝 0)) (T : ℝ≥0) (ε : ℝ) :
    ∀ᵐ w ∂P, ∀ᶠ n in atTop,
      cutDensity (z.1 + q n, z.2 - q n) T ε w = cutDensity z T ε w := by
  filter_upwards [F04.Boundary.raw_axes_avoided hP hz] with w hw
  obtain ⟨δ, hδ, hs⟩ := hw.2 (T + 1)
  have hq' : ∀ᶠ n in atTop, |q n| < δ := by
    have := hq.abs
    rw [abs_zero] at this
    exact this.eventually (gt_mem_nhds hδ)
  filter_upwards [hq'] with n hn
  have hn' := abs_lt.1 hn
  have hmem : ∀ t ≤ T + 1, (translatedPath z w t ∈ positiveQuadrant ↔
      translatedPath (z.1 + q n, z.2 - q n) w t ∈ positiveQuadrant) := by
    intro t ht
    obtain ⟨h1, h2⟩ := hs t ht
    have key : ∀ x y : ℝ, δ ≤ |x| → |y| < δ → (0 < x ↔ 0 < x + y) := by
      intro x y hx hy
      have hy' := abs_lt.1 hy
      constructor
      · intro h; rw [abs_of_pos h] at hx; linarith
      · intro h
        by_contra hc
        rw [abs_of_nonpos (not_lt.1 hc)] at hx; linarith
    have k1 := key _ (q n) h1 hn
    have k2 := key _ (-q n) h2 (by rwa [abs_neg])
    change (0 < z.1 + (w.val t).1 ∧ 0 < z.2 + (w.val t).2) ↔
      (0 < z.1 + q n + (w.val t).1 ∧ 0 < z.2 - q n + (w.val t).2)
    rw [k1, k2]
    ring_nf
  have hexit : (T : ℝ≥0∞) < quadrantExit (translatedPath (z.1 + q n, z.2 - q n) w) ↔
      (T : ℝ≥0∞) < quadrantExit (translatedPath z w) :=
    ⟨lt_exit_iff fun t ht => (hmem t ht).symm, lt_exit_iff hmem⟩
  have hsum : (translatedPath (z.1 + q n, z.2 - q n) w T).1 +
      (translatedPath (z.1 + q n, z.2 - q n) w T).2 =
      (translatedPath z w T).1 + (translatedPath z w T).2 := by
    change z.1 + q n + (w.val T).1 + (z.2 - q n + (w.val T).2) =
      z.1 + (w.val T).1 + (z.2 + (w.val T).2)
    ring
  have hH : cornerH (translatedPath (z.1 + q n, z.2 - q n) w T) =
      cornerH (translatedPath z w T) := by
    unfold cornerH
    rw [hsum]
    exact if_congr (hmem T le_self_add).symm rfl rfl
  have hd : survivingDensity (z.1 + q n, z.2 - q n) T w = survivingDensity z T w := by
    unfold survivingDensity
    rw [hH]
    have : z.1 + q n + (z.2 - q n) = z.1 + z.2 := by ring
    dsimp only
    rw [this]
    exact if_congr hexit rfl rfl
  rw [cutDensity_eq, cutDensity_eq, hsum, hd]

theorem density_le (z : ℝ × ℝ) (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) (w : RawPath) :
    cutDensity z T ε w ≤ ENNReal.ofReal ((z.1 + z.2) ^ 2 * (1 / ε ^ 2)) := by
  rw [cutDensity_eq]
  split_ifs with hw
  swap
  · exact zero_le
  unfold survivingDensity
  split_ifs
  · refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    unfold cornerH
    split_ifs
    · exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hε.le hw 2)
    · positivity
  · exact zero_le

theorem measurable_cutDensity {P : Measure RawPath} {z : ℝ × ℝ}
    (h : AEMeasurable (fun w => quadrantExit (translatedPath z w)) P) (T : ℝ≥0) (ε : ℝ) :
    AEMeasurable (survivingDensity z T) P ∧ AEMeasurable (cutDensity z T ε) P := by
  have ht : Measurable fun w : RawPath => translatedPath z w T :=
    (measurable_pi_apply (X := fun _ : ℝ≥0 => ℝ × ℝ) T).comp (measurable_translatedPath z)
  have hQ : MeasurableSet positiveQuadrant :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_const measurable_snd)
  have hH : Measurable cornerH :=
    Measurable.ite hQ (measurable_const.div ((measurable_fst.add measurable_snd).pow_const 2))
      measurable_const
  have hs : AEMeasurable (survivingDensity z T) P := by
    have h0 : Measurable fun q : ℝ≥0∞ × RawPath => if (T : ℝ≥0∞) < q.1 then
        ENNReal.ofReal ((z.1 + z.2) ^ 2 * cornerH (translatedPath z q.2 T)) else 0 :=
      Measurable.ite (measurableSet_lt measurable_const measurable_fst)
        (measurable_const.mul (hH.comp (ht.comp measurable_snd))).ennreal_ofReal measurable_const
    exact h0.comp_aemeasurable (h.prodMk aemeasurable_id)
  exact ⟨hs, hs.indicator (measurableSet_le measurable_const (ht.fst.add ht.snd))⟩

theorem big_mass {P : Measure RawPath} {Q : Measure CornerPath} {z : ℝ × ℝ}
    (hQ : F04.IsCornerTransform P z Q) (T : ℝ≥0) (ε : ℝ) :
    Q (Big T ε) = ∫⁻ w, cutDensity z T ε w ∂P := by
  have hA : MeasurableSet {p : CoordinatePath | ε ≤ (p T).1 + (p T).2} :=
    measurableSet_le measurable_const
      ((measurable_pi_apply (X := fun _ : ℝ≥0 => ℝ × ℝ) T).fst.add
        (measurable_pi_apply (X := fun _ : ℝ≥0 => ℝ × ℝ) T).snd)
  have h := congrArg (fun m : Measure CoordinatePath => m {p | ε ≤ (p T).1 + (p T).2})
    (hQ.2.2.2 T)
  have ht : Measurable fun w : RawPath => stoppedPrefix T (translatedPath z w) :=
    (measurable_stoppedPrefix T).comp (measurable_translatedPath z)
  rw [Measure.map_apply (measurable_lifetime_prefix T) hA, Measure.map_apply ht hA,
    Measure.restrict_apply (measurable_lifetime_prefix T hA),
    withDensity_apply₀ _ (ht hA).nullMeasurableSet] at h
  have e1 : (fun v : LifetimePath => stoppedPrefix T v.2.val) ⁻¹'
      {p | ε ≤ (p T).1 + (p T).2} ∩ {v | (T : ℝ≥0∞) < v.1} = Big T ε := by
    ext v
    simp only [Big, perimeter, stoppedPrefix, mem_inter_iff, mem_preimage, mem_ofPred_eq, min_self]
    exact and_comm
  rw [e1] at h
  rw [h, ← lintegral_indicator (ht hA)]
  refine lintegral_congr fun w => ?_
  unfold cutDensity
  have e : (fun w : RawPath => stoppedPrefix T (translatedPath z w)) ⁻¹'
      {p | ε ≤ (p T).1 + (p T).2} =
      {w : RawPath | ε ≤ (translatedPath z w T).1 + (translatedPath z w T).2} := by
    ext w
    simp only [stoppedPrefix, mem_preimage, mem_ofPred_eq, min_self]
  rw [e]

/-- **Continuity of the truncated survival mass.** -/
theorem big_tendsto {z : ℝ × ℝ} (hz : z ∈ positiveQuadrant) {q : ℕ → ℝ}
    (hq : Tendsto q atTop (𝓝 0)) (hzn : ∀ n, (z.1 + q n, z.2 - q n) ∈ positiveQuadrant)
    (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => cornerLaw (z.1 + q n, z.2 - q n) (Big T ε)) atTop
      (𝓝 (cornerLaw z (Big T ε))) := by
  obtain ⟨hP, hC⟩ := P149.L5_1_of
  have := hP.1
  simp_rw [big_mass (hC _ (hzn _)).1 T ε]
  rw [big_mass (hC z hz).1 T ε]
  refine tendsto_lintegral_of_dominated_convergence'
    (fun _ => ENNReal.ofReal ((z.1 + z.2) ^ 2 * (1 / ε ^ 2)))
    (fun n => (measurable_cutDensity (hC _ (hzn n)).1.2.1 T ε).2) (fun n => ae_of_all _ fun w => ?_)
    ?_ ?_
  · have h := density_le (z.1 + q n, z.2 - q n) T hε w
    have e : (z.1 + q n + (z.2 - q n)) = z.1 + z.2 := by ring
    dsimp only at h
    rwa [e] at h
  · rw [lintegral_const, measure_univ, mul_one]
    exact ENNReal.ofReal_ne_top
  · filter_upwards [density_eq hP hz hq T ε] with w hw
    exact tendsto_const_nhds.congr' (hw.mono fun n hn => hn.symm)

#print axioms big_tendsto
end CriticalFK.P756
