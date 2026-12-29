import CriticalFK.P31Definitions
import MoT.Pf.S27_F7a

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.P31

def timeGrid (T : ℝ≥0) (n k : ℕ) : ℝ≥0 := (k : ℝ≥0) * (T / 2 ^ n)

lemma timeGrid_refine (T : ℝ≥0) (n k : ℕ) :
    timeGrid T (n + 1) (2 * k) = timeGrid T n k := by
  unfold timeGrid
  push_cast
  rw [pow_succ]
  field_simp

lemma timeGrid_le (T : ℝ≥0) {n k : ℕ} (hk : k ≤ 2 ^ n) : timeGrid T n k ≤ T := by
  calc
    _ ≤ (2 ^ n : ℝ≥0) * (T / 2 ^ n) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hk) zero_le
    _ = T := mul_div_cancel₀ _ (by positivity)

lemma cadlag_grid_detect {f : ℝ≥0 → ℝ} (hf : IsCadlag f)
    {T : ℝ≥0} (hT : 0 < T) (u : ℝ) :
    (∃ t ≤ T, u < f t) ↔ ∃ n k : ℕ, k ≤ 2 ^ n ∧ u < f (timeGrid T n k) := by
  constructor
  · rintro ⟨t, ht, hu⟩
    let k : ℕ → ℕ := fun n => ⌈(t / T) * 2 ^ n⌉₊
    have hk : ∀ n, k n ≤ 2 ^ n := by
      intro n
      apply Nat.ceil_le.mpr
      calc
        t / T * 2 ^ n ≤ 1 * 2 ^ n :=
          mul_le_mul_of_nonneg_right ((div_le_one hT).mpr ht) zero_le
        _ = ((2 ^ n : ℕ) : ℝ≥0) := by simp
    have he : ∀ n, timeGrid T n (k n) = MoT.Pf.S27_F7a.dyUp n (t / T) * T := by
      intro n
      dsimp [timeGrid, MoT.Pf.S27_F7a.dyUp, k]
      ring
    have htend : Tendsto (fun n => timeGrid T n (k n)) atTop (𝓝 t) := by
      simp_rw [he]
      convert (MoT.Pf.S27_F7a.tendsto_dyUp (t / T)).mul_const T using 1
      rw [div_mul_cancel₀ _ hT.ne']
    have hge : ∀ n, t ≤ timeGrid T n (k n) := by
      intro n
      rw [he]
      calc
        t = t / T * T := (div_mul_cancel₀ _ hT.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_right (MoT.Pf.S27_F7a.le_dyUp n (t / T)) zero_le
    have hv := (continuousWithinAt_Ioi_iff_Ici.1 (hf.isRightContinuous t)).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨htend, Eventually.of_forall hge⟩)
    obtain ⟨n, hn⟩ := (hv.eventually (eventually_gt_nhds hu)).exists
    exact ⟨n, k n, hk n, hn⟩
  · rintro ⟨n, k, hk, hu⟩
    exact ⟨_, timeGrid_le T hk, hu⟩

theorem cadlag_grid_maximal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ≥0 → Ω → ℝ} (hX : ∀ t, Measurable (X t))
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω)) {T : ℝ≥0} (hT : 0 < T)
    (u : ℝ) {C : ℝ≥0∞}
    (hbound : ∀ n, P {ω | ∃ k ≤ 2 ^ n, u < X (timeGrid T n k) ω} ≤ C) :
    NullMeasurableSet {ω | ∃ t ≤ T, u < X t ω} P ∧
      P {ω | ∃ t ≤ T, u < X t ω} ≤ C := by
  let E : ℕ → Set Ω := fun n => {ω | ∃ k ≤ 2 ^ n, u < X (timeGrid T n k) ω}
  have hm : ∀ n, MeasurableSet (E n) := by
    intro n
    simp only [E, setOf_exists]
    apply MeasurableSet.iUnion
    intro k
    by_cases hk : k ≤ 2 ^ n
    · simpa only [hk, true_and] using measurableSet_lt measurable_const (hX (timeGrid T n k))
    · simp [hk]
  have hmono : Monotone E := by
    apply monotone_nat_of_le_succ
    intro n ω hω
    obtain ⟨k, hk, hu⟩ := hω
    refine ⟨2 * k, ?_, ?_⟩
    · calc
        2 * k ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 hk
        _ = 2 ^ (n + 1) := by ring
    · rwa [timeGrid_refine]
  have he : {ω | ∃ t ≤ T, u < X t ω} =ᵐ[P] ⋃ n, E n := by
    filter_upwards [hc] with ω hω
    simpa only [mem_setOf_eq, mem_iUnion, E] using propext (cadlag_grid_detect hω hT u)
  refine ⟨(MeasurableSet.iUnion hm).nullMeasurableSet.congr he.symm, ?_⟩
  rw [measure_congr he, hmono.measure_iUnion]
  exact iSup_le hbound

end CriticalFK.P31
