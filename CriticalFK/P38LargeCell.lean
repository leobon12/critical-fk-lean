import CriticalFK.P201Small
import CriticalFK.P25NbC
import CriticalFK.P38WindowDiameter

/-! A uniform area bound for a large child of the two-valued layer. The
bound comes from the SLE crossing estimate of P201, transported through
the countable reading of the actual selected layer. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open SupercriticalConformalCovariance (IsConformalBijection)
open scoped Classical ENNReal

namespace CriticalFK.P38
open S10

def LargeChild (U : Window) (A : Layer) (r : ℝ) : Prop :=
  ∃ i : ℕ, r < Metric.diam (points (cell U A i))

def WideReading (t : ℕ → ℂ) (r : ℝ) : Set P201.Reading :=
  {R | ∃ i j, R.1 i j ∧ r < dist (t i) (t j)}

theorem measurableSet_wideReading (t : ℕ → ℂ) (r : ℝ) :
    MeasurableSet (WideReading t r) := by
  simp only [WideReading, ofPred_exists]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j =>
    (P201.meas_r1 i j).inter (MeasurableSet.const _)

theorem chart_dense {U : Window} {φ : ℂ → ℂ}
    (hφ : IsConformalBijection φ (points hWin) (points U))
    {s : ℕ → ℂ} (hs : P201.Dq s) {O : Set ℂ}
    (hO : IsOpen O) (hOU : O ⊆ points U) (hne : O.Nonempty) :
    ∃ i, φ (s i) ∈ O := by
  obtain ⟨y, hy⟩ := hne
  obtain ⟨z, hz, hzy⟩ := hφ.2.surjOn (hOU hy)
  obtain ⟨i, hi⟩ := hs.dense (points hWin ∩ φ ⁻¹' O)
    (hφ.1.continuousOn.isOpen_inter_preimage QuantumZipper.isOpen_H hO)
    inter_subset_left ⟨z, hz, by simpa only [mem_preimage, hzy] using hy⟩
  exact ⟨i, hi.2⟩

theorem closure_dense_window {U W : Window} (hWU : points W ⊆ points U)
    {t : ℕ → ℂ}
    (ht : ∀ O : Set ℂ, IsOpen O → O ⊆ points U → O.Nonempty → ∃ i, t i ∈ O) :
    closure (t '' {i | t i ∈ points W}) = closure (points W) := by
  apply le_antisymm
  · exact closure_mono (by rintro _ ⟨i, hi, rfl⟩; exact hi)
  · apply closure_minimal _ isClosed_closure
    intro z hz
    apply mem_closure_iff.2
    intro O hO hzO
    obtain ⟨i, hi⟩ := ht (O ∩ points W) (hO.inter W.isOpen)
      (inter_subset_right.trans hWU) ⟨z, hzO, hz⟩
    exact ⟨t i, hi.1, i, hi.2, rfl⟩

theorem largeChild_iff_wideReading {U : Window} {A : Layer}
    (hU : Bornology.IsBounded (points U)) {t : ℕ → ℂ}
    (ht : ∀ O : Set ℂ, IsOpen O → O ⊆ points U → O.Nonempty → ∃ i, t i ∈ O)
    {r : ℝ} (hr : 0 ≤ r) (v : ℝ) :
    LargeChild U A r ↔ P201.LC U t v A ∈ WideReading t r := by
  constructor
  · rintro ⟨n, hn⟩
    by_contra h
    have hp : ∀ i j, t i ∈ points (cell U A n) →
        t j ∈ points (cell U A n) → dist (t i) (t j) ≤ r := by
      intro i j hi hj
      exact le_of_not_gt fun hd => h ⟨i, j, ⟨n, hi, hj⟩, hd⟩
    have he := closure_dense_window (cell_subset U A n) ht
    have hd : Metric.diam (t '' {i | t i ∈ points (cell U A n)}) ≤ r :=
      Metric.diam_le_of_forall_dist_le hr (by
        rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
        exact hp i j hi hj)
    rw [← Metric.diam_closure, he, Metric.diam_closure] at hd
    exact hn.not_ge hd
  · rintro ⟨i, j, ⟨n, hi, hj⟩, hd⟩
    exact ⟨n, hd.trans_le (Metric.dist_le_diam_of_mem
      (hU.subset (cell_subset U A n)) hi hj)⟩

theorem measurableSet_largeChild (U : Window) (r : ℝ) :
    MeasurableSet {A : Layer | LargeChild U A r} := by
  simp only [LargeChild, ofPred_exists]
  exact MeasurableSet.iUnion fun n => measurableSet_lt measurable_const
    (measurable_window_diam.comp ((P202.measurable_cell n).comp
      (measurable_const.prodMk measurable_id)))

theorem largeChild_probability_bound {α C : ℝ} (hE : P201.Est α C)
    {U : Window} (hU : S43.BoundedDisk U) (c : ℝ) {F : Fld U → Layer}
    (hF : TwoValuedMap U c (2 * heightGap) (2 * heightGap) F)
    {r : ℝ} (hr : 0 < r) :
    (gffLaw U (fun _ => c)) {k | LargeChild U (F k) r} ≤
      ENNReal.ofReal (9 * P201.Kc α C / r ^ 2) * volume (points U) := by
  obtain ⟨φ, hφ⟩ := P25.exists_chart hU
  obtain ⟨s, hs, -⟩ := P201.exists_dq P201.I_mem_H
  let T := P25.T0 P201.q22
  let N := P25.Typed.Nf P201.q22 (P25.ty0 P201.q22)
  have hP := (P25.T0_ok P201.q22).prob
  have hR : P25.Rgn T.P (2 * P25.lm4) (2 * P25.lm4) (T.rg N) (T.vf N) :=
    P25.T0_rgn P201.q22
  have hg : 0 < heightGap := P25.gap_eq ▸ P25.lm4_pos
  have he := P201.read_law hφ hU hR (by linarith [P25.lm4_pos])
    (by linarith [P25.lm4_pos]) (by rw [P25.gap_eq]; linarith [P25.lm4_pos])
    (by simpa only [P25.gap_eq] using hF) hs.mem (t := fun i => φ (s i))
    (c := c) (v := 0) (fun _ => rfl) (measurableSet_wideReading (fun i => φ (s i)) r)
  have hd : ∀ O : Set ℂ, IsOpen O → O ⊆ points U → O.Nonempty →
      ∃ i, φ (s i) ∈ O := fun _ hO hOU hne => chart_dense hφ hs hO hOU hne
  have hevent : {k | LargeChild U (F k) r} =
      {k | P201.LC U (fun i => φ (s i)) (c + 0) (F k) ∈
        WideReading (fun i => φ (s i)) r} := by
    ext k
    exact largeChild_iff_wideReading hU.2 hd hr.le _
  rw [hevent, ← he]
  have hsub : {ω | P201.Cd s 0 (T.rg N ω) (T.vf N ω) ∈
      WideReading (fun i => φ (s i)) r} ⊆ {ω | P201.Lg (T.rg N ω) φ r} := by
    rintro ω ⟨i, j, hij, hr'⟩
    change s j ∈ connectedComponentIn (T.rg N ω) (s i) at hij
    have hi : s i ∈ T.rg N ω := by
      by_contra hi
      rw [connectedComponentIn_eq_empty hi] at hij
      exact hij
    exact ⟨s i, hi, s j, hij, by simpa only [dist_eq_norm] using hr'.le⟩
  have hR' : P25.Rgn T.P (2 * P25.lm4 + 0) (2 * P25.lm4 - 0)
      (T.rg N) (T.vf N) := by simpa only [add_zero, sub_zero] using hR
  have hb := P201.prob_lg hE (y := 0) (by right; left; rfl)
    hR' hφ.1 hφ.2.injOn hr
  change T.P {ω | P201.Lg (T.rg N ω) φ r} ≤
    ENNReal.ofReal (9 * P201.Kc α C / r ^ 2) * volume (φ '' points hWin) at hb
  rw [hφ.2.image_eq] at hb
  exact (measure_mono hsub).trans hb

theorem s43_largeChild_probability_bound (h : S43.U6_1a) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ U : Window, S43.BoundedDisk U → ∀ c r : ℝ, 0 < r →
      (gffLaw U (fun _ => c)) {k | LargeChild U (rootLayer U c k) r} ≤
        ENNReal.ofReal (K / r ^ 2) * volume (points U) := by
  obtain ⟨α, C, hE⟩ := P201.exists_est
  refine ⟨9 * P201.Kc α C, mul_nonneg (by norm_num) (P201.Kc_nonneg hE), ?_⟩
  intro U hU c r hr
  exact largeChild_probability_bound hE hU c (rootLayer_map h.1 hU c) hr

#print axioms s43_largeChild_probability_bound

end CriticalFK.P38
