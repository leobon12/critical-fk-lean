import CriticalFK.P1160Read
import CriticalFK.P1161
import CriticalFK.P191TransferRed
import CriticalFK.P445

/-! P1160: one side of the map with n edges against the same side of the map of random size:
on compact windows of the opposite perimeter the exact law is at most a constant times the free one. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Classical ENNReal
namespace CriticalFK.P1160
open I01 S03 S48 P659

theorem reservoir : S09.ReservoirLocalLimit := P494.reservoir_limit

/-- The opposite perimeter lies in the window. -/
def Window (m : ℝ) (P : ℝ) (s : Bool) (c : P191.CutCode) : Prop :=
  m⁻¹ ≤ (codeDisk c !s).1 / P ∧ (codeDisk c !s).1 / P ≤ m

theorem fillings_bound {m : ℝ} (hm : 1 < m) : ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ᶠ n : ℕ in atTop, ∀ (s : Bool) (k l : ℕ) (A : Set S08.Filling),
    (n : ℝ≥0∞) * ringFillings k l {q | q.2 ∈ volumeConstraint n k l ∧ Window m (B n) s ⟨(k, l), q⟩ ∧ codeDisk ⟨(k, l), q⟩ s ∈ A} ≤
      K * ringFillings k l {q | codeDisk ⟨(k, l), q⟩ s ∈ A} := by
  have hm0 : 0 < m⁻¹ := by positivity
  have hmm : m⁻¹ < m := (inv_lt_one_of_one_lt₀ hm).trans hm
  refine ⟨ENNReal.ofReal (4 * Real.exp (-2) / m⁻¹ ^ 2 + 1), ENNReal.ofReal_ne_top, ?_⟩
  filter_upwards [P191.blue_side_bound reservoir hm0 hmm, P191.red_side_bound P660.ring_law reservoir hm0 hmm]
    with n h1 h2 s k l A
  obtain ⟨p1, p2, -⟩ := P660.ring_law.2.2.2 k l
  have p3 : IsProbabilityMeasure (criticalDisk k) := inferInstance
  have p4 : IsProbabilityMeasure (criticalDisk l) := inferInstance
  cases s with
  | false =>
    by_cases hw : m⁻¹ ≤ l / B n ∧ l / B n ≤ m
    swap
    · rw [show {q : RingWord k l × (Disk k × Disk l) | q.2 ∈ volumeConstraint n k l ∧ Window m (B n) false ⟨(k, l), q⟩ ∧
        codeDisk ⟨(k, l), q⟩ false ∈ A} = ∅ from eq_empty_of_forall_notMem fun q h => hw h.2.1, measure_empty, mul_zero]
      exact zero_le
    have h3 := h1 k l hw.1 hw.2 {q | (⟨k, q.2⟩ : S08.Filling) ∈ A}
    refine le_trans (mul_le_mul_right (measure_mono fun q hq => And.intro hq.1 hq.2.2) _) (h3.trans (mul_le_mul_right ?_ _))
    have e : {q : RingWord k l × Disk k | (⟨k, q.2⟩ : S08.Filling) ∈ A} = univ ×ˢ {D | (⟨k, D⟩ : S08.Filling) ∈ A} := by ext q; simp
    have e' : {q : RingWord k l × (Disk k × Disk l) | codeDisk ⟨(k, l), q⟩ false ∈ A} = univ ×ˢ ({D | (⟨k, D⟩ : S08.Filling) ∈ A} ×ˢ univ) := by
      ext q; simp [codeDisk]
    rw [e, e', ringFillings, independentDisks, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, mul_one]
  | true =>
    by_cases hw : m⁻¹ ≤ k / B n ∧ k / B n ≤ m
    swap
    · rw [show {q : RingWord k l × (Disk k × Disk l) | q.2 ∈ volumeConstraint n k l ∧ Window m (B n) true ⟨(k, l), q⟩ ∧
        codeDisk ⟨(k, l), q⟩ true ∈ A} = ∅ from eq_empty_of_forall_notMem fun q h => hw h.2.1, measure_empty, mul_zero]
      exact zero_le
    have h3 := h2 k l hw.1 hw.2 {q | (⟨l, q⟩ : S08.Filling) ∈ A}
    refine le_trans (mul_le_mul_right (measure_mono fun q hq => And.intro hq.1 hq.2.2) _) (h3.trans (mul_le_mul_right ?_ _))
    have e' : {q : RingWord k l × (Disk k × Disk l) | codeDisk ⟨(k, l), q⟩ true ∈ A} = univ ×ˢ (univ ×ˢ {D | (⟨l, D⟩ : S08.Filling) ∈ A}) := by
      ext q; simp [codeDisk]
    rw [e', ringFillings, independentDisks, Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, one_mul, one_mul]

/-- The code of the mixed pair with exactly n edges. -/
theorem code_bound {m : ℝ} (hm : 1 < m) : ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ᶠ n : ℕ in atTop, ∀ (P : ℝ) (s : Bool) (A : Set S08.Filling),
    (n : ℝ≥0∞) * mixedCode P {c | c.2.2 ∈ volumeConstraint n c.1.1 c.1.2 ∧ Window m (B n) s c ∧ codeDisk c s ∈ A} ≤
      K * mixedCode P {c | codeDisk c s ∈ A} := by
  obtain ⟨K, hK, h⟩ := fillings_bound hm
  refine ⟨K, hK, h.mono fun n hn P s A => ?_⟩
  rw [mixedCode, S09.normalizedFinite, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm, mul_left_comm K]
  refine mul_le_mul_right ?_ _
  rw [Measure.sum_apply _ .of_discrete, Measure.sum_apply _ .of_discrete, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun p => ?_
  split_ifs with hp
  · rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm, mul_left_comm K,
      Measure.map_apply .of_discrete .of_discrete, Measure.map_apply .of_discrete .of_discrete]
    exact mul_le_mul_right (hn s p.1 p.2 A) _
  · simp

/-- **The finite bound.** -/
theorem exact_bound {m : ℝ} (hm : 1 < m) : ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ᶠ n : ℕ in atTop, ∀ (s : Bool) (a : List ℕ) (V : Set Obs),
    exactPalmLaw n (unitScale n) {x | Window m (unitScale n) s (readCode x) ∧ obs P660.ring_law s a x ∈ V} ≤
      K * pairLaw (unitScale n) {x | obs P660.ring_law s a x ∈ V} := by
  obtain ⟨K, hK, h⟩ := code_bound hm
  obtain ⟨C, hC, h'⟩ := P1161.size_probability
  have hB : Tendsto (fun n : ℕ => B (n+1)) atTop atTop := P70.B_tendsto.comp (tendsto_add_atTop_nat 1)
  refine ⟨C * K, ENNReal.mul_ne_top hC hK, ?_⟩
  filter_upwards [(tendsto_add_atTop_nat 1).eventually h, h', hB.eventually_ge_atTop 2] with n h1 h2 hB2 s a V
  have hP : unitScale n = B (n+1) := max_eq_right hB2
  have hP0 : 0 < unitScale n := by rw [hP]; linarith
  set P := unitScale n with hPd
  have hr := P660.ring_law
  have p1 : IsProbabilityMeasure (pairLaw P) := pairLaw_probability hr hP0
  have p2 : IsProbabilityMeasure seedsLaw := seeds_probability
  have p3 : IsProbabilityMeasure (mixedCode P) := mixedCode_probability hr hP0
  set σ : Measure (Bool → Seeds) := Measure.pi fun _ : Bool => seedsLaw
  have hz : pairLaw P (P594.sizeSet n) ≠ 0 := fun h0 => by
    change 1 ≤ C * _ * pairLaw P (P594.sizeSet n) at h2
    rw [h0, mul_zero] at h2; exact absurd h2 (by simp)
  have ht := measure_ne_top (pairLaw P) (P594.sizeSet n)
  rw [P594.exact_eq hz ht, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply' (P594.measurableSet_size n)]
  -- the two events in code and seeds
  have hκ : Measurable fun x : PalmSample => (readCode x, tapes hr x) := readCode_measurable.prodMk (tapes_measurable hr)
  let W : Set (P191.CutCode × (Bool → Seeds)) := {z | codeVal a (codeDisk z.1 s) (z.2 s) ∈ V}
  let W' : Set (P191.CutCode × (Bool → Seeds)) :=
    {z | z.1.2.2 ∈ volumeConstraint (n+1) z.1.1.1 z.1.1.2 ∧ Window m (B (n+1)) s z.1 ∧ codeVal a (codeDisk z.1 s) (z.2 s) ∈ V}
  have mf := pairVal_measurable s a
  have mW : MeasurableSet W := mf (MeasurableSet.of_discrete (s := V))
  have mW' : MeasurableSet W' := (measurable_fst (MeasurableSet.of_discrete (s := {c : P191.CutCode | c.2.2 ∈ volumeConstraint (n+1) c.1.1 c.1.2}))).inter
    ((measurable_fst (MeasurableSet.of_discrete (s := {c : P191.CutCode | Window m (B (n+1)) s c}))).inter mW)
  have e1 : pairLaw P {x | obs P660.ring_law s a x ∈ V} = ((mixedCode P).prod σ) W := by
    rw [← code_tapes_law hr hP0, Measure.map_apply hκ mW]
    rfl
  have e2 : pairLaw P ({x | Window m P s (readCode x) ∧ obs P660.ring_law s a x ∈ V} ∩ P594.sizeSet n) ≤ ((mixedCode P).prod σ) W' := by
    rw [← code_tapes_law hr hP0, Measure.map_apply hκ mW']
    refine measure_mono_ae ?_
    filter_upwards [P1161.code_volume P] with x hv
    rintro ⟨⟨h3, h4⟩, h5⟩
    have h5' : x.1 = n := h5
    rw [h5'] at hv
    exact ⟨hv, by rw [← hP]; exact h3, h4⟩
  have e3 : ((n + 1 : ℕ) : ℝ≥0∞) * ((mixedCode P).prod σ) W' ≤ K * ((mixedCode P).prod σ) W := by
    rw [Measure.prod_apply_symm mW', Measure.prod_apply_symm mW, ← lintegral_const_mul _ (measurable_measure_prodMk_right mW'),
      ← lintegral_const_mul _ (measurable_measure_prodMk_right mW)]
    exact lintegral_mono fun u => h1 P s {D | codeVal a D (u s) ∈ V}
  have e4 : (pairLaw P (P594.sizeSet n))⁻¹ ≤ C * ((n + 1 : ℕ) : ℝ≥0∞) := by
    calc (pairLaw P (P594.sizeSet n))⁻¹ = 1 * (pairLaw P (P594.sizeSet n))⁻¹ := (one_mul _).symm
      _ ≤ C * ((n + 1 : ℕ) : ℝ≥0∞) * pairLaw P (P594.sizeSet n) * (pairLaw P (P594.sizeSet n))⁻¹ := mul_le_mul_left h2 _
      _ = _ := by rw [mul_assoc, ENNReal.mul_inv_cancel hz ht, mul_one]
  calc _ ≤ C * ((n + 1 : ℕ) : ℝ≥0∞) * ((mixedCode P).prod σ) W' := mul_le_mul' e4 e2
    _ = C * (((n + 1 : ℕ) : ℝ≥0∞) * ((mixedCode P).prod σ) W') := mul_assoc _ _ _
    _ ≤ C * (K * ((mixedCode P).prod σ) W) := mul_le_mul_right e3 _
    _ = _ := by rw [e1, mul_assoc]

end CriticalFK.P1160
