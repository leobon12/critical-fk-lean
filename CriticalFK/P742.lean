import CriticalFK.P495Plan

/-! P742: replacing the three source marks by fresh independent area marks preserves
every normalized finite side window (Gap1 of the plan P495). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace CriticalFK.P742
open S09 P495 ST1.FiniteModel

/-- The old marks are not read, so the resampling kernel is a function of the discrete code. -/
theorem finiteResampling_measurable : Measurable finiteResampling :=
  P191.measurable_of_code _ fun _ _ _ _ _ _ => rfl

abbrev Marks {n : ℕ+} (c : ST1.F n) := ST1.MarkTriple (ST1.representative c).1.val

abbrev Loops {n : ℕ+} (c : ST1.F n) :=
  ST1.Interface (ST1.representative c).1.val (ST1.representative c).2

def insert {n : ℕ+} (c : ST1.F n) (p : Marks c × (Loops c × Bool)) : FiniteMarked :=
  ⟨⟨n, c, p.1⟩, p.2⟩

theorem insert_measurable {n : ℕ+} (c : ST1.F n) : Measurable (insert c) :=
  P191.symm_measurable.comp ((P191.measurable_sigma_in n).comp (P191.measurable_sigma_in c))

def loopLaw {n : ℕ+} (c : ST1.F n) : Measure (Loops c × Bool) :=
  (∑ i : Loops c, Measure.dirac i).prod S08.fairSide

instance loopLaw_sfinite {n : ℕ+} (c : ST1.F n) : SFinite (loopLaw c) := by
  unfold loopLaw; infer_instance

/-- Integration against the law of a map with marks: finite sum over the classes. -/
theorem lintegral_sample (n : ℕ+) {g : FiniteSample → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g x ∂(ST1.sampleMeasure n).map (Sigma.mk n) =
      ∑ c : ST1.F n, ((classWeight c : ℝ≥0∞) / partitionFunction n) *
        ∫⁻ p, g ⟨n, c, p⟩ ∂ST1.markMeasure (ST1.representative c).1.val := by
  have hn : Measurable (Sigma.mk n : ST1.Sample n → FiniteSample) := P191.measurable_sigma_in n
  rw [lintegral_map hg hn, ST1.sampleMeasure, lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hc : Measurable (Sigma.mk c : Marks c → ST1.Sample n) := P191.measurable_sigma_in c
  rw [lintegral_smul_measure, smul_eq_mul]
  congr 1
  exact lintegral_map (hg.comp hn) hc

/-- Over one class the counting of the loops commutes with the integral of the marks. -/
theorem lintegral_class {n : ℕ+} (c : ST1.F n) {f : FiniteMarked → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, ∫⁻ y, f y ∂P191.countingKernel ⟨n, c, p⟩
        ∂ST1.markMeasure (ST1.representative c).1.val =
      ∫⁻ q, ∫⁻ p, f (insert c (p, q)) ∂ST1.markMeasure (ST1.representative c).1.val
        ∂loopLaw c := by
  have h (p : Marks c) : ∫⁻ y, f y ∂P191.countingKernel ⟨n, c, p⟩ =
      ∫⁻ q, f (insert c (p, q)) ∂loopLaw c :=
    lintegral_map hf (P191.symm_measurable.comp (P191.insertLoop_measurable ⟨n, c, p⟩))
  have hF : Measurable (Function.uncurry fun (p : Marks c) (q : Loops c × Bool) =>
      f (insert c (p, q))) := hf.comp (insert_measurable c)
  exact (lintegral_congr h).trans (lintegral_lintegral_swap hF.aemeasurable)

/-- The marked law of the maps with `n` edges. -/
def sizeLaw (n : ℕ+) : Measure FiniteMarked :=
  ((ST1.sampleMeasure n).map (Sigma.mk n)).bind P191.countingKernel

/-- The marked law as a finite sum over the classes, the marks integrated first. -/
theorem lintegral_marked (n : ℕ+) {f : FiniteMarked → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂sizeLaw n =
      ∑ c : ST1.F n, ((classWeight c : ℝ≥0∞) / partitionFunction n) *
          ∫⁻ q, ∫⁻ p, f (insert c (p, q)) ∂ST1.markMeasure (ST1.representative c).1.val
            ∂loopLaw c := by
  have hk : Measurable P191.countingKernel := P191.countingKernel_measurable
  have hg : Measurable fun x => ∫⁻ y, f y ∂P191.countingKernel x :=
    (Measure.measurable_lintegral hf).comp hk
  rw [sizeLaw, Measure.lintegral_bind hk.aemeasurable hf.aemeasurable, lintegral_sample n hg]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [lintegral_class c hf]

theorem size_resampling (n : ℕ+) :
    (sizeLaw n).bind finiteResampling = sizeLaw n := by
  ext s hs
  have hK : Measurable fun x => finiteResampling x s :=
    (Measure.measurable_coe hs).comp finiteResampling_measurable
  rw [Measure.bind_apply hs finiteResampling_measurable.aemeasurable, lintegral_marked n hK,
    ← lintegral_indicator_one hs, lintegral_marked n (measurable_one.indicator hs)]
  refine Finset.sum_congr rfl fun c _ => ?_
  congr 1
  refine lintegral_congr fun q => ?_
  have h (p : Marks c) : finiteResampling (insert c (p, q)) s =
      ∫⁻ p', s.indicator 1 (insert c (p', q))
        ∂ST1.markMeasure (ST1.representative c).1.val := by
    rw [← lintegral_indicator_one hs]
    exact lintegral_map (measurable_one.indicator hs) (remark_measurable (insert c (p, q)))
  have h1 : ST1.markMeasure (ST1.representative c).1.val univ = 1 :=
    (P191.markMeasure_probability _).measure_univ
  simp only [h, lintegral_const]
  rw [h1, mul_one]

theorem marked_resampling (m : ℕ) :
    (finiteMarkedLaw m).bind finiteResampling = finiteMarkedLaw m :=
  size_resampling ⟨m + 1, Nat.succ_pos m⟩

/-- Restriction to an event which does not read the marks commutes with resampling. -/
theorem restrict_resampling (μ : Measure FiniteMarked) {A : Set FiniteMarked}
    (hA : MeasurableSet A) (h : ∀ x p, remark x p ∈ A ↔ x ∈ A) :
    (μ.restrict A).bind finiteResampling = (μ.bind finiteResampling).restrict A := by
  ext s hs
  rw [Measure.bind_apply hs finiteResampling_measurable.aemeasurable, Measure.restrict_apply hs,
    Measure.bind_apply (hs.inter hA) finiteResampling_measurable.aemeasurable,
    ← lintegral_indicator hA]
  refine lintegral_congr fun x => ?_
  rw [finiteResampling, Measure.map_apply (remark_measurable x) (hs.inter hA)]
  by_cases hx : x ∈ A
  · rw [indicator_of_mem hx, finiteResampling, Measure.map_apply (remark_measurable x) hs]
    congr 1
    ext p
    simp [h, hx]
  · rw [indicator_of_notMem hx]
    have he : remark x ⁻¹' (s ∩ A) = ∅ := by
      ext p
      simp [h, hx]
    rw [he, measure_empty]

theorem sideWindow_resampling (a b : ℝ) (side : Bool) (m : ℕ) :
    (finiteSideWindow a b side m).bind finiteResampling = finiteSideWindow a b side m := by
  have hA : MeasurableSet {x : FiniteMarked | x.2.2 = side} :=
    measurable_finiteSide (measurableSet_singleton side)
  rw [finiteSideWindow, restrict_resampling _ hA (fun _ _ => Iff.rfl), finiteWindowLaw,
    restrict_resampling _ (P191.measurable_window a b) (fun _ _ => Iff.rfl), marked_resampling]

theorem Gap1_of : CriticalFK.P495.Gap1 := by
  refine ⟨finiteResampling_measurable, fun a b side m => ?_⟩
  conv_rhs => rw [← sideWindow_resampling a b side m]
  ext s hs
  rw [normalizedFinite, normalizedFinite, sideWindow_resampling,
    Measure.bind_apply hs finiteResampling_measurable.aemeasurable, lintegral_smul_measure,
    ← Measure.bind_apply hs finiteResampling_measurable.aemeasurable, sideWindow_resampling,
    Measure.smul_apply]

#print axioms Gap1_of
end CriticalFK.P742
