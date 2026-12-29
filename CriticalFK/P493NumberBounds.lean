import CriticalFK.P493OpenNumbers
import CriticalFK.P493Probability

/-! The numerical exceptional set of the reservoir. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P493
open S48

theorem number_bounds {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (p N : ℕ → X → ℕ) (k : ℕ → ℕ) (s a : X → ℝ)
    (hp : ∀ n, Measurable (p n)) (hN : ∀ n, Measurable (N n))
    (hs : Measurable s) (ha : Measurable a) {ε c δ : ℝ} (hδ : 0 < δ)
    (hmax : ∀ᵐ x ∂μ, s x ≤ ε)
    (hr : ∀ᵐ x ∂μ, Tendsto (fun n => (p n x : ℝ) / k n) atTop (𝓝 (s x)))
    (hv : ∀ᵐ x ∂μ, Tendsto (fun n => (N n x : ℝ) * areaUnit (k n)) atTop (𝓝 (a x)))
    {η : ℝ≥0∞} (hη : 0 < η) :
    ∀ᶠ n in atTop,
      μ {x | ¬ (c ≤ s x ∧ s x ≤ ε ∧ |(p n x : ℝ) / k n - s x| < δ ∧
        |(N n x : ℝ) * areaUnit (k n) - a x| < δ)} ≤
        μ {x | s x < c} + η := by
  let E : ℕ → Set X := fun n => {x | δ ≤ |(p n x : ℝ) / k n - s x| ∨
    δ ≤ |(N n x : ℝ) * areaUnit (k n) - a x|}
  have hE (n : ℕ) : MeasurableSet (E n) := by
    have hp' : Measurable (fun x => (p n x : ℝ)) :=
      (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (hp n)
    have hN' : Measurable (fun x => (N n x : ℝ)) :=
      (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (hN n)
    exact (measurableSet_le measurable_const ((hp'.div_const _).sub hs).abs).union
      (measurableSet_le measurable_const ((hN'.mul_const _).sub ha).abs)
  have htail : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∉ E n := by
    filter_upwards [hr, hv] with x hx hy
    have hx' := (Metric.tendsto_nhds.mp hx) δ hδ
    have hy' := (Metric.tendsto_nhds.mp hy) δ hδ
    filter_upwards [hx', hy'] with n hn hn'
    exact not_or.mpr ⟨not_le_of_gt (by simpa only [Real.dist_eq] using hn),
      not_le_of_gt (by simpa only [Real.dist_eq] using hn')⟩
  filter_upwards [eventually_event_probability_lt μ E
    (fun n => (hE n).nullMeasurableSet) htail hη] with n hn
  refine (measure_mono_ae (t := {x | s x < c} ∪ E n) ?_).trans
    ((measure_union_le _ _).trans ?_)
  · filter_upwards [hmax] with x hx
    change (¬ (c ≤ s x ∧ s x ≤ ε ∧ _ ∧ _)) → x ∈ {x | s x < c} ∪ E n
    simp only [mem_union, mem_setOf_eq, E]
    intro h
    by_contra hh
    push_neg at hh
    exact h ⟨hh.1, hx, hh.2.1, hh.2.2⟩
  · exact add_le_add le_rfl hn.le

variable {Ω : Type} [MeasurableSpace Ω]

theorem open_selected_size_law {O : OpenStep Ω} {T : TreeSpace Ω}
    (hT : IsDiskTree T) {d : ℕ} {pick : S07.CornerPath → Option ℕ}
    {k : ℕ → ℕ} (hO : O.Valid T d pick k) (hp : Measurable pick)
    (s : O.Out → ℝ) (hs : Measurable s)
    (he : ∀ᵐ z ∂O.law.prod T.law, s z.1 =
      selectedSize (T.path (O.tree z.1 z.2)) (pick (T.path (O.tree z.1 z.2)))) :
    O.law.map s = T.law.map (fun ω => selectedSize (T.path ω) (pick (T.path ω))) := by
  haveI := hT.1
  haveI := hO.2.1
  let g := fun ω => selectedSize (T.path ω) (pick (T.path ω))
  have hg : Measurable g := measurable_selectedSize hT.2.2.1 (hp.comp hT.2.2.1)
  calc
    O.law.map s = ((O.law.prod T.law).map Prod.fst).map s := by
      rw [Measure.map_fst_prod, measure_univ, one_smul]
    _ = (O.law.prod T.law).map (fun z => s z.1) := Measure.map_map hs measurable_fst
    _ = (O.law.prod T.law).map (g ∘ Function.uncurry O.tree) := Measure.map_congr he
    _ = ((O.law.prod T.law).map (Function.uncurry O.tree)).map g :=
      (Measure.map_map hg hO.2.2.2.2.1).symm
    _ = T.law.map g := by rw [hO.2.2.2.2.2.2.1]

theorem open_selected_size_floor {O : OpenStep Ω} {T : TreeSpace Ω}
    (hT : IsDiskTree T) {d : ℕ} {pick : S07.CornerPath → Option ℕ}
    {k : ℕ → ℕ} (hO : O.Valid T d pick k) (hp : Measurable pick)
    (s : O.Out → ℝ) (hs : Measurable s)
    (he : ∀ᵐ z ∂O.law.prod T.law, s z.1 =
      selectedSize (T.path (O.tree z.1 z.2)) (pick (T.path (O.tree z.1 z.2)))) (c : ℝ) :
    O.law {o | s o < c} =
      T.law {ω | selectedSize (T.path ω) (pick (T.path ω)) < c} := by
  have hg : Measurable (fun ω => selectedSize (T.path ω) (pick (T.path ω))) :=
    measurable_selectedSize hT.2.2.1 (hp.comp hT.2.2.1)
  have h := congrArg (fun μ : Measure ℝ => μ (Iio c))
    (open_selected_size_law hT hO hp s hs he)
  rw [Measure.map_apply hs measurableSet_Iio,
    Measure.map_apply hg measurableSet_Iio] at h
  exact h

#print axioms number_bounds
#print axioms open_selected_size_law
end CriticalFK.P493
