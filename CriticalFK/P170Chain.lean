import CriticalFK.P170Span
import CriticalFK.P170Exchange

/-! P170: the mean number of loops which separate two points, between two integrals over
the law of the span. Only translations of the loop law are used. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P170
open S08 ST3
open ST2 (SphereProbability reembeddedArea normalizingMap DistinctMarks)
open IGBlueprint (pt pole)

/-- Loops with `x` inside, `y` outside and inner area in `[lo, hi]`. -/
def crossing (lo hi : ℝ≥0∞) (μ : SphereProbability) (x y : Sph) (η : Loop) : ℝ≥0∞ :=
  if x ∈ loopInterior η ∧ y ∈ outer η ∧ (μ : Measure Sph) (loopInterior η) ∈ Icc lo hi then 1 else 0

/-- The mean of a sum over all loops. -/
def meanSum (ν : Measure LoopCollection) (g : Loop → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ Γ, ∑' i : Occurrence Γ, g (occurrenceLoop i) ∂ν

def TranslationInvariant (ν : Measure LoopCollection) : Prop :=
  ∀ b : ℂ, ν.map (mapCollection (P65.affineMap 1 b one_ne_zero)) = ν

theorem count_sum {Γ : LoopCollection} {g : Loop → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ η, g η ∂loopCounting Γ = ∑' i : Occurrence Γ, g (occurrenceLoop i) := by
  rw [loopCounting, lintegral_sum_measure]
  exact tsum_congr fun i => lintegral_dirac' _ hg

theorem measurable_sum {g : Loop → ℝ≥0∞} (hg : Measurable g) :
    Measurable (fun Γ : LoopCollection => ∑' i : Occurrence Γ, g (occurrenceLoop i)) := by
  have h := hg.lintegral_kernel (κ := countingKernel)
  simp_rw [← count_sum hg]
  exact h

theorem meanSum_map {ν : Measure LoopCollection} {f : Sph ≃ₜ Sph}
    (hf : ν.map (mapCollection f) = ν) {g : Loop → ℝ≥0∞} (hg : Measurable g) :
    meanSum ν g = meanSum ν (fun η => g (η.map f)) := by
  conv_lhs => rw [meanSum, ← hf]
  rw [lintegral_map (measurable_sum hg) (mapCollection_continuous f).measurable]
  refine lintegral_congr fun Γ => ?_
  obtain ⟨e, he⟩ := mapCollection_spec f Γ
  rw [← e.tsum_eq]
  exact tsum_congr fun i => by rw [he]

theorem measurable_innerArea (μ : SphereProbability) :
    Measurable (fun η : Loop => (μ : Measure Sph) (loopInterior η)) :=
  measurable_measure_prodMk_left measurableSet_inner

theorem measurable_crossing (lo hi : ℝ≥0∞) (μ : SphereProbability) (x y : Sph) :
    Measurable (crossing lo hi μ x y) := by
  refine Measurable.ite ?_ measurable_const measurable_const
  have h1 : MeasurableSet {η : Loop | x ∈ loopInterior η} :=
    (measurable_id.prodMk measurable_const) measurableSet_inner
  have h2 : MeasurableSet {η : Loop | y ∈ outer η} :=
    (measurable_id.prodMk measurable_const) measurableSet_outer
  exact h1.inter (h2.inter (measurable_innerArea μ measurableSet_Icc))

theorem crossing_map {lo hi : ℝ≥0∞} {μ : SphereProbability} {f : Sph ≃ₜ Sph}
    (hf : f OnePoint.infty = OnePoint.infty) (x y : Sph) (η : Loop) :
    crossing lo hi μ (f x) (f y) (η.map f) = crossing lo hi (reembeddedArea f μ) x y η := by
  unfold crossing
  have h1 : (reembeddedArea f μ : Measure Sph) (loopInterior η) =
      (μ : Measure Sph) (f '' loopInterior η) := by
    rw [P49.reembeddedArea_exact]
    refine (f.symm.toMeasurableEquiv.map_apply _).trans ?_
    congr 1
    exact (f.image_eq_preimage_symm _).symm
  rw [inner_map hf, outer_map hf, h1, f.injective.mem_set_image, f.injective.mem_set_image]

/-! ### The Campbell formula of the chain -/

theorem campbell_iter {ν : Measure LoopCollection} {I : ℝ} {Q : Measure ChainShape}
    [IsProbabilityMeasure Q] 
    (hC : chainCampbell ν = ENNReal.ofReal I • (volume : Measure ℝ).prod Q)
    {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ Γ, ∑' i : Occurrence Γ, (if surroundsZero (occurrenceLoop i) then
        f (logRadius (occurrenceLoop i), loopSpan (occurrenceLoop i)) else 0) ∂ν =
      ENNReal.ofReal I * ∫⁻ t, ∫⁻ a, f (t, a.2.1) ∂Q := by
  have hF : Measurable (fun x : ℝ × ChainShape => f (x.1, x.2.2.1)) := by fun_prop
  have h1 : ∫⁻ x, f (x.1, x.2.2.1) ∂chainCampbell ν =
      ENNReal.ofReal I * ∫⁻ t, ∫⁻ a, f (t, a.2.1) ∂Q := by
    rw [hC, lintegral_smul_measure, lintegral_prod _ hF.aemeasurable, smul_eq_mul]
  rw [← h1, chainCampbell_eq, Measure.lintegral_bind measurable_chainKernel.aemeasurable hF.aemeasurable]
  refine lintegral_congr fun Γ => ?_
  rw [chainKernel, lintegral_sum_measure]
  refine tsum_congr fun i => ?_
  simp only
  by_cases h : surroundsZero (occurrenceLoop i)
  · rw [ite_eq_left h, ite_eq_left h]
    exact (lintegral_dirac' (logRadius (occurrenceLoop i), normalizedMap (occurrenceLoop i),
      loopSpan (occurrenceLoop i), nextDrop Γ (occurrenceLoop i)) hF).symm
  · rw [ite_eq_right h, ite_eq_right h, lintegral_zero_measure]

/-- Upper and lower observables, with the second point at one. -/
def upObs (lo : ℝ≥0∞) (μ : SphereProbability) (x : ℝ × ℝ) : ℝ≥0∞ :=
  if x.1 ≤ x.2 ∧ lo ≤ (μ : Measure Sph) (disc (x.1 + x.2 + 1)) then 1 else 0

def loObs (lo hi : ℝ≥0∞) (μ : SphereProbability) (x : ℝ × ℝ) : ℝ≥0∞ :=
  if x.1 + x.2 < 0 ∧ lo ≤ (μ : Measure Sph) (disc (x.1 - x.2)) ∧
    (μ : Measure Sph) (disc (x.1 + x.2 + 1)) ≤ hi then 1 else 0

theorem measurable_disc_area (μ : SphereProbability) :
    Measurable (fun u : ℝ => (μ : Measure Sph) (disc u)) :=
  Monotone.measurable fun _ _ h => measure_mono (disc_mono h)

theorem measurable_upObs (lo : ℝ≥0∞) (μ : SphereProbability) : Measurable (upObs lo μ) :=
  Measurable.ite ((measurableSet_le measurable_fst measurable_snd).inter
    (measurableSet_le measurable_const ((measurable_disc_area μ).comp
      ((measurable_fst.add measurable_snd).add_const 1)))) measurable_const measurable_const

theorem measurable_loObs (lo hi : ℝ≥0∞) (μ : SphereProbability) : Measurable (loObs lo hi μ) :=
  Measurable.ite ((measurableSet_lt (measurable_fst.add measurable_snd) measurable_const).inter
    ((measurableSet_le measurable_const ((measurable_disc_area μ).comp
      (measurable_fst.sub measurable_snd))).inter
    (measurableSet_le ((measurable_disc_area μ).comp
      ((measurable_fst.add measurable_snd).add_const 1)) measurable_const)))
    measurable_const measurable_const

theorem disc_scale {z : ℂ} (hz : z ≠ 0) (u : ℝ) :
    P65.affineMap z 0 hz '' disc u = disc (u + Real.log ‖z‖) := by
  have h0 := norm_pos_iff.2 hz
  have he : Real.exp (u + Real.log ‖z‖) = Real.exp u * ‖z‖ := by
    rw [Real.exp_add, Real.exp_log h0]
  apply Subset.antisymm
  · rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    rw [mem_ball_zero_iff] at hw
    have e : P65.affineMap z 0 hz (OnePoint.some w) = (OnePoint.some (z * w + 0) : Sph) :=
      P65.affineMap_pt z 0 hz w
    rw [e, mem_disc, he, add_zero, norm_mul, mul_comm]
    exact mul_lt_mul_of_pos_right hw h0
  · rintro _ ⟨w, hw, rfl⟩
    rw [mem_ball_zero_iff, he] at hw
    refine ⟨OnePoint.some (w / z), mem_disc.2 ?_, ?_⟩
    · rwa [norm_div, div_lt_iff₀ h0]
    · have e : P65.affineMap z 0 hz (OnePoint.some (w / z)) = (OnePoint.some (z * (w / z) + 0) : Sph) :=
        P65.affineMap_pt z 0 hz _
      rw [e, add_zero, mul_div_cancel₀ _ hz]

theorem area_scale (μ : SphereProbability) {z : ℂ} (hz : z ≠ 0) (u : ℝ) :
    (reembeddedArea (P65.affineMap z 0 hz) μ : Measure Sph) (disc u) =
      (μ : Measure Sph) (disc (u + Real.log ‖z‖)) := by
  rw [P49.reembeddedArea_exact, ← disc_scale hz]
  refine ((P65.affineMap z 0 hz).symm.toMeasurableEquiv.map_apply _).trans ?_
  congr 1
  exact ((P65.affineMap z 0 hz).image_eq_preimage_symm _).symm

/-- `z ↦ (y - x) z + x` is the normalizing map of `(x, y, ∞)`. -/
theorem normalizing_affine {x y : ℂ} (h : y - x ≠ 0) :
    (P65.affineMap (y - x) 0 h).trans (P65.affineMap 1 x one_ne_zero) =
      normalizingMap ![pt x, pt y, pole] := by
  have hxy : x ≠ y := fun e => h (by rw [e, sub_self])
  refine ST2.normalizingMap_unique ?_ _ (P46.isMobius_trans _ _ (P65.affineMap_mobius 1 x _)
    (P65.affineMap_mobius (y - x) 0 h)) ?_
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [pt, pole]
  · intro i
    fin_cases i
    · change P65.affineMap 1 x _ (P65.affineMap (y - x) 0 h (pt 0)) = pt x
      rw [P65.affineMap_pt, P65.affineMap_pt]; congr 1; ring
    · change P65.affineMap 1 x _ (P65.affineMap (y - x) 0 h (pt 1)) = pt y
      rw [P65.affineMap_pt, P65.affineMap_pt]; congr 1; ring
    · change P65.affineMap 1 x _ (P65.affineMap (y - x) 0 h pole) = pole
      rw [P65.affineMap_pole, P65.affineMap_pole]

end CriticalFK.P170
