import CriticalFK.P2131Side
import CriticalFK.P2131Mean
import CriticalFK.P1836Mean

/-! P2131: rarely a long loop has a small side (`rare`). The central loop has the chances of the weights given the map (`P1836.stage_mean`), so the mean of
1/weight over the central loops which are long and have a small side is the mean number of such loops, divided by the total weight. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P2131
open I01 ST3 S09 P704 P1830 P1836

variable {Ω : Type} [MeasurableSpace Ω]

/-- Bad sets which decrease and leave almost every point: for large index they are small, uniformly late. -/
theorem uniform {μ : Measure Ω} [IsFiniteMeasure μ] {S : ℕ → ℕ → Set Ω} (hm : ∀ n j, MeasurableSet (S n j)) (ha : ∀ n m j, n ≤ m → S m j ⊆ S n j)
    (h : ∀ᵐ ω ∂μ, ∃ n, ∀ᶠ j in atTop, ω ∉ S n j) {η : ℝ≥0∞} (hη : η ≠ 0) : ∃ n, ∀ᶠ j in atTop, μ (S n j) ≤ η := by
  let D : ℕ → Set Ω := fun n => ⋃ j ≥ n, S n j
  have hD : Antitone D := fun n m hnm => iUnion₂_subset fun j hj => (ha n m j hnm).trans (subset_iUnion₂_of_subset j (hnm.trans hj) subset_rfl)
  have h0 : μ (⋂ n, D n) = 0 := by
    refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 h)
    rintro ⟨n, hn⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 hn
    obtain ⟨j, hj, hj'⟩ := mem_iUnion₂.1 (mem_iInter.1 hω (max n N))
    exact hN j ((le_max_right _ _).trans hj) (ha n _ j (le_max_left _ _) hj')
  have h1 := tendsto_measure_iInter_atTop (μ := μ) (s := D) (fun n => (MeasurableSet.iUnion fun j => .iUnion fun _ => hm n j).nullMeasurableSet) hD
    ⟨0, measure_ne_top _ _⟩
  rw [h0] at h1
  obtain ⟨n, hn⟩ := (h1.eventually (gt_mem_nhds (pos_iff_ne_zero.2 hη))).exists
  exact ⟨n, eventually_atTop.2 ⟨n, fun j hj => (measure_mono (subset_iUnion₂_of_subset j hj subset_rfl)).trans hn.le⟩⟩

/-- What is read from the map without its marks is measurable. -/
theorem map_measurable {Y : Type*} [MeasurableSpace Y] (F : ∀ k, ST1.F (ST4.size k) → Y) : Measurable fun b : Bare => F b.1 b.2.1 :=
  P191.measurable_sigma_out _ fun k => P191.measurable_sigma_out _ fun c => (measurable_const : Measurable fun _ => F k c)

/-- A function of the loop, as a function of the flag. -/
def lift (h : ∀ k (c : ST1.F (ST4.size k)), ST1.Interface (ST1.representative c).1.val (ST1.representative c).2 → ℝ≥0∞) : FlagFun :=
  fun b t => h b.1 b.2.1 (loopThrough b t)

variable (h : ∀ k (c : ST1.F (ST4.size k)), ST1.Interface (ST1.representative c).1.val (ST1.representative c).2 → ℝ≥0∞)

theorem lift_borel : Borel (lift h) := fun k t => P191.measurable_sigma_out _ fun c =>
  (measurable_const : Measurable fun _ => h k c ((ST1.interfaceGraph (ST1.representative c).1.val (ST1.representative c).2).connectedComponentMk t))

theorem average_lift {P : ℝ} (hP : 1 < P) (b : Bare) :
    average P (lift h) b = (ENNReal.ofReal (totalAt P b))⁻¹ * ∑ c : Loops b, ENNReal.ofReal (heftAt P b c) * h b.1 b.2.1 c := by
  have hc := common_pos hP b.1
  have h0 (i : Loops b) : 0 ≤ heftAt P b i := heft_nonneg (by linarith) _ _
  have h1 : massAt P b = ENNReal.ofReal (common P b.1) * ENNReal.ofReal (totalAt P b) := by
    rw [massAt, ← Finset.sum_fiberwise (s := Finset.univ) (g := loopThrough b), totalAt, ← ENNReal.ofReal_mul hc.le, Finset.mul_sum,
      ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg hc.le (h0 i)]
    exact Finset.sum_congr rfl fun i _ => loop_mass hP b i
  have h2 : ∑ t, weightAt P b t * lift h b t = ENNReal.ofReal (common P b.1) * ∑ c : Loops b, ENNReal.ofReal (heftAt P b c) * h b.1 b.2.1 c := by
    rw [← Finset.sum_fiberwise (s := Finset.univ) (g := loopThrough b), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e1 : ∑ t with loopThrough b t = i, weightAt P b t * lift h b t = ∑ t with loopThrough b t = i, weightAt P b t * h b.1 b.2.1 i :=
      Finset.sum_congr rfl fun t ht => by rw [lift, (Finset.mem_filter.1 ht).2]
    rw [e1, ← Finset.sum_mul, loop_mass hP b i, ENNReal.ofReal_mul hc.le, mul_assoc]
  have c0 : ENNReal.ofReal (common P b.1) ≠ 0 := (ENNReal.ofReal_pos.2 hc).ne'
  rw [P1836.average, h1, h2, ENNReal.mul_inv (.inl c0) (.inl ENNReal.ofReal_ne_top), mul_mul_mul_comm, ENNReal.inv_mul_cancel c0 ENNReal.ofReal_ne_top, one_mul]

variable {κ : SurfaceKind} {x : RawSurfaceData Ω}

/-- The tail of long central loops, at the stages. -/
theorem stage_tail (hx : IsSurface κ x) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ j in atTop, ∀ M : ℝ, 1 ≤ M →
    ∫⁻ ω, longOf (x.primary.scale j) M (x.primary.finite j ω) ∂x.primary.law ≤ ENNReal.ofReal (C / M) := by
  have key : ∀ j M, ∫⁻ ω, longOf (x.primary.scale j) M (x.primary.finite j ω) ∂x.primary.law =
      ∫⁻ z, longOf (x.primary.scale j) M z ∂x.primary.law.map (x.primary.finite j) := fun j M => by
    refine (lintegral_map ?_ (finite_measurable hx j)).symm
    exact onSample_measurable (lift_borel fun _ c i => longInv (x.primary.scale j) M (S03.bluePerimeter (ST1.representative c) i, S03.redPerimeter (ST1.representative c) i))
  simp_rw [key]
  cases κ with
  | free =>
    have h := hx.1.1.1
    simp_rw [fun j => (h.2.1 j).2.2]
    obtain ⟨C, hC, h1⟩ := free_tail
    exact ⟨C, hC, h.1.eventually h1⟩
  | unit n =>
    have h := hx.1
    simp_rw [fun j => (h.2.2.1 j).2, h.2.1]
    obtain ⟨C, hC, h1⟩ := unit_tail
    exact ⟨C, hC, h.1.eventually h1⟩

/-- The inverse weight in the middle. -/
theorem inv_mid {ε M : ℝ} (hε : 0 < ε) (hM : 1 ≤ M) : ∃ D : ℝ, 0 < D ∧ ∀ᶠ P : ℝ in atTop, ∀ k l : ℕ, ε * P ≤ k → (k : ℝ) ≤ M * P →
    (heft P k l)⁻¹ ≤ D := by
  obtain ⟨C, hC, h⟩ := inv_heft
  refine ⟨C * M ^ 2 * (1 / ε) ^ 5 * Real.exp (M + 1 / ε), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (Real.exp 1), eventually_ge_atTop (16 / ε)] with P h1 h2 k l h3 h4
  have hP : 0 < P := (Real.exp_pos 1).trans_le h1
  by_cases hw : S03.centralWindow k l
  · have h5 : (16 : ℝ) ≤ k := le_trans (by rwa [div_le_iff₀' hε] at h2) h3
    have hk : (0 : ℝ) < k := by linarith
    have a1 : (k : ℝ) / P ≤ M := (div_le_iff₀ hP).2 h4
    have a2 : P / k ≤ 1 / ε := by rw [div_le_div_iff₀ hk hε]; linarith
    refine (h P k l h1 h5 hw).2.trans ?_
    gcongr
    exact max_le hM a1
  · rw [heft, ite_eq_right fun hy => hw hy.2, inv_zero]; positivity

/-- The smaller side of a loop of a map. -/
def sideOf (k : ℕ) (c : ST1.F (ST4.size k)) (i : ST1.Interface (ST1.representative c).1.val (ST1.representative c).2) : ℝ :=
  min (S03.blueArea (ST1.representative c) i) (1 - S03.blueArea (ST1.representative c) i)

/-- Loops with small side. -/
def lowOf (a : ℝ) (k : ℕ) (c : ST1.F (ST4.size k)) (i : ST1.Interface (ST1.representative c).1.val (ST1.representative c).2) : ℝ≥0∞ :=
  if sideOf k c i < a then 1 else 0

/-- Long loops with small side, with the inverse weight. -/
def hidOf (P ε a : ℝ) (k : ℕ) (c : ST1.F (ST4.size k)) (i : ST1.Interface (ST1.representative c).1.val (ST1.representative c).2) : ℝ≥0∞ :=
  if ε * P ≤ S03.bluePerimeter (ST1.representative c) i ∧ sideOf k c i < a then
    ENNReal.ofReal (heft P (S03.bluePerimeter (ST1.representative c) i) (S03.redPerimeter (ST1.representative c) i))⁻¹ else 0

/-- The smaller side of the central loop. -/
def central (z : PalmSample) : ℝ := side (bareOf z) (markedLoop z).loop

theorem low_central (a : ℝ) (z : PalmSample) : onSample (lift (lowOf a)) z = if central z < a then 1 else 0 := rfl

theorem central_measurable (a : ℝ) : MeasurableSet {z | central z < a} := by
  have h1 := onSample_measurable (lift_borel (lowOf a))
  convert h1 (measurableSet_singleton 1) using 1
  ext z
  simp [low_central]

theorem hid_central {P ε a M D : ℝ} (hD : ∀ k l : ℕ, ε * P ≤ k → (k : ℝ) ≤ M * P → (heft P k l)⁻¹ ≤ D) (z : PalmSample) :
    onSample (lift (hidOf P ε a)) z ≤ longOf P M z + ENNReal.ofReal D * onSample (lift (lowOf a)) z := by
  change (if ε * P ≤ (palmBlue z : ℝ) ∧ central z < a then ENNReal.ofReal (heft P (palmBlue z) (palmRed z))⁻¹ else 0) ≤ _
  rw [low_central]
  split_ifs with h1 h2 h2
  · rcases le_total (palmBlue z : ℝ) (M * P) with h3 | h3
    · rw [mul_one]
      exact (ENNReal.ofReal_le_ofReal (hD _ _ h1.1 h3)).trans le_add_self
    · refine le_trans ?_ le_self_add
      unfold longOf longInv
      by_cases hw : S03.centralWindow (palmBlue z) (palmRed z)
      · exact (ite_eq_left (⟨h3, hw⟩ : M * P ≤ (palmBlue z : ℝ) ∧ S03.centralWindow (palmBlue z) (palmRed z))).ge
      · rw [heft, ite_eq_right fun hy => hw hy.2]; simp
  · exact absurd h1.2 h2
  all_goals exact zero_le

end CriticalFK.P2131
