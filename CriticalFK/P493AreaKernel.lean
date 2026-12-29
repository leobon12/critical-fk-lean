import CriticalFK.P493Perimeter
import CriticalFK.P493Kernels

/-! Conditional sampling of the open child's area, with errors tending to zero. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical unitInterval
namespace CriticalFK.P493
open S48

/-- Choose a coupling at every index, with all positive error tolerances vanishing. -/
theorem choose_approximations {E F : Type} [MeasurableSpace E]
    [StandardBorelSpace E] [MeasurableSpace F]
    (μ : ℕ → Measure E) (ν : Measure F) [∀ n, IsProbabilityMeasure (μ n)]
    [IsProbabilityMeasure ν] (p : ℝ → E → F → Prop)
    (hm : ∀ ε δ x y, ε ≤ δ → p ε x y → p δ x y)
    (h : ∀ ε > 0, ∀ᶠ n in atTop, P191.CoupledUpTo ε (μ n) ν (p ε)) :
    ∃ Q : ℕ → Measure (E × F), (∀ n, IsProbabilityMeasure (Q n)) ∧
      (∀ n, (Q n).map Prod.fst = μ n) ∧ (∀ n, (Q n).map Prod.snd = ν) ∧
      ∀ ε > 0, Tendsto (fun n => Q n {z | ¬ p ε z.1 z.2}) atTop (𝓝 0) := by
  let e : ℕ → ℝ := fun j => 1 / (j + 1)
  have he (j : ℕ) : 0 < e j := by dsimp [e]; positivity
  choose K hK using fun j => eventually_atTop.1 (h (e j) (he j))
  let r (n : ℕ) := Nat.findGreatest (fun j => K j ≤ n) n
  have hr : Tendsto r atTop atTop := tendsto_atTop.2 fun j => by
    filter_upwards [eventually_ge_atTop (max j (K j))] with n hn
    exact Nat.le_findGreatest ((le_max_left _ _).trans hn) ((le_max_right _ _).trans hn)
  have hQ (n : ℕ) : ∃ Q : Measure (E × F), IsProbabilityMeasure Q ∧
      Q.map Prod.fst = μ n ∧ Q.map Prod.snd = ν ∧
      (K (r n) ≤ n → Q {z | ¬ p (e (r n)) z.1 z.2} ≤ ENNReal.ofReal (e (r n))) := by
    by_cases hn : K (r n) ≤ n
    · obtain ⟨Q, h1, h2, h3, h4⟩ := hK (r n) n hn
      exact ⟨Q, h1, h2, h3, fun _ => h4⟩
    · refine ⟨(μ n).prod ν, inferInstance, ?_, ?_, fun hh => (hn hh).elim⟩
      · simp
      · simp
  choose Q hQ1 hQ2 hQ3 hQ4 using hQ
  refine ⟨Q, hQ1, hQ2, hQ3, fun ε hε => ?_⟩
  have hlim : Tendsto (fun n => e (r n)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hr)
  have hlim' : Tendsto (fun n => ENNReal.ofReal (e (r n))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0 |>.comp hlim)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim'
    (Eventually.of_forall fun _ => bot_le)
  filter_upwards [hr.eventually_ge_atTop 1, hlim.eventually_lt_const hε] with n hn hεn
  have hKn : K (r n) ≤ n := Nat.findGreatest_of_ne_zero (P := fun j => K j ≤ n) (n := n) rfl (by show r n ≠ 0; omega)
  have hsub : {z : E × F | ¬ p ε z.1 z.2} ⊆ {z | ¬ p (e (r n)) z.1 z.2} :=
    fun z hz hp => hz (hm _ _ _ _ hεn.le hp)
  exact (measure_mono hsub).trans (hQ4 n hKn)

variable {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]

theorem area_couplings (hD : DiskTheorem) {T : TreeSpace Ω} (hT : IsDiskTree T) :
    ∃ Q : ℕ → Measure (FDisk × Ω), (∀ p, IsProbabilityMeasure (Q p)) ∧
      (∀ p, (Q p).map Prod.fst = finiteLaw p) ∧
      (∀ p, (Q p).map Prod.snd = T.law) ∧
      ∀ ε > 0, Tendsto (fun p => Q p {z |
        ε ≤ |finiteArea z.1 - (T.disk z.2).totalArea|}) atTop (𝓝 0) := by
  haveI := hT.1
  have hh : ∀ ε > 0, ∀ᶠ p in atTop, P191.CoupledUpTo ε (finiteLaw p) T.law
      (fun x ω => |finiteArea x - (T.disk ω).totalArea| < ε) := by
    intro ε hε
    filter_upwards [hD Ω T hT 0 ε hε] with p hp
    obtain ⟨Q, h1, h2, h3, h4⟩ := hp
    refine ⟨Q, h1, h2, h3, (measure_mono ?_).trans h4⟩
    rintro z hz ⟨F, -, -, hF⟩
    exact hz (treeNear_area hF)
  obtain ⟨Q, h1, h2, h3, h4⟩ := choose_approximations finiteLaw T.law
    (fun ε x ω => |finiteArea x - (T.disk ω).totalArea| < ε)
    (fun _ _ _ _ h h' => h'.trans_le h) hh
  exact ⟨Q, h1, h2, h3, fun ε hε => by simpa only [not_lt] using h4 ε hε⟩

theorem measurable_finiteArea : Measurable finiteArea := by
  have h : Measurable (fun D : S08.Filling =>
      (S03.diskVolume D.2 : ℝ) * areaUnit D.1) := measurable_of_countable _
  exact h.comp measurable_fst

/-- One independent uniform is enough; the parent outside data can remain fixed. -/
theorem area_sampler (hD : DiskTheorem) {T : TreeSpace Ω} (hT : IsDiskTree T) :
    ∃ H : ℕ → Ω → I → FDisk, (∀ p, Measurable (Function.uncurry (H p))) ∧
      (∀ p, (T.law.prod (volume : Measure I)).map (Function.uncurry (H p)) = finiteLaw p) ∧
      ∀ ε > 0, Tendsto (fun p => (T.law.prod (volume : Measure I)) {z |
        ε ≤ |finiteArea (H p z.1 z.2) - (T.disk z.1).totalArea|}) atTop (𝓝 0) := by
  obtain ⟨Q, hQ, h1, h2, h3⟩ := area_couplings hD hT
  letI (p : ℕ) := hQ p
  choose H hm hH using fun p => P191.noise (Q := Q p)
  have hh (p : ℕ) : (T.law.prod (volume : Measure I)).map
      (fun z => (H p z.1 z.2, z.1)) = Q p := by simpa only [h2 p] using hH p
  refine ⟨H, hm, fun p => ?_, fun ε hε => ?_⟩
  · have hp := congrArg (Measure.map (Prod.fst : FDisk × Ω → FDisk)) (hh p)
    rw [Measure.map_map measurable_fst ((show Measurable (fun z : Ω × I => (H p z.1 z.2, z.1)) from (hm p).prodMk measurable_fst)), h1 p] at hp
    exact hp
  · convert h3 ε hε using 1
    congr 1
    funext p
    rw [← hh p, Measure.map_apply ((show Measurable (fun z : Ω × I => (H p z.1 z.2, z.1)) from (hm p).prodMk measurable_fst))]
    · rfl
    · exact measurableSet_le measurable_const
        ((measurable_finiteArea.comp measurable_fst).sub
          (measurable_totalArea.comp (hT.2.1.comp measurable_snd))).abs

#print axioms area_sampler
end CriticalFK.P493
