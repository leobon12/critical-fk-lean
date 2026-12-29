import CriticalFK.P192Intrinsic
import CriticalFK.P181Triple

/-! P192: the placements are moved a little, so that no loop of the finite maps passes
through the point at infinity. -/
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ENNReal Classical
namespace CriticalFK.P192
open ST3 S09

theorem exists_avoiding {x : ℕ → FiniteSample} (H : ∀ n, Source (x n) ≃ₜ ST3.Sphere)
    {ν : Measure ST3.Sphere} (hw : FiniteWeakly (fun n => placedArea (x n) (H n)) ν)
    (hs : ∀ U : Set ST3.Sphere, IsOpen U → U.Nonempty → 0 < ν U) :
    ∃ A : ℕ → ST3.Sphere ≃ₜ ST3.Sphere,
      (∀ ε > 0, ∀ᶠ n in atTop, ∀ z, dist (A n z) z < ε) ∧
      ∀ᶠ n in atTop, ∀ i, (OnePoint.infty : ST3.Sphere) ∉ A n '' (H n '' srcTrace (x n) i) := by
  let S : ℕ → Set ST3.Sphere := fun n => (⋃ i, H n '' srcTrace (x n) i)ᶜ
  have hS0 (n) : placedArea (x n) (H n) (S n)ᶜ = 0 := by
    rw [compl_compl]
    exact measure_iUnion_null fun i => placed_trace_null _ _ i
  have hSne (n) : (S n).Nonempty := by
    by_contra h
    have hp := placedArea_prob (x n) (H n)
    have := hS0 n
    rw [not_nonempty_iff_eq_empty.1 h, compl_empty, measure_univ] at this
    exact one_ne_zero this
  have hd : ∀ ε > 0, ∀ᶠ n in atTop, ∃ z ∈ S n, dist OnePoint.infty z < ε := by
    intro ε hε
    have h1 := hs (ball OnePoint.infty ε) isOpen_ball ⟨_, mem_ball_self hε⟩
    have h2 := eventually_lt_of_lt_liminf (h1.trans_le (P190.open_le_liminf hw isOpen_ball))
    filter_upwards [h2] with n hn
    by_contra hc
    push Not at hc
    refine hn.ne' (measure_mono_null (fun z hz => ?_) (hS0 n))
    exact fun hzS => absurd (mem_ball'.1 hz) (not_lt.2 (hc z hzS))
  have hch (n) : ∃ z ∈ S n, dist OnePoint.infty z < infDist OnePoint.infty (S n) + 1 / ((n : ℝ) + 1) :=
    (infDist_lt_iff (hSne n)).1 (lt_add_of_pos_right _ (by positivity))
  choose p hpS hpd using hch
  have hp : Tendsto p atTop (𝓝 OnePoint.infty) := by
    rw [Metric.tendsto_atTop']
    intro ε hε
    have h1 := hd (ε / 2) (by positivity)
    have h2 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const
      (show (0 : ℝ) < ε / 2 by positivity)
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h1.and h2)
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨⟨z, hz, hzd⟩, h3⟩ := hN n hn.le
    have h4 := infDist_le_dist_of_mem (x := (OnePoint.infty : ST3.Sphere)) hz
    rw [dist_comm]
    linarith [hpd n]
  let q : Fin 3 → ST3.Sphere := ![OnePoint.infty, OnePoint.some 0, OnePoint.some 1]
  have hq : Function.Injective q := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [q]
  obtain ⟨A, -, hA1, hA2⟩ := P181.TripleAdjustment_of
    (fun n => ![p n, OnePoint.some 0, OnePoint.some 1]) q hq (by
      intro i
      fin_cases i
      · exact hp
      · exact tendsto_const_nhds
      · exact tendsto_const_nhds)
  refine ⟨A, fun ε hε => ?_, ?_⟩
  · obtain ⟨N, hN⟩ := hA1 ε hε
    exact eventually_atTop.2 ⟨N, fun n hn z => hN n hn z⟩
  · filter_upwards [hA2] with n hn i
    have h0 : A n (p n) = OnePoint.infty := hn 0
    rintro ⟨z, hz, hzi⟩
    have : z = p n := (A n).injective (hzi.trans h0.symm)
    exact hpS n (mem_iUnion.2 ⟨i, this ▸ hz⟩)

/-- Weak convergence is not changed by maps which tend to the identity. -/
theorem weak_perturb {μ : ℕ → Measure ST3.Sphere} (hμ : ∀ n, IsProbabilityMeasure (μ n))
    {ν : Measure ST3.Sphere} (hw : FiniteWeakly μ ν) (A : ℕ → ST3.Sphere ≃ₜ ST3.Sphere)
    (hA : ∀ ε > 0, ∀ᶠ n in atTop, ∀ z, dist (A n z) z < ε) :
    FiniteWeakly (fun n => (μ n).map (A n)) ν := by
  refine ⟨fun n => inferInstance, hw.2.1, fun f hf hb => ?_⟩
  have hu : UniformContinuous f := CompactSpace.uniformContinuous_of_continuous hf
  have hfi (n) : Integrable f (μ n) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have hfi' (n) : Integrable (fun z => f (A n z)) (μ n) :=
    (hf.comp (A n).continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hz : Tendsto (fun n => ∫ z, f z ∂(μ n).map (A n) - ∫ z, f z ∂μ n) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuous_iff.1 hu (ε / 2) (by positivity)
    filter_upwards [hA δ hδ] with n hn
    rw [integral_map (A n).continuous.aemeasurable hf.aestronglyMeasurable,
      ← integral_sub (hfi' n) (hfi n), dist_zero_right]
    refine lt_of_le_of_lt (norm_integral_le_of_norm_le_const (C := ε / 2)
      (ae_of_all _ fun z => (hd (hn z)).le)) ?_
    rw [probReal_univ, mul_one]
    linarith
  simpa using hz.add (hw.2.2 f hf hb)

def moveTour (A : ST3.Sphere ≃ₜ ST3.Sphere) (η : ParametrizedLoop) : ParametrizedLoop :=
  (⟨A, A.continuous⟩ : C(ST3.Sphere, ST3.Sphere)).comp η

theorem move_dist {A : ST3.Sphere ≃ₜ ST3.Sphere} {ε : ℝ} (hε : 0 < ε) (hA : ∀ z, dist (A z) z < ε)
    (η : ParametrizedLoop) : dLoop (loopOf (moveTour A η)) (loopOf η) ≤ ε := by
  rw [dLoop_loopOf]
  refine (P12.frechet_le_dist _ _).trans ?_
  exact (ContinuousMap.dist_le hε.le).2 fun t => (hA _).le

theorem move_trace (A : ST3.Sphere ≃ₜ ST3.Sphere) (η : ParametrizedLoop) :
    (loopOf (moveTour A η)).trace = A '' range η := by
  rw [trace_loopOf]
  exact range_comp A η

theorem move_simple (A : ST3.Sphere ≃ₜ ST3.Sphere) {η : ParametrizedLoop}
    (h : Function.Injective η) : (loopOf (moveTour A η)).IsSimple :=
  ⟨_, rfl, A.injective.comp h⟩

theorem placed_trans (x : FiniteSample) (H : Source x ≃ₜ ST3.Sphere)
    (A : ST3.Sphere ≃ₜ ST3.Sphere) : placedArea x (H.trans A) = (placedArea x H).map A :=
  (Measure.map_map A.continuous.measurable H.continuous.measurable).symm

#print axioms exists_avoiding
end CriticalFK.P192
