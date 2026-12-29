import CriticalFK.P443Cont
import CriticalFK.P443Walk

/-! P443: from the blended paths to the bridges. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal Classical
namespace CriticalFK.P443
open CriticalFK.P33

lemma oscillation_mono {ε δ δ' : ℝ} (h : δ' ≤ δ) (z : ℝ × ℝ) :
    {p : S12.SidePath | S12.bridgeEndOscillation ε δ' z p} ⊆
      {p | S12.bridgeEndOscillation ε δ z p} := by
  rintro p (⟨u, h1, h2⟩ | ⟨u, h1, h2, h3⟩)
  · exact Or.inl ⟨u, h1.trans h, h2⟩
  · exact Or.inr ⟨u, by linarith, h2, h3⟩

theorem bridge_probability {w : ℤ → ℝ} (h : LogTail w) {P t : ℕ → ℝ} {z : ℕ → S12.IntegerEndpoint}
    {T : ℝ} {Z : ℝ × ℝ} (h1 : ∀ n, 1 < P n) (hP : Tendsto P atTop atTop) (hT : 0 < T)
    (ht : Tendsto t atTop (𝓝 T))
    (hz : Tendsto (fun n => S12.scaledEndpoint (P n) (z n)) atTop (𝓝 Z)) :
    ∀ᶠ n in atTop, IsProbabilityMeasure (pathBridge w (P n) (t n) (z n)) := by
  obtain ⟨δ, P₀, _, _, H⟩ := bridge_end_oscillation h (a := T / 2) (A := 2 * T) (by positivity)
    (by linarith) one_pos one_pos (isCompact_closedBall Z 1)
  filter_upwards [hP.eventually (eventually_ge_atTop P₀),
    ht.eventually (lt_mem_nhds (half_lt_self hT)),
    ht.eventually (gt_mem_nhds (show T < 2 * T by linarith)),
    hz.eventually (Metric.closedBall_mem_nhds Z one_pos)] with n a1 a2 a3 a4
  exact (H (P n) a1 (h1 n) (t n) ⟨a2.le, a3.le⟩ (z n) a4).1

/-- Convergence of the means of a bounded Lipschitz function. -/
theorem lipschitz_limit {w : ℤ → ℝ} (h : LogTail w)
    {P t : ℕ → ℝ} {z : ℕ → S12.IntegerEndpoint} {T : ℝ≥0} {Z : ℝ × ℝ}
    (h1 : ∀ n, 1 < P n) (hP : Tendsto P atTop atTop) (hT : 0 < T)
    (ht : Tendsto t atTop (𝓝 (T + T : ℝ≥0)))
    (hz : Tendsto (fun n => S12.scaledEndpoint (P n) (z n)) atTop (𝓝 Z))
    (hd : Tendsto (fun n => duration (P n) (S12.stepCount (P n) (t n))) atTop (𝓝 (T + T : ℝ≥0)))
    {F : S08.VectorPath → ℝ} {K : ℝ≥0} (hK : LipschitzWith K F) {M : ℝ} (hM : ∀ p, |F p| ≤ M)
    (hB : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → Tendsto (fun n => ∫ p, F (blend (ramp δ) 1
        (P162.pairVector (S12.scaledEndpoint (P n) (z n))) p) ∂pathBridge w (P n) (t n) (z n)) atTop
      (𝓝 (∫ p, F (blend (ramp δ) 1 (P162.pairVector Z) p) ∂P442.bridgeLaw T Z))) :
    Tendsto (fun n => ∫ p, F p ∂pathBridge w (P n) (t n) (z n)) atTop
      (𝓝 (∫ p, F p ∂P442.bridgeLaw T Z)) := by
  have hτ : (0 : ℝ) < (T + T : ℝ≥0) := NNReal.coe_pos.2 (by positivity)
  set τ : ℝ := ((T + T : ℝ≥0) : ℝ)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM (GMCTilings.stepPath 1 fun _ => 0))
  have hK0 : (0 : ℝ) ≤ K := NNReal.coe_nonneg K
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  -- the constants
  set κ : ℝ := ε / 8 with hκ
  have hκ0 : 0 < κ := by positivity
  set ε₁ : ℝ := κ / (2 * (K + 1)) with hε₁
  have hε₁0 : 0 < ε₁ := by positivity
  set η : ℝ := κ / (2 * (M + 1)) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < κ / (K + 1) by positivity)
    (show (2⁻¹ : ℝ) < 1 by norm_num)
  have b1 : (K : ℝ) * (2 * ε₁ + 2⁻¹ ^ N) ≤ 2 * κ := by
    calc (K : ℝ) * (2 * ε₁ + 2⁻¹ ^ N) ≤ (K + 1) * (2 * ε₁ + κ / (K + 1)) := by
          gcongr; linarith
      _ = 2 * κ := by rw [hε₁]; field_simp; ring
  have b2 : 2 * M * η ≤ κ := by
    calc 2 * M * η ≤ 2 * (M + 1) * η := by gcongr; linarith
      _ = κ := by rw [hη]; field_simp
  obtain ⟨δ₀, P₀, hδ₀, hδ₂, H⟩ := bridge_end_oscillation h (a := τ / 2) (A := 2 * τ) (by positivity)
    (by linarith) hε₁0 hη0 (isCompact_closedBall Z 1)
  have hseq : Tendsto (fun k : ℕ => δ₀ / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    ((tendsto_const_div_atTop_nhds_zero_nat δ₀).comp (tendsto_add_atTop_nat 1)).congr fun k => by
      simp
  obtain ⟨k, hk⟩ := ((Metric.tendsto_nhds.1 (blend_to_bridge hT Z hK.continuous hM
    (fun k => by positivity) hseq)) κ hκ0).exists
  set δ : ℝ := δ₀ / ((k : ℝ) + 1)
  have hδ : 0 < δ := by positivity
  have hδδ : δ ≤ δ₀ := div_le_self hδ₀.le (by linarith [Nat.cast_nonneg (α := ℝ) k])
  obtain ⟨c, P₁, hc, G⟩ := joint_mass_ge h (a := τ / 2) (A := 2 * τ) (by positivity)
    (by linarith) (isCompact_closedBall Z 1)
  have hτ2 : τ < 2 * τ := by linarith
  filter_upwards [(Metric.tendsto_nhds.1 (hB δ hδ (by linarith))) κ hκ0,
    hP.eventually (eventually_ge_atTop P₀), hP.eventually (eventually_ge_atTop P₁),
    ht.eventually (lt_mem_nhds (half_lt_self hτ)), ht.eventually (gt_mem_nhds hτ2),
    hd.eventually (lt_mem_nhds (half_lt_self hτ)), hd.eventually (gt_mem_nhds hτ2),
    hz.eventually (Metric.closedBall_mem_nhds Z one_pos)] with n c1 c2 c3 c4 c5 c6 c7 c8
  have hP0 : 0 < P n := by linarith [h1 n]
  obtain ⟨hprob, hosc⟩ := H (P n) c2 (h1 n) (t n) ⟨c4.le, c5.le⟩ (z n) c8
  have hN0 : 0 < S12.stepCount (P n) (t n) := by
    rcases Nat.eq_zero_or_pos (S12.stepCount (P n) (t n)) with h00 | h00
    · exfalso
      rw [h00] at c6
      simp only [duration, Nat.cast_zero, zero_div] at c6
      linarith
    · exact h00
  have hmass : 0 < endMass w (S12.stepCount (P n) (t n)) (z n) :=
    (show 0 < c / P n ^ 2 by positivity).trans_le (G (P n) c3 (h1 n) _ ⟨c6.le, c7.le⟩ (z n) c8)
  have key := walk_end h hδ hε₁0 hη0.le hN0 hmass
    ((measure_mono (oscillation_mono hδδ _)).trans hosc.le) hK hM N
  rw [Real.dist_eq] at c1 hk ⊢
  rw [abs_lt] at c1 hk ⊢
  have key' := abs_le.1 key
  constructor <;> linarith [key'.1, key'.2, c1.1, c1.2, hk.1, hk.2]

/-- From bounded Lipschitz functions to all bounded continuous functions. -/
theorem weak_of_lipschitz {μ : ℕ → Measure S12.SidePath} {ν : Measure S12.SidePath}
    [hν : IsProbabilityMeasure ν] (hμ : ∀ᶠ n in atTop, IsProbabilityMeasure (μ n))
    (H : ∀ (F : S12.SidePath → ℝ) (K : ℝ≥0) (M : ℝ), LipschitzWith K F → (∀ p, |F p| ≤ M) →
      Tendsto (fun n => ∫ p, F p ∂μ n) atTop (𝓝 (∫ p, F p ∂ν))) : S12.WeakLimit μ ν := by
  let m : ℕ → ProbabilityMeasure S12.SidePath := fun n =>
    if h : IsProbabilityMeasure (μ n) then ⟨μ n, h⟩ else ⟨ν, hν⟩
  have hm : ∀ᶠ n in atTop, (m n : Measure S12.SidePath) = μ n := by
    filter_upwards [hμ] with n hn
    exact congrArg (fun q : ProbabilityMeasure S12.SidePath => (q : Measure S12.SidePath))
      (show m n = ⟨μ n, hn⟩ from dite_eq_left hn)
  have hw : Tendsto m atTop (𝓝 ⟨ν, hν⟩) := by
    refine tendsto_iff_forall_lipschitz_integral_tendsto.2 fun F ⟨C, hC⟩ ⟨K, hK⟩ => ?_
    let p₀ : S12.SidePath := GMCTilings.stepPath 1 fun _ => 0
    have hb : ∀ p, |F p| ≤ |F p₀| + C := fun p => by
      have a1 := hC p p₀
      rw [Real.dist_eq] at a1
      have a2 := abs_add_le (F p - F p₀) (F p₀)
      rw [sub_add_cancel] at a2
      linarith
    refine (H F K _ hK hb).congr' ?_
    filter_upwards [hm] with n hn
    rw [hn]
  intro f hf hbd
  obtain ⟨C, hC⟩ := hbd.exists_norm_le
  let f' : BoundedContinuousFunction S12.SidePath ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup f hf C fun p => hC _ (mem_range_self p)
  refine ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hw) f').congr' ?_
  filter_upwards [hm] with n hn
  rw [hn]; rfl

end CriticalFK.P443
