import CriticalFK.P06BallotCore
import QuantumZipper.Proofs.Probability.CameronMartin

/-! The endpoint change of law, including the initial Gaussian coordinate. -/

noncomputable section
open MeasureTheory ProbabilityTheory PositiveQMetric Set
open scoped RealInnerProductSpace

namespace CriticalFK.P06
open SubcriticalLimit.Mx

section Tilt

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}

theorem measurableSet_ballotEvent {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (n : ℕ) (y j : ℝ) :
    MeasurableSet (ballotEvent X n y j) := by
  unfold ballotEvent
  refine (hX n measurableSet_Icc).inter ?_
  exact (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ : 1 ≤ i =>
    MeasurableSet.iInter fun _ : i < n =>
      measurableSet_le (measurable_const (a := -y)) (hX i)).congr
        (by ext ω; simp only [mem_iInter]; rfl)

theorem inner_semicircleVector {s : ℕ → WhiteNoiseIndex d}
    {f : WhiteNoiseIndex d} {n : ℕ} (hs : IsWalk s n)
    (hf : ∀ i ≤ n, ⟪s i, f⟫ = 0) {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) :
    ⟪semicircleVector s f i, semicircleVector s f j⟫ =
      2 * (min i j : ℕ) + ‖f‖ ^ 2 := by
  have hfi : ⟪f, s j⟫ = 0 := by rw [real_inner_comm, hf j hj]
  simp only [semicircleVector, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, hf i hi, hfi, hs i hi j hj,
    real_inner_self_eq_norm_sq, mul_zero, zero_mul, add_zero, zero_add]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

theorem noise_tilt_map (hW : IsWhiteNoise P W) (v : WhiteNoiseIndex d) :
    (P.withDensity (fun ω => ENNReal.ofReal
      (Real.exp (W v ω - ‖v‖ ^ 2 / 2)))).map (fun ω u => W u ω) =
      P.map (fun ω u => W u ω + ⟪u, v⟫) := by
  classical
  have h := QuantumZipper.CameronMartin.map_tiltMeasure_path
    hW.isGaussianProcess hW.measurable hW.integral_eq_zero (Finsupp.single v 1)
  simpa [QuantumZipper.CameronMartin.tiltMeasure,
    QuantumZipper.CameronMartin.tiltDensity, QuantumZipper.CameronMartin.comb,
    QuantumZipper.CameronMartin.covNorm, QuantumZipper.CameronMartin.covShift,
    QuantumZipper.CameronMartin.covK, hW.cov_eq,
    real_inner_self_eq_norm_sq, ENNReal.ofReal] using h

theorem isProbabilityMeasure_endpointTilt (hW : IsWhiteNoise P W)
    (s : ℕ → WhiteNoiseIndex d) (f : WhiteNoiseIndex d) (n : ℕ) :
    IsProbabilityMeasure (endpointTilt P W s f n) := by
  have := hW.isProbabilityMeasure
  have h := congrArg (fun μ : Measure (WhiteNoiseIndex d → ℝ) => μ univ)
    (noise_tilt_map hW (semicircleVector s f n))
  rw [Measure.map_apply (measurable_pi_iff.2 hW.measurable) MeasurableSet.univ,
    Measure.map_apply (measurable_pi_iff.2 fun u => (hW.measurable u).add_const _)
      MeasurableSet.univ] at h
  exact ⟨by simpa [endpointTilt] using h⟩

theorem endpoint_tilt_ballot_eq (hW : IsWhiteNoise P W)
    (s : ℕ → WhiteNoiseIndex d) (f : WhiteNoiseIndex d)
    (n : ℕ) (hs : IsWalk s n) (hf : ∀ i ≤ n, ⟪s i, f⟫ = 0) (y j : ℝ) :
    (endpointTilt P W s f n)
      (ballotEvent (fun i ω => 2 * (i : ℝ) - W (semicircleVector s f i) ω) n y j) =
    P (ballotEvent (fun i ω =>
      -(Real.sqrt 2 * W (s i) ω) - W f ω - ‖f‖ ^ 2) n y j) := by
  let E : Set (WhiteNoiseIndex d → ℝ) :=
    ballotEvent (fun i z => 2 * (i : ℝ) - z (semicircleVector s f i)) n y j
  have hE : MeasurableSet E := measurableSet_ballotEvent
    (fun i => measurable_const.sub (measurable_pi_apply _)) n y j
  have hmap := congrArg (fun μ : Measure (WhiteNoiseIndex d → ℝ) => μ E)
    (noise_tilt_map hW (semicircleVector s f n))
  rw [Measure.map_apply (measurable_pi_iff.2 hW.measurable) hE,
    Measure.map_apply (measurable_pi_iff.2 fun u => (hW.measurable u).add_const _) hE] at hmap
  change (endpointTilt P W s f n) _ = _ at hmap
  refine hmap.trans ?_
  apply measure_congr
  filter_upwards [ae_all_iff.2 fun i => hW.add_ae (Real.sqrt 2 • s i) f,
    ae_all_iff.2 fun i => hW.smul_ae (Real.sqrt 2) (s i)] with ω hadd hsmul
  have hcoord : ∀ i ≤ n,
      2 * (i : ℝ) - (W (semicircleVector s f i) ω +
        ⟪semicircleVector s f i, semicircleVector s f n⟫) =
      -(Real.sqrt 2 * W (s i) ω) - W f ω - ‖f‖ ^ 2 := by
    intro i hi
    rw [inner_semicircleVector hs hf hi le_rfl, min_eq_left hi]
    simp only [semicircleVector, hadd, hsmul]
    ring
  apply propext
  change (2 * (n : ℝ) - (W (semicircleVector s f n) ω +
      ⟪semicircleVector s f n, semicircleVector s f n⟫) ∈ Icc (-y + j) (-y + j + 1) ∧
    ∀ i : ℕ, 1 ≤ i → i < n → -y ≤ 2 * (i : ℝ) -
      (W (semicircleVector s f i) ω + ⟪semicircleVector s f i, semicircleVector s f n⟫)) ↔ _
  rw [hcoord n le_rfl]
  apply and_congr_right
  intro _
  constructor <;> intro h i hi hin
  · simpa only [hcoord i hin.le] using h i hi hin
  · rw [hcoord i hin.le]
    exact h i hi hin

end Tilt

/-- U4.2-ballot: the uniform discrete estimate under the endpoint tilt. -/
theorem endpoint_tilted_ballot (B : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
      (P : Measure Ω) (W : WhiteNoiseIndex d → Ω → ℝ),
      IsWhiteNoise P W → ∀ (s : ℕ → WhiteNoiseIndex d) (f : WhiteNoiseIndex d),
      ‖f‖ ≤ B → ∀ (n : ℕ), 1 ≤ n → SubcriticalLimit.Mx.IsWalk s n →
      (∀ i ≤ n, ⟪s i, f⟫ = 0) → ∀ y : ℝ, 0 ≤ y → ∀ j : ℝ,
      (endpointTilt P W s f n)
        (ballotEvent (fun i ω => 2 * (i : ℝ) - W (semicircleVector s f i) ω) n y j)
        ≤ ENNReal.ofReal
          (C * (1 + y + |j| + Real.log (2 + (n : ℝ))) ^ 3 /
            ((n : ℝ) * Real.sqrt n)) := by
  refine ⟨1920 * (B ^ 2 + 2 * B + 3) ^ 3 + 4, by positivity, ?_⟩
  intro d Ω _ P W hW s f hf n hn hs horth y hy j
  have := hW.isProbabilityMeasure
  rw [endpoint_tilt_ballot_eq hW s f n hs horth y j,
    ← ENNReal.ofReal_toReal (measure_ne_top P _)]
  exact ENNReal.ofReal_le_ofReal (corrected_ballot hW hB s f hf n hn hs y hy j)

end CriticalFK.P06
