import CriticalFK.P860Gen
import Mathlib.Probability.Martingale.OptionalStopping

/-!
# P860: the maximal bound for the observable along a finite set of times
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE InteractingSLE.Ito QuantumZipper
open scoped NNReal ENNReal

namespace CriticalFK.P860

variable {nL nR : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {xL : Fin nL → ℝ} {xR : Fin nR → ℝ} {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ}
  {W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}

/-- The observable along the evolution, at the point `z`. -/
def Np (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) (W : ℝ≥0 → Ω → ℝ) (VL : Fin nL → ℝ≥0 → Ω → ℝ) (VR : Fin nR → ℝ≥0 → Ω → ℝ)
    (B : ℝ≥0 → Ω → ℝ) (z : ℂ) (t : ℝ≥0) (ω : Ω) : ℝ := obs ρL ρR (coordProc 4 z W VL VR B t ω, B t ω)

/-- The first value of the observable. -/
def N0 (xL : Fin nL → ℝ) (xR : Fin nR → ℝ) (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) (z : ℂ) : ℝ :=
  obs ρL ρR ((z, fun i => z - (xL i : ℂ), fun i => z - (xR i : ℂ), 0), 0)

theorem N0_pos (z : ℂ) : 0 < N0 xL xR ρL ρR z := Real.exp_pos _

/-- `P` of a set all of whose points are finally in the sets `E j`. -/
theorem measure_le_of_eventually {E : ℕ → Set Ω} {A : Set Ω} {c : ℝ≥0∞} (h : ∀ᵐ ω ∂P, ω ∈ A → ∀ᶠ j in atTop, ω ∈ E j)
    (hE : ∀ j, P (E j) ≤ c) : P A ≤ c := by
  have h1 : P A ≤ P (⋃ n, ⋂ j ≥ n, E j) := by
    refine measure_mono_ae ?_
    filter_upwards [h] with ω hω hA
    obtain ⟨n, hn⟩ := eventually_atTop.1 (hω hA)
    exact mem_iUnion.2 ⟨n, mem_iInter₂.2 fun j hj => hn j hj⟩
  have hmono : Monotone fun n => ⋂ j ≥ n, E j := fun m n hmn =>
    biInter_mono (fun j (hj : n ≤ j) => hmn.trans hj) fun _ _ => le_rfl
  rw [hmono.measure_iUnion] at h1
  exact h1.trans (iSup_le fun n => (measure_mono (iInter₂_subset n le_rfl)).trans (hE n))

/-- **The maximal bound.** -/
theorem max_bound (hE : IsIntegratedSLEEvolution 4 xL xR ρL ρR P 𝓕 W VL VR B ζ) (hζ : ∀ᵐ ω ∂P, ζ ω = ⊤) {z : ℂ}
    (hz : 0 < z.im) {t : ℕ → ℝ≥0} (ht : Monotone t) (n : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    P {ω | ∃ k ≤ n, (∃ v, IsForwardSol (rpath (W · ω)) z (t k) v) ∧ lam ≤ Np ρL ρR W VL VR B z (t k) ω} ≤
      ENNReal.ofReal (N0 xL xR ρL ρR z / lam) := by
  have hP : IsProbabilityMeasure P := hE.1.isProbabilityMeasure'
  obtain ⟨ρ, hst, hle, hmono, hal, hex, hM⟩ := exists_localizing_coordObs hE hz (σ₀ := fun n _ => (n : ℝ≥0))
    (fun n => isStoppingTime_const _ _) (fun ω a b hab => by simpa using hab)
    (fun n => hζ.mono fun ω h => by rw [h]; exact ENNReal.coe_lt_top)
  choose M hMm hMe using fun j => hM j (obs ρL ρR) (contDiffOn_obs ρL ρR)
  -- the integrated generator vanishes
  have hval : ∀ j, ∀ᵐ ω ∂P, ∀ s, M j s ω = Np ρL ρR W VL VR B z (min s (ρ j ω)) ω := by
    intro j
    filter_upwards [hMe j, hal j, hE.2.2.2.2] with ω h1 h2 hp s
    rw [h1 s]
    have h3 : ∀ᵐ r : ℝ, r ∈ Ioc (0 : ℝ) (ρ j ω) → itoGen (obs ρL ρR)
        (coordProc 4 z W VL VR B r.toNNReal ω, B r.toNNReal ω)
        (densityAt z ρL ρR (W · ω) (fun i t => VL i t ω) (fun i t => VR i t ω) r) = 0 := by
      filter_upwards [ae_noCollision hp h2.1] with r hr hr'
      have hr0 : 0 ≤ r := hr'.1.le
      have hrT : r.toNNReal ≤ ρ j ω := Real.toNNReal_le_iff_le_coe.2 hr'.2
      have hmem := mem_obsRegion_coordAt (κ := 4) hp h2.1 hz h2.2 hrT
      have hd : densityAt z ρL ρR (W · ω) (fun i t => VL i t ω) (fun i t => VR i t ω) r = coordDensity ρL ρR
          (fun i => VL i r.toNNReal ω - W r.toNNReal ω) (fun i => VR i r.toNNReal ω - W r.toNNReal ω)
          (coordF 4 ((coordAt 4 z (W · ω) (fun i t => VL i t ω) (fun i t => VR i t ω) (B · ω) r.toNNReal, B r.toNNReal ω) :
            Coord nL nR × ℝ)) := by
        rw [coordF_coordAt, Real.coe_toNNReal _ hr0]; rfl
      rw [hd]
      refine itoGen_obs ρL ρR hmem (fun i => ?_) (fun i => ?_) (hr hr').1 (hr hr').2
      · rw [coordF_coordAt]; rfl
      · rw [coordF_coordAt]; rfl
    rw [integral_eq_zero_of_ae (NNReal.coe_nonneg _) (by exact_mod_cast min_le_right s (ρ j ω)) h3, sub_zero]
    rfl
  -- the first value
  have h0 : ∀ᵐ ω ∂P, Np ρL ρR W VL VR B z 0 ω = N0 xL xR ρL ρR z := by
    filter_upwards [hE.2.2.2.2, hζ] with ω hp hζω
    obtain ⟨w0, l0, r0, -, -, -, -, -, -, -, -, -, we, -⟩ := hp
    replace w0 : W 0 ω = 0 := w0
    replace l0 : ∀ i, VL i 0 ω = xL i := l0
    replace r0 : ∀ i, VR i 0 ω = xR i := r0
    beta_reduce at we
    have hb : B 0 ω = 0 := by
      have := we 0 (by rw [hζω]; exact ENNReal.coe_lt_top)
      simp only [NNReal.coe_zero, intervalIntegral.integral_same, Finset.sum_const_zero, add_zero] at this
      rw [w0, sqrt4] at this
      linarith
    have hf : fwdMap (rpath (W · ω)) ((0 : ℝ≥0) : ℝ) z = z := by
      rw [NNReal.coe_zero, fwdMap_zero_eq_sub _ hz]; simp [rpath, w0]
    have hl : logDerivFwd (rpath (W · ω)) ((0 : ℝ≥0) : ℝ) z = 0 := by
      simp [logDerivFwd]
    unfold Np N0 coordProc coordAt
    rw [hf, hl]
    simp [w0, l0, r0, hb]
  -- the bound for one stopped martingale
  have hbd : ∀ j, P {ω | ∃ k ≤ n, lam ≤ Np ρL ρR W VL VR B z (min (t k) (ρ j ω)) ω} ≤
      ENNReal.ofReal (N0 xL xR ρL ρR z / lam) := by
    intro j
    set f : ℕ → Ω → ℝ := fun k ω => |M j (t k) ω| with hf
    have hsub : Submartingale f (Filtration.mk (fun k => usualAugmentation 𝓕 P (t k))
        (fun a b hab => (usualAugmentation 𝓕 P).mono (ht hab)) fun k => (usualAugmentation 𝓕 P).le _) P := by
      have h1 : Martingale (fun k => M j (t k)) (Filtration.mk (fun k => usualAugmentation 𝓕 P (t k))
          (fun a b hab => (usualAugmentation 𝓕 P).mono (ht hab)) fun k => (usualAugmentation 𝓕 P).le _) P :=
        ⟨fun k => (hMm j).1 (t k), fun a b hab => (hMm j).2 _ _ (ht hab)⟩
      have h2 := h1.submartingale.sup h1.neg.submartingale
      exact h2
    have h1 := MeasureTheory.maximal_ineq hsub (fun k ω => abs_nonneg _) (ε := lam.toNNReal) n
    have hint : ∫ ω, f n ω ∂P = N0 xL xR ρL ρR z := by
      have e1 : ∫ ω, f n ω ∂P = ∫ ω, M j (t n) ω ∂P := integral_congr_ae (by
        filter_upwards [hval j] with ω h
        simp only [hf]
        rw [h]; exact abs_of_pos (Real.exp_pos _))
      have e2 : ∫ ω, M j (t n) ω ∂P = ∫ ω, M j 0 ω ∂P := by
        rw [← integral_condExp ((usualAugmentation 𝓕 P).le 0)]
        exact integral_congr_ae ((hMm j).2 0 (t n) zero_le)
      rw [e1, e2, integral_congr_ae (g := fun _ => N0 xL xR ρL ρR z), integral_const, probReal_univ, one_smul]
      filter_upwards [hval j, h0] with ω h h'
      rw [h, min_eq_left zero_le, h']
    have h2 : (lam.toNNReal : ℝ≥0∞) * P {ω | ∃ k ≤ n, lam ≤ Np ρL ρR W VL VR B z (min (t k) (ρ j ω)) ω} ≤
        ENNReal.ofReal (N0 xL xR ρL ρR z) := by
      refine le_trans ?_ (h1.trans (ENNReal.ofReal_le_ofReal ((setIntegral_le_integral (hsub.integrable n)
        (Eventually.of_forall fun ω => abs_nonneg _)).trans hint.le)))
      refine mul_le_mul' le_rfl ?_
      refine measure_mono_ae ?_
      filter_upwards [hval j] with ω h hω
      obtain ⟨k, hk, hl⟩ := hω
      show ((lam.toNNReal : ℝ≥0) : ℝ) ≤ _
      rw [Real.coe_toNNReal _ hlam.le]
      refine le_trans ?_ (Finset.le_sup' (fun k => f k ω) (Finset.mem_range.2 (Nat.lt_succ_of_le hk)))
      simp only [hf]
      rw [h]; exact hl.trans (le_abs_self _)
    rw [ENNReal.ofReal_div_of_pos hlam, ENNReal.le_div_iff_mul_le (Or.inl (by simpa using hlam)) (Or.inl ENNReal.ofReal_ne_top),
      mul_comm]
    exact h2
  refine measure_le_of_eventually ?_ hbd
  filter_upwards [hex] with ω h hω
  obtain ⟨k, hk, hv, hl⟩ := hω
  obtain ⟨j, hj⟩ := exists_nat_ge (t k)
  filter_upwards [h j (t k) hj hv] with i hi
  exact ⟨k, hk, by rwa [min_eq_left hi]⟩

end CriticalFK.P860
