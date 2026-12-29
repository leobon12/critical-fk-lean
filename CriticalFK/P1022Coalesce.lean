import CriticalFK.P803

/-! Localized coalescence retains the original fair-walk laws. STAR is
only used pointwise on the success event; no conditioning or restart at
a time chosen by the other chain occurs. -/
noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P1022
open X6

theorem fairSteps_offset {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {w : ℕ → Ω → ℤ} (hw : FairSteps P w) {a : Ω → ℤ} (ha : Measurable a) :
    FairSteps P (fun j ω => w j ω + a ω) := by
  refine ⟨fun j => (hw.1 j).add ha, ?_, ?_⟩
  · filter_upwards [hw.2.1] with ω hω j
    rcases hω j with h | h <;> [left; right] <;> omega
  · intro n s
    convert hw.2.2 n s using 1
    congr 1
    ext ω
    simp only [mem_setOf_eq]
    congr! 1
    omega

theorem fairSteps_comp {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} {μ : Measure Ξ} {f : Ω → Ξ} (hf : Measurable f)
    (hlaw : P.map f = μ) {w : ℕ → Ξ → ℤ} (hw : FairSteps μ w) :
    FairSteps P (fun j ω => w j (f ω)) := by
  refine ⟨fun j => (hw.1 j).comp hf, ?_, ?_⟩
  · rw [← hlaw] at hw
    exact ae_of_ae_map hf.aemeasurable hw.2.1
  · intro n s
    have hm : MeasurableSet {ω | ∀ i : Fin n,
        w (i + 1) ω = w i ω + (if s i then 1 else -1)} := by
      simp only [ofPred_forall]
      exact MeasurableSet.iInter fun i => measurableSet_eq_fun (hw.1 _)
        ((hw.1 _).add measurable_const)
    rw [← hw.2.2 n s, ← hlaw, Measure.map_apply hf hm]
    rfl

theorem coalesce_localized_offsets (M : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω),
    ∀ (Q W : ℕ → Ω → Set ℂ) (q w : ℕ → Ω → ℤ),
    FairSteps P q → FairSteps P w →
    ∃ N : Set Ω, MeasurableSet N ∧ P N ≤ ENNReal.ofReal ε ∧
      ∀ᵐ ω ∂P, ∀ a b : ℤ,
      (∀ k, Q (k + 1) ω ⊂ Q k ω) →
      (∀ j, W (j + 1) ω ⊂ W j ω) →
      (∀ j k, W j ω ⊆ Q k ω → w j ω + b ≠ q k ω + a → W j ω ⊆ Q (k + 1) ω) →
      (∀ j k, Q k ω ⊆ W j ω → q k ω + a ≠ w j ω + b → Q k ω ⊆ W (j + 1) ω) →
      (∃ j ≤ M, W j ω ⊆ Q 0 ω) →
      (∃ k ≤ M, Q k ω ⊆ W 0 ω) →
      ω ∉ N → ∃ j ≤ m, ∃ k ≤ m, W j ω = Q k ω := by
  obtain ⟨L, hL⟩ := P803.exists_length (2 * M) hε
  let G := 2 * M
  let B := G * (L + 1) + 1
  refine ⟨G + G * (L + 1), ?_⟩
  intro Ω _ P Q W q w hq hw
  refine ⟨⋃ v ∈ Finset.range B, ⋃ p ∈ Finset.range G,
    {ω | ∀ i < L + 1, w (v + (p + 1) + i) ω = w (v + i) ω}, ?_, ?_, ?_⟩
  · refine Finset.measurableSet_biUnion _ fun v _ =>
      Finset.measurableSet_biUnion _ fun p _ => ?_
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      measurableSet_eq_fun (hw.1 _) (hw.1 _)
  · calc
      _ ≤ ∑ v ∈ Finset.range B, ∑ p ∈ Finset.range G, (1 / 2 : ℝ≥0∞) ^ L :=
        (measure_biUnion_finset_le _ _).trans <| Finset.sum_le_sum fun v _ =>
          (measure_biUnion_finset_le _ _).trans <| Finset.sum_le_sum fun p _ =>
            P803.prob_periodic hw v (p + 1) L p.succ_pos
      _ = ENNReal.ofReal ((B : ℝ) * (G * (1 / 2) ^ L)) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast,
          ENNReal.ofReal_natCast, ENNReal.ofReal_div_of_pos (by norm_num)]
        simp
      _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal hL
  · filter_upwards [hq.2.1, hw.2.1] with ω hq hw a b hQ hW hWQ hQW
    rintro ⟨j0, hj, h1⟩ ⟨k0, hk, h2⟩ hN
    simp only [mem_iUnion, Finset.mem_range, mem_setOf_eq, not_exists] at hN
    have hq' : ∀ j, q (j + 1) ω + a = q j ω + a + 1 ∨
        q (j + 1) ω + a = q j ω + a - 1 := by
      intro j; rcases hq j with h | h <;> [left; right] <;> omega
    have hw' : ∀ j, w (j + 1) ω + b = w j ω + b + 1 ∨
        w (j + 1) ω + b = w j ω + b - 1 := by
      intro j; rcases hw j with h | h <;> [left; right] <;> omega
    have hN' : ∀ v < B, ∀ p < G, ¬ ∀ i < L + 1,
        w (v + (p + 1) + i) ω + b = w (v + i) ω + b := by
      simpa only [add_left_inj] using hN
    have h3 := P803.steps hW hw' hWQ h1 k0
    have hle : (j0 + k0) * (L + 1) ≤ G * (L + 1) :=
      Nat.mul_le_mul_right _ (by dsimp [G]; omega)
    obtain ⟨j, hj', k, hk', h⟩ := P803.common hW hQ hw' hq' hWQ hQW L B G hN'
      (j0 + k0) (by dsimp [G]; omega) 0 k0 (by dsimp [B]; omega)
      (by simpa using h3) h2
    exact ⟨j, by omega, k, by dsimp [G] at *; omega, h⟩

end CriticalFK.P1022
