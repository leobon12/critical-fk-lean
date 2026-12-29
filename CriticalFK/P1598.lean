import CriticalFK.P1598Env2
import CriticalFK.P1598Few

/-! P1598: `P1302.Gap6`, the weights of the codes of one key sum up to the envelope. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1598
open I01 P1302

/-- A power is absorbed by a slightly larger geometric factor. -/
theorem absorb (Q d : ℕ) (C : ℝ) (hC : 0 ≤ C) : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ g : ℕ, ((Q * (g+1) ^ d : ℕ) : ℝ) * (C * (18/25) ^ g) ≤ C' * (19/25) ^ g := by
  have h1 := (tendsto_pow_const_mul_const_pow_of_abs_lt_one d (r := (18/19 : ℝ)) (by rw [abs_of_pos] <;> norm_num)).comp (tendsto_add_atTop_nat 1)
  obtain ⟨B, hB⟩ := h1.bddAbove_range
  have h2 : ∀ g : ℕ, ((g+1 : ℕ) : ℝ) ^ d * (18/19) ^ (g+1) ≤ B := fun g => hB ⟨g, rfl⟩
  have hB0 : 0 ≤ B := le_trans (by positivity) (h2 0)
  refine ⟨Q * C * (B * (19/18)), by positivity, fun g => ?_⟩
  have h3 : ((g+1 : ℕ) : ℝ) ^ d * (18/19) ^ g ≤ B * (19/18) := by
    have := h2 g
    rw [pow_succ] at this
    linarith
  have h4 : ((18:ℝ)/25) ^ g = (18/19) ^ g * (19/25) ^ g := by rw [← mul_pow]; norm_num
  rw [h4]
  push_cast at h3 ⊢
  calc _ = (Q * C * (19/25) ^ g) * (((g:ℝ)+1) ^ d * (18/19) ^ g) := by ring
    _ ≤ (Q * C * (19/25) ^ g) * (B * (19/18)) := by gcongr
    _ = _ := by ring

/-- **The sum of the weights.** -/
theorem Gap6_of : P1302.Gap6 := by
  intro c hc ht K hK
  obtain ⟨h, C, C₃, hpot⟩ := potential_tube hK
  obtain ⟨D₀, P₀, hD, hP₀, hJ⟩ := jump_weight hK
  have H1 := hpot 1 one_pos
  obtain ⟨D₁, hD₁, hE⟩ := entered_sum H1.hC H1.h0 H1.hf
  have hE' : ∀ s : ℕ, ∑' z : Item, (if Fit s z then mark z * pt z.2 * ENNReal.ofReal (h (nx s z) / h s) else 0) ≤
      ENNReal.ofReal (max 1 D₁) := fun s => (hE s).trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))
  obtain ⟨Q, d, hQ⟩ := skel_card c
  have hcst : 0 ≤ cst c K C C₃ D₀ (max 1 D₁) := by
    have h1 := H1.hC
    have h2 : 0 < C₃ := lt_of_lt_of_le one_pos H1.hC₃
    unfold cst; positivity
  obtain ⟨C', hC', hab⟩ := absorb Q d _ hcst
  refine ⟨C', max P₀ K, 19/25, by norm_num, by norm_num, fun P hP k s m N _ => ?_⟩
  have hP1 : P ≥ P₀ := (le_max_left _ _).trans hP
  have hKP : K ≤ P := (le_max_right _ _).trans hP
  have hPp : 0 < P := by linarith
  set g := N - keySteps c k
  set W := ENNReal.ofReal (markUnit c P) * envelope c P k
  let U : Skeleton → Set ChartOutcome := fun κ => {o | ∃ x ∈ Cls c K P m k s κ, totalSteps (chartCode c x P m) = N ∧ chartCode c x P m = o}
  have hsub : Codes c K P m k s N ⊆ ⋃ κ ∈ Skel c k g, U κ := by
    rintro o ⟨hN, x, ⟨h1, h2, h3, h4, h5, h6⟩, rfl⟩
    have G : Good c K P m x := ⟨h1, h2, h3, h6⟩
    have hs := skel_mem G
    rw [GG', hN, h4] at hs
    exact mem_iUnion₂.2 ⟨_, hs, x, ⟨G, h4, h5, rfl⟩, hN, rfl⟩
  have hone : ∀ κ, ∑' o : U κ, chartMass P o ≤ ENNReal.ofReal (cst c K C C₃ D₀ (max 1 D₁)) * ENNReal.ofReal (18/25) ^ g * W := by
    intro κ
    by_cases hne : ∃ x ∈ Cls c K P m k s κ, totalSteps (chartCode c x P m) = N
    · obtain ⟨x, hx, hN⟩ := hne
      have h1 := class_env hc ht hK hD hP₀ hJ (le_max_left 1 D₁) hE' hP1 hKP (hpot P hPp) hx
      rw [hN] at h1
      refine (ENNReal.tsum_mono_subtype _ ?_).trans h1
      rintro o ⟨y, hy, -, rfl⟩
      exact ⟨y, hy, rfl⟩
    · have : U κ = ∅ := eq_empty_of_forall_notMem fun o ⟨y, hy, h1, _⟩ => hne ⟨y, hy, h1⟩
      rw [this]; simp
  calc ∑' o : Codes c K P m k s N, chartMass P o ≤ ∑' o : ⋃ κ ∈ Skel c k g, U κ, chartMass P o := ENNReal.tsum_mono_subtype _ hsub
    _ ≤ ∑ κ ∈ Skel c k g, ∑' o : U κ, chartMass P o := ENNReal.tsum_biUnion_le _ _ _
    _ ≤ ∑ _κ ∈ Skel c k g, ENNReal.ofReal (cst c K C C₃ D₀ (max 1 D₁)) * ENNReal.ofReal (18/25) ^ g * W := Finset.sum_le_sum fun κ _ => hone κ
    _ = ((Skel c k g).card : ℝ≥0∞) * (ENNReal.ofReal (cst c K C C₃ D₀ (max 1 D₁)) * ENNReal.ofReal (18/25) ^ g) * W := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ((Q * (g+1) ^ d : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (cst c K C C₃ D₀ (max 1 D₁)) * ENNReal.ofReal (18/25) ^ g) * W := by
        gcongr
        exact_mod_cast hQ k g
    _ ≤ _ := by
        refine mul_le_mul_left ?_ W
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul hcst, ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (hab g)

#print axioms Gap6_of

end CriticalFK.P1598
