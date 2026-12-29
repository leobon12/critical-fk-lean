import CriticalFK.P93Interval
import CriticalFK.P93Correct

/-! **Lemma 4.1** (page 35): both packets, from the boundary measure. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open MoT.S03A9A
open scoped NNReal ENNReal Classical

namespace CriticalFK.P93

/-- A window start which is subcritical and above a given number. -/
theorem exists_start {g : ℝ} (hg : g < 2) : ∃ γ₀ : ℝ, S04.Subcritical γ₀ ∧ g ≤ γ₀ := by
  have h : √(8 / 3) < 2 := by rw [Real.sqrt_lt' two_pos]; norm_num
  exact ⟨max g ((√(8 / 3) + 2) / 2), ⟨lt_max_of_lt_right (by linarith),
    max_lt hg (by linarith)⟩, le_max_left _ _⟩

theorem initial_two {U : Window} (I : Set ℝ) (h : Fld U) :
    S04.boundaryInitial 2 I h = S04.boundaryCritical U I h := by simp [S04.boundaryInitial]

theorem initial_lt {γ : ℝ} (hγ : γ < 2) {U : Window} (I : Set ℝ) (h : Fld U) :
    S04.boundaryInitial γ I h = S04.boundaryBelow γ I h := by simp [S04.boundaryInitial, hγ.ne]

theorem rpow_le_one_add {p s : ℝ} (hp : 0 ≤ p) (hps : p ≤ s) (y : ℝ≥0∞) : y ^ p ≤ 1 + y ^ s := by
  rcases le_total y 1 with h | h
  · exact (ENNReal.rpow_le_one h hp).trans le_self_add
  · exact (ENNReal.rpow_le_rpow_of_exponent_le h hps).trans le_add_self

/-- **L4.1, positive moments.** -/
theorem L4_1_positive_of (hC : CriticalFK.S04.U4_2_local_chaos) : CriticalFK.S04.L4_1_positive := by
  intro Ω _ P x r a b Z u hin hZ hu
  obtain ⟨hr, h1, h2, h3⟩ := hin
  replace hu : Controlled P x r u := hu
  have := (S03S2.gff_iff_zb.1 hZ).1
  obtain ⟨δ, hδ, hδa, hδb⟩ : ∃ δ : ℝ, 0 < δ ∧ x - r < a - δ ∧ b + δ < x + r :=
    ⟨min (a - (x - r)) (x + r - b) / 2, half_pos (lt_min (by linarith) (by linarith)),
      by linarith [min_le_left (a - (x - r)) (x + r - b)],
      by linarith [min_le_right (a - (x - r)) (x + r - b)]⟩
  have hab : Icc (a - δ) (b + δ) ⊆ Ioo (x - r) (x + r) :=
    fun t ht => ⟨hδa.trans_le ht.1, ht.2.trans_lt hδb⟩
  obtain ⟨p, hp, γ₁, hγ₁, C₁, hC₁, hb⟩ := compact_pos (x := x) hC hr isCompact_Icc hab
  obtain ⟨hm, hH⟩ := corr_loc hr hZ hu
  have hbelow : ∀ γ ∈ Ioo γ₁ 2, ∫⁻ ω, S04.boundaryBelow γ (Ioo (x - r) (x + r)) (corr x r Z u ω)
      (Icc (a - δ) (b + δ)) ^ (p / 2) ∂P ≤
        ∫⁻ ω, ENNReal.ofReal (Real.exp (p * sup (a - δ) (b + δ) (u ω))) ∂P + C₁ := by
    intro γ hγ
    calc _ ≤ ∫⁻ ω, (ENNReal.ofReal (Real.exp (p * sup (a - δ) (b + δ) (u ω))) +
          mass γ x r (Z ω) (Icc (a - δ) (b + δ)) ^ p) ∂P := by
          refine lintegral_mono_ae ?_
          filter_upwards [corr_bounds hr hZ hu ⟨hγ₁.1.trans_lt hγ.1, hγ.2⟩ hab measurableSet_Icc
            Subset.rfl] with ω hω
          refine (ENNReal.rpow_le_rpow hω.2 (by linarith)).trans
            ((mul_rpow_le (by linarith) _ _).trans (le_of_eq ?_))
          rw [show 2 * (p / 2) = p by ring, ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),
            ← Real.exp_mul, mul_comm p]
      _ = _ := lintegral_add_right _ ((measurable_massZ hZ γ measurableSet_Icc).pow_const p)
      _ ≤ _ := by
          gcongr
          rw [mass_law hZ γ measurableSet_Icc]
          exact hb γ hγ
  have hcrit := critical_pos hC (flat_half x r) hm hH hδ (by linarith) hab hγ₁.2
    (by linarith : 0 ≤ p / 2) hbelow
  have hsimp : Icc (a - δ + δ) (b + δ - δ) = Icc a b := by congr 1 <;> ring
  rw [hsimp] at hcrit
  obtain ⟨γ₀, hγ₀, hle⟩ := exists_start hγ₁.2
  refine ⟨p / 2, γ₀, by linarith, hγ₀, 1 + (∫⁻ ω, ENNReal.ofReal
    (Real.exp (p * sup (a - δ) (b + δ) (u ω))) ∂P + C₁), ENNReal.add_lt_top.2 ⟨by simp,
      ENNReal.add_lt_top.2 ⟨sup_moment hu hab hp, hC₁⟩⟩, fun s hs γ hγ => ?_⟩
  refine (lintegral_mono fun ω => rpow_le_one_add hs.1.le hs.2 _).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
  gcongr
  rcases eq_or_lt_of_le hγ.2 with rfl | hlt
  · simp only [initial_two]; exact hcrit
  · simp only [initial_lt hlt]
    have hs : Icc a b ⊆ Icc (a - δ) (b + δ) := Icc_subset_Icc (by linarith) (by linarith)
    exact (lintegral_mono fun ω => ENNReal.rpow_le_rpow (measure_mono hs) (by linarith)).trans
      (hbelow γ ⟨hle.trans_lt hγ.1, hlt⟩)

/-- **L4.1, negative moments.** -/
theorem L4_1_inverse_of (hC : CriticalFK.S04.U4_2_local_chaos) : CriticalFK.S04.L4_1_inverse := by
  intro Ω _ P x r a b Z u hin hZ hu H q hq
  obtain ⟨hr, h1, h2, h3⟩ := hin
  replace hu : Controlled P x r u := hu
  have := (S03S2.gff_iff_zb.1 hZ).1
  obtain ⟨δ, hδ, hδb⟩ : ∃ δ : ℝ, 0 < δ ∧ a + 2 * δ < b :=
    ⟨(b - a) / 4, by linarith, by linarith⟩
  have hab : Icc a b ⊆ Ioo (x - r) (x + r) := fun t ht => ⟨h1.trans_le ht.1, ht.2.trans_lt h3⟩
  have hin' : Icc (a + δ) (b - δ) ⊆ Icc a b := Icc_subset_Icc (by linarith) (by linarith)
  obtain ⟨γ₁, hγ₁, C₁, hC₁, hb⟩ := open_neg (x := x) (r := r) hC hr (a := a + δ) (b := b - δ)
    (by linarith) (Ioo_subset_Icc_self.trans (hin'.trans hab)) (q := 2 * q) (by linarith)
  obtain ⟨hm, hH⟩ := corr_loc hr hZ hu
  have hbelow : ∀ γ ∈ Ioo γ₁ 2, ∫⁻ ω, S04.boundaryBelow γ (Ioo (x - r) (x + r)) (corr x r Z u ω)
      (Icc (a + δ) (b - δ)) ^ (-q) ∂P ≤
        ∫⁻ ω, ENNReal.ofReal (Real.exp (2 * q * sup a b (u ω))) ∂P + C₁ := by
    intro γ hγ
    calc _ ≤ ∫⁻ ω, (ENNReal.ofReal (Real.exp (2 * q * sup a b (u ω))) +
          mass γ x r (Z ω) (Icc (a + δ) (b - δ)) ^ (-(2 * q))) ∂P := by
          refine lintegral_mono_ae ?_
          filter_upwards [corr_bounds hr hZ hu ⟨hγ₁.1.trans_lt hγ.1, hγ.2⟩ hab measurableSet_Icc
            hin'] with ω hω
          exact neg_rpow_le hq hω.1
      _ = _ := lintegral_add_right _ ((measurable_massZ hZ γ measurableSet_Icc).pow_const _)
      _ ≤ _ := by
          gcongr
          rw [mass_law hZ γ measurableSet_Icc]
          exact (lintegral_mono fun T => neg_antitone (by linarith)
            (measure_mono Ioo_subset_Icc_self)).trans (hb γ hγ)
  have hcrit := critical_neg hC (flat_half x r) hm hH hδ hδb hab hγ₁ hq (c := fun _ _ => 1)
    (c₀ := fun _ => 1) (fun _ => aemeasurable_const) (fun _ _ => one_pos) (fun _ => one_pos)
    (fun _ => tendsto_const_nhds) (by simpa only [ENNReal.ofReal_one, one_mul] using hbelow)
  simp only [ENNReal.ofReal_one, one_mul] at hcrit
  obtain ⟨γ₀, hγ₀, hle⟩ := exists_start hγ₁.2
  refine ⟨γ₀, hγ₀, _, ENNReal.add_lt_top.2 ⟨sup_moment hu hab (q := 2 * q) (by linarith), hC₁⟩,
    fun γ hγ => ?_⟩
  rcases eq_or_lt_of_le hγ.2 with rfl | hlt
  · simp only [initial_two]; exact hcrit
  · simp only [initial_lt hlt]
    have hs : Icc (a + δ) (b - δ) ⊆ Ioo a b := fun t ht =>
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact (lintegral_mono fun ω => neg_antitone hq (measure_mono hs)).trans
      (hbelow γ ⟨hle.trans_lt hγ.1, hlt⟩)

end CriticalFK.P93
