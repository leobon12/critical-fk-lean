import IGBlueprint.Lib.N6_1Gir

/-! P434, part 1 (`S41.Q9_curve`): the `L¹` distance of two Girsanov densities with bounded drifts is at most the root of the energy of the
difference; densities indexed by marks which are Lipschitz in this sense converge almost surely along EVERY sequence. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace CriticalFK.P434
open IGBlueprint IGBlueprint.Lib.N6_1 InteractingSLE InteractingSLE.Girsanov

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : MeasureTheory.Filtration ℝ≥0 mΩ}
  {B : ℝ≥0 → Ω → ℝ}

/-- `L¹` from Hellinger, for two densities. -/
theorem integral_abs_sub_le [IsProbabilityMeasure P] {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g)
    (f0 : ∀ ω, 0 ≤ f ω) (g0 : ∀ ω, 0 ≤ g ω) (fi : Integrable f P) (gi : Integrable g P) (f1 : ∫ ω, f ω ∂P = 1)
    (g1 : ∫ ω, g ω ∂P = 1) {h : ℝ} (hh : 1 - h ≤ ∫ ω, √(f ω * g ω) ∂P) :
    ∫ ω, |f ω - g ω| ∂P ≤ √(8 * h) := by
  have hm : Measurable fun ω => √(f ω * g ω) := (hf.mul hg).sqrt
  have hsi : Integrable (fun ω => √(f ω * g ω)) P :=
    ((fi.add gi).div_const 2).mono' hm.aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]; exact sqrt_mul_le_half_add (f0 ω) (g0 ω))
  have e1 : ∀ ω, |√(f ω) - √(g ω)| ^ 2 = f ω + g ω - 2 * √(f ω * g ω) := fun ω => by
    rw [sq_abs, sub_sq, Real.sq_sqrt (f0 ω), Real.sq_sqrt (g0 ω), Real.sqrt_mul (f0 ω)]; ring
  have e2 : ∀ ω, (√(f ω) + √(g ω)) ^ 2 = f ω + g ω + 2 * √(f ω * g ω) := fun ω => by
    rw [add_sq, Real.sq_sqrt (f0 ω), Real.sq_sqrt (g0 ω), Real.sqrt_mul (f0 ω)]; ring
  have i1 : Integrable (fun ω => |√(f ω) - √(g ω)| ^ 2) P := by
    simp only [e1]; exact (fi.add gi).sub (hsi.const_mul 2)
  have i2 : Integrable (fun ω => (√(f ω) + √(g ω)) ^ 2) P := by
    simp only [e2]; exact (fi.add gi).add (hsi.const_mul 2)
  have hle : ∫ ω, √(f ω * g ω) ∂P ≤ 1 := by
    calc _ ≤ ∫ ω, (f ω + g ω) / 2 ∂P := integral_mono hsi ((fi.add gi).div_const 2) fun ω => sqrt_mul_le_half_add (f0 ω) (g0 ω)
      _ = 1 := by rw [integral_div, integral_add fi gi, f1, g1]; norm_num
  have hCS := IGBlueprint.Lib.N6_1.integral_mul_le_sqrt (P := P) (f := fun ω => |√(f ω) - √(g ω)|)
    (g := fun ω => √(f ω) + √(g ω)) (ae_of_all _ fun ω => abs_nonneg _) (ae_of_all _ fun ω => by positivity)
    (hf.sqrt.sub hg.sqrt).abs.aestronglyMeasurable (hf.sqrt.add hg.sqrt).aestronglyMeasurable i1 i2
  have e3 : ∀ ω, |√(f ω) - √(g ω)| * (√(f ω) + √(g ω)) = |f ω - g ω| := fun ω => by
    have : f ω - g ω = (√(f ω) - √(g ω)) * (√(f ω) + √(g ω)) := by
      have a := Real.sq_sqrt (f0 ω); have b := Real.sq_sqrt (g0 ω); nlinarith
    rw [this, abs_mul, abs_of_nonneg (by positivity : 0 ≤ √(f ω) + √(g ω))]
  simp only [e3] at hCS
  refine hCS.trans ?_
  rw [← Real.sqrt_mul (integral_nonneg fun _ => sq_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  have h1 : ∫ ω, |√(f ω) - √(g ω)| ^ 2 ∂P = 2 - 2 * ∫ ω, √(f ω * g ω) ∂P := by
    simp only [e1]
    rw [integral_sub (by exact fi.add gi) (hsi.const_mul 2), integral_add fi gi, integral_const_mul, f1, g1]; norm_num
  have h2 : ∫ ω, (√(f ω) + √(g ω)) ^ 2 ∂P = 2 + 2 * ∫ ω, √(f ω * g ω) ∂P := by
    simp only [e2]
    rw [integral_add (by exact fi.add gi) (hsi.const_mul 2), integral_add fi gi, integral_const_mul, f1, g1]; norm_num
  rw [h1, h2]
  have h0 : 0 ≤ ∫ ω, √(f ω * g ω) ∂P := integral_nonneg fun _ => Real.sqrt_nonneg _
  nlinarith

section Doleans

variable [IsProbabilityMeasure P] [hB : IsFilteredPreBrownian B 𝓕 P] {θ₁ θ₂ : ℝ≥0 → Ω → ℝ}

include hB

/-- **The `L¹` distance of two densities at a finite time.** -/
theorem integral_abs_doleans_sub_le (h1 : IsStronglyProgressive 𝓕 θ₁) (h2 : IsStronglyProgressive 𝓕 θ₂)
    {C₁ C₂ : ℝ} (h1b : ∀ t ω, |θ₁ t ω| ≤ C₁) (h2b : ∀ t ω, |θ₂ t ω| ≤ C₂) (h1r : IsRiemannRegular P θ₁)
    (h2r : IsRiemannRegular P θ₂) (t : ℝ≥0) {g : ℝ}
    (hg : ∀ᵐ ω ∂P, quadInt (fun s ω => θ₁ s ω - θ₂ s ω) t ω ≤ g) :
    ∫ ω, |doleansDensity P 𝓕 B θ₁ t ω - doleansDensity P 𝓕 B θ₂ t ω| ∂P ≤ √g := by
  have m1 : Measurable (doleansDensity P 𝓕 B θ₁ t) := (stronglyMeasurable_doleansDensity (B := B) h1 h1b h1r t).measurable.mono (𝓕.le _) le_rfl
  have m2 : Measurable (doleansDensity P 𝓕 B θ₂ t) := (stronglyMeasurable_doleansDensity (B := B) h2 h2b h2r t).measurable.mono (𝓕.le _) le_rfl
  have ha := isStronglyProgressive_avgDrift h1 h2
  have hab := abs_avgDrift_le h1b h2b
  have har := isRiemannRegular_avgDrift h1r h2r
  have ia := (memLp_doleansDensity (B := B) ha.stronglyAdapted hab har t).integrable one_le_two
  have key : 1 - g / 8 ≤ ∫ ω, √(doleansDensity P 𝓕 B θ₁ t ω * doleansDensity P 𝓕 B θ₂ t ω) ∂P := by
    rw [integral_congr_ae (sqrt_doleans_mul_ae_eq hB h1 h2 h1b h2b h1r h2r t)]
    have e := integral_doleansDensity (B := B) ha.stronglyAdapted hab har t
    calc 1 - g / 8 ≤ Real.exp (-g / 8) := by have := Real.add_one_le_exp (-g / 8); linarith
      _ = ∫ ω, doleansDensity P 𝓕 B (avgDrift θ₁ θ₂) t ω * Real.exp (-g / 8) ∂P := by rw [integral_mul_const, e, one_mul]
      _ ≤ _ := by
        refine integral_mono_ae (ia.mul_const _) ?_ ?_
        · refine ((integrable_congr (sqrt_doleans_mul_ae_eq hB h1 h2 h1b h2b h1r h2r t)).1 ?_)
          have i1 := (memLp_doleansDensity (B := B) h1.stronglyAdapted h1b h1r t).integrable one_le_two
          have i2 := (memLp_doleansDensity (B := B) h2.stronglyAdapted h2b h2r t).integrable one_le_two
          exact ((i1.add i2).div_const 2).mono' (m1.mul m2).sqrt.aestronglyMeasurable (ae_of_all _ fun ω => by
            rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
            exact sqrt_mul_le_half_add (doleansDensity_pos _ _).le (doleansDensity_pos _ _).le)
        · filter_upwards [hg] with ω h
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (doleansDensity_pos _ _).le
  refine (integral_abs_sub_le m1 m2 (fun ω => (doleansDensity_pos _ _).le) (fun ω => (doleansDensity_pos _ _).le)
    ((memLp_doleansDensity (B := B) h1.stronglyAdapted h1b h1r t).integrable one_le_two)
    ((memLp_doleansDensity (B := B) h2.stronglyAdapted h2b h2r t).integrable one_le_two)
    (integral_doleansDensity (B := B) h1.stronglyAdapted h1b h1r t)
    (integral_doleansDensity (B := B) h2.stronglyAdapted h2b h2r t) key).trans (le_of_eq ?_)
  congr 1; ring

/-- **The `L¹` distance of the two terminal densities.** -/
theorem lintegral_abs_tail_sub_le (h1 : IsStronglyProgressive 𝓕 θ₁) (h2 : IsStronglyProgressive 𝓕 θ₂)
    {C₁ C₂ : ℝ} (h1b : ∀ t ω, |θ₁ t ω| ≤ C₁) (h2b : ∀ t ω, |θ₂ t ω| ≤ C₂) (h1r : IsRiemannRegular P θ₁)
    (h2r : IsRiemannRegular P θ₂) {K : ℝ} (hK1 : ∀ᵐ ω ∂P, ∀ t, quadInt θ₁ t ω ≤ K)
    (hK2 : ∀ᵐ ω ∂P, ∀ t, quadInt θ₂ t ω ≤ K) {g : ℝ}
    (hg : ∀ᵐ ω ∂P, ∀ t, quadInt (fun s ω => θ₁ s ω - θ₂ s ω) t ω ≤ g) :
    ∫⁻ ω, ENNReal.ofReal |tailDensity P 𝓕 B θ₁ ω - tailDensity P 𝓕 B θ₂ ω| ∂P ≤ ENNReal.ofReal (√g) := by
  have m1 : ∀ t, Measurable (doleansDensity P 𝓕 B θ₁ t) := fun t => (stronglyMeasurable_doleansDensity (B := B) h1 h1b h1r t).measurable.mono (𝓕.le _) le_rfl
  have m2 : ∀ t, Measurable (doleansDensity P 𝓕 B θ₂ t) := fun t => (stronglyMeasurable_doleansDensity (B := B) h2 h2b h2r t).measurable.mono (𝓕.le _) le_rfl
  refine lintegral_le_of_ae_tendsto (F := fun n ω => ENNReal.ofReal |densAt P 𝓕 B θ₁ n ω - densAt P 𝓕 B θ₂ n ω|)
    (fun n => ((m1 n).sub (m2 n)).abs.ennreal_ofReal.aemeasurable) ?_ fun n => ?_
  · filter_upwards [ae_tendsto_densAt (B := B) h1 h1b h1r hK1, ae_tendsto_densAt (B := B) h2 h2b h2r hK2] with ω a b
    exact (ENNReal.continuous_ofReal.tendsto _).comp ((a.sub b).abs)
  · have i1 := (memLp_doleansDensity (B := B) h1.stronglyAdapted h1b h1r n).integrable one_le_two
    have i2 := (memLp_doleansDensity (B := B) h2.stronglyAdapted h2b h2r n).integrable one_le_two
    have i : Integrable (fun ω => |densAt P 𝓕 B θ₁ n ω - densAt P 𝓕 B θ₂ n ω|) P := (i1.sub i2).abs
    rw [← ofReal_integral_eq_lintegral_ofReal i (ae_of_all _ fun _ => abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (integral_abs_doleans_sub_le h1 h2 h1b h2b h1r h2r n (hg.mono fun ω h => h n))

end Doleans

/-! ## Almost sure convergence along every sequence -/

/-- **Chaining along the sorted marks.** If the `L¹` distances of `Z i`, `Z j` are at most `C |u i - u j|` and those from `1` at most
`C u i`, then the supremum of `|Z i - 1|` over the marks `u i ≤ h` has mean at most `C h`. -/
theorem lintegral_sup_le {Z : ℕ → Ω → ℝ} (hZ : ∀ i, Measurable (Z i)) {u : ℕ → ℝ} (hu : ∀ i, 0 ≤ u i) {C : ℝ} (hC : 0 ≤ C)
    (h1 : ∀ i, ∫⁻ ω, ENNReal.ofReal |Z i ω - 1| ∂P ≤ ENNReal.ofReal (C * u i))
    (h2 : ∀ i j, ∫⁻ ω, ENNReal.ofReal |Z i ω - Z j ω| ∂P ≤ ENNReal.ofReal (C * |u i - u j|)) (S : Finset ℕ) :
    ∀ h : ℝ, 0 ≤ h → (∀ i ∈ S, u i ≤ h) → ∫⁻ ω, S.sup (fun i => ENNReal.ofReal |Z i ω - 1|) ∂P ≤ ENNReal.ofReal (C * h) := by
  induction S using Finset.strongInduction with
  | _ S ih =>
    intro h hh hS
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simp
    obtain ⟨n, hn, hmax⟩ := S.exists_max_image u hne
    have hsub := Finset.erase_ssubset hn
    have hmon : ENNReal.ofReal (C * u n) ≤ ENNReal.ofReal (C * h) := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hS n hn) hC)
    refine le_trans ?_ hmon
    have hins : S = insert n (S.erase n) := (Finset.insert_erase hn).symm
    rcases (S.erase n).eq_empty_or_nonempty with he | hne'
    · rw [hins, he]
      simpa using h1 n
    obtain ⟨m, hm, hm'⟩ := (S.erase n).exists_max_image u hne'
    have hmn : u m ≤ u n := hmax m (Finset.mem_of_mem_erase hm)
    calc ∫⁻ ω, S.sup (fun i => ENNReal.ofReal |Z i ω - 1|) ∂P
        ≤ ∫⁻ ω, (ENNReal.ofReal |Z n ω - Z m ω| + (S.erase n).sup fun i => ENNReal.ofReal |Z i ω - 1|) ∂P := by
          refine lintegral_mono fun ω => Finset.sup_le fun i hi => ?_
          by_cases hin : i = n
          · subst hin
            calc ENNReal.ofReal |Z i ω - 1| ≤ ENNReal.ofReal (|Z i ω - Z m ω| + |Z m ω - 1|) :=
                  ENNReal.ofReal_le_ofReal (abs_sub_le _ _ _)
              _ = ENNReal.ofReal |Z i ω - Z m ω| + ENNReal.ofReal |Z m ω - 1| := ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
              _ ≤ _ := add_le_add le_rfl (Finset.le_sup (f := fun i => ENNReal.ofReal |Z i ω - 1|) hm)
          · exact (Finset.le_sup (f := fun i => ENNReal.ofReal |Z i ω - 1|) (Finset.mem_erase.2 ⟨hin, hi⟩)).trans le_add_self
      _ = ∫⁻ ω, ENNReal.ofReal |Z n ω - Z m ω| ∂P + ∫⁻ ω, (S.erase n).sup (fun i => ENNReal.ofReal |Z i ω - 1|) ∂P :=
          lintegral_add_left ((hZ n).sub (hZ m)).abs.ennreal_ofReal _
      _ ≤ ENNReal.ofReal (C * |u n - u m|) + ENNReal.ofReal (C * u m) :=
          add_le_add (h2 n m) (ih _ hsub (u m) (hu m) hm')
      _ = ENNReal.ofReal (C * u n) := by
          rw [abs_of_nonneg (sub_nonneg.2 hmn), ← ENNReal.ofReal_add (mul_nonneg hC (sub_nonneg.2 hmn)) (mul_nonneg hC (hu m))]
          congr 1; ring

/-- **Almost sure convergence** of the densities to 1 along every sequence of marks `u i → 0`. -/
theorem ae_tendsto_one {Z : ℕ → Ω → ℝ} (hZ : ∀ i, Measurable (Z i)) {u : ℕ → ℝ} (hu : ∀ i, 0 ≤ u i)
    (hu0 : Tendsto u atTop (𝓝 0)) {C : ℝ} (hC : 0 ≤ C)
    (h1 : ∀ i, ∫⁻ ω, ENNReal.ofReal |Z i ω - 1| ∂P ≤ ENNReal.ofReal (C * u i))
    (h2 : ∀ i j, ∫⁻ ω, ENNReal.ofReal |Z i ω - Z j ω| ∂P ≤ ENNReal.ofReal (C * |u i - u j|)) :
    ∀ᵐ ω ∂P, Tendsto (fun i => Z i ω) atTop (𝓝 1) := by
  classical
  let f : ℕ → Ω → ℝ≥0∞ := fun i ω => ENNReal.ofReal |Z i ω - 1|
  have hf : ∀ i, Measurable (f i) := fun i => ((hZ i).sub_const 1).abs.ennreal_ofReal
  let S : ℕ → ℕ → Finset ℕ := fun k N => (Finset.range N).filter fun i => u i ≤ (1 / 2 : ℝ) ^ k
  let M : ℕ → Ω → ℝ≥0∞ := fun k ω => ⨆ N, (S k N).sup fun i => f i ω
  have hSm : ∀ k N, Measurable fun ω => (S k N).sup fun i => f i ω := fun k N => by
    induction S k N using Finset.induction_on with
    | empty => simp
    | insert i s _ ih => simp only [Finset.sup_insert]; exact (hf i).sup ih
  have hmono : ∀ k, Monotone fun N => fun ω => (S k N).sup fun i => f i ω := fun k N N' hN ω =>
    Finset.sup_mono (Finset.filter_subset_filter _ (Finset.range_mono hN))
  have hM : ∀ k, ∫⁻ ω, M k ω ∂P ≤ ENNReal.ofReal (C * (1 / 2 : ℝ) ^ k) := fun k => by
    rw [show (∫⁻ ω, M k ω ∂P) = ⨆ N, ∫⁻ ω, (S k N).sup (fun i => f i ω) ∂P from lintegral_iSup (hSm k) (hmono k)]
    exact iSup_le fun N => lintegral_sup_le hZ hu hC h1 h2 _ _ (by positivity) fun i hi => (Finset.mem_filter.1 hi).2
  have hMm : ∀ k, Measurable (M k) := fun k => Measurable.iSup (hSm k)
  have hsum : ∫⁻ ω, ∑' k, M k ω ∂P < ⊤ := by
    rw [lintegral_tsum fun k => (hMm k).aemeasurable]
    refine (ENNReal.tsum_le_tsum hM).trans_lt ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) (summable_geometric_two.mul_left C)]
    exact ENNReal.ofReal_lt_top
  filter_upwards [ae_lt_top (Measurable.tsum hMm) hsum.ne] with ω hω
  have h0 : Tendsto (fun k => M k ω) atTop (𝓝 0) := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne
  have hle : ∀ k i, u i ≤ (1 / 2 : ℝ) ^ k → f i ω ≤ M k ω := fun k i hi =>
    (Finset.le_sup (f := fun i => f i ω) (Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_self i), hi⟩)).trans
      (le_iSup (fun N => (S k N).sup fun i => f i ω) (i + 1))
  have hlim : Tendsto (fun i => f i ω) atTop (𝓝 0) := by
    refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
    obtain ⟨k, hk⟩ := ((ENNReal.tendsto_nhds_zero.1 h0 ε hε)).exists
    filter_upwards [hu0.eventually (ge_mem_nhds (show (0 : ℝ) < (1 / 2) ^ k by positivity))] with i hi
    exact (hle k i hi).trans hk
  have hreal : Tendsto (fun i => |Z i ω - 1|) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim
    refine this.congr fun i => ?_
    exact ENNReal.toReal_ofReal (abs_nonneg _)
  exact tendsto_iff_norm_sub_tendsto_zero.2 hreal

end CriticalFK.P434
