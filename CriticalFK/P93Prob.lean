import MoT.S03A9AA
import CriticalFK.S04DefsLimits

/-! Probability lemmas for Lemma 4.1: the quantitative form of "two
independent copies give all negative moments", passage to the limit in
probability (Fatou), and lower tails from convergence to a positive limit. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology MoT.S03A9A
open scoped NNReal ENNReal

namespace CriticalFK.P93

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- `MoT.S03A9A.neg_moment` with its explicit bound: only one tail
probability of `X` enters. -/
theorem neg_moment_bound {p : ℝ} (hp : 0 < p) {X X₁ X₂ D : Ω → ℝ≥0∞} (hX : Measurable X)
    (hX₁ : Measurable X₁) (hX₂ : Measurable X₂) (hD : Measurable D)
    (e₁ : P.map X₁ = P.map X) (e₂ : P.map X₂ = P.map X) (hi : IndepFun X₁ X₂ P)
    (hiD : IndepFun (fun ω => (X₁ ω, X₂ ω)) D P) {A T : ℝ≥0∞} (hA : A = 1 + ∫⁻ ω, D ω ∂P)
    (hAt : A ≠ ⊤) (hPT : P {ω | T < X ω ^ (-p)} ≤ (2 * A)⁻¹)
    (h₁ : ∀ᵐ ω ∂P, ∃ b : ℝ, 0 < b ∧ ENNReal.ofReal (b ^ (-p)) ≤ D ω ∧
      ENNReal.ofReal b * X₁ ω ≤ X ω)
    (h₂ : ∀ᵐ ω ∂P, ∃ b : ℝ, 0 < b ∧ ENNReal.ofReal (b ^ (-p)) ≤ D ω ∧
      ENNReal.ofReal b * X₂ ω ≤ X ω) :
    ∫⁻ ω, X ω ^ (-p) ∂P ≤ 2 * (A * T) := by
  have hA0 : A ≠ 0 := by rw [hA]; exact (lt_of_lt_of_le one_pos le_self_add).ne'
  have key : ∀ δ : ℝ≥0∞, δ ≠ 0 → ∫⁻ ω, (X ω + δ) ^ (-p) ∂P ≤ 2 * (A * T) := by
    intro δ hδ
    let u : ℝ≥0∞ → ℝ≥0∞ := fun x => (x + δ) ^ (-p)
    have hu : Measurable u := (measurable_id.add_const δ).pow_const _
    set M := ∫⁻ ω, u (X ω) ∂P with hM
    have hMt : M ≠ ⊤ := by
      refine ne_top_of_le_ne_top (b := δ ^ (-p)) ?_ ?_
      · rw [ne_eq, ENNReal.rpow_eq_top_iff]
        push Not
        exact ⟨fun h' => absurd h' hδ, fun _ => by linarith⟩
      · calc M ≤ ∫⁻ _, δ ^ (-p) ∂P := lintegral_mono fun ω => neg_antitone hp le_add_self
          _ = _ := by simp
    have hM2 : ∫⁻ ω, u (X₂ ω) ∂P = M := by
      rw [hM, ← lintegral_map hu hX₂, e₂, lintegral_map hu hX]
    let g : ℝ≥0∞ → ℝ≥0∞ := fun x => {x : ℝ≥0∞ | T < x ^ (-p)}.indicator 1 x
    have hS : MeasurableSet {x : ℝ≥0∞ | T < x ^ (-p)} :=
      measurableSet_lt measurable_const (measurable_id.pow_const _)
    have hg : Measurable g := measurable_one.indicator hS
    have hg1 : ∫⁻ ω, g (X₁ ω) ∂P ≤ (2 * A)⁻¹ := by
      rw [← lintegral_map hg hX₁, e₁, lintegral_indicator_one hS, Measure.map_apply hX hS]
      exact hPT
    have hmin : ∀ ω, min (u (X₁ ω)) (u (X₂ ω)) ≤ T + g (X₁ ω) * u (X₂ ω) := fun ω => by
      by_cases h : T < X₁ ω ^ (-p)
      · have : g (X₁ ω) = 1 := indicator_of_mem (s := {x : ℝ≥0∞ | T < x ^ (-p)}) h _
        rw [this, one_mul]
        exact (min_le_right _ _).trans le_add_self
      · exact (min_le_left _ _).trans
          (((neg_antitone hp le_self_add).trans (not_lt.1 h)).trans le_self_add)
    have hE : ∫⁻ ω, min (u (X₁ ω)) (u (X₂ ω)) ∂P ≤ T + (2 * A)⁻¹ * M := by
      refine (lintegral_mono hmin).trans ?_
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
      have hind : IndepFun (fun ω => g (X₁ ω)) (fun ω => u (X₂ ω)) P := hi.comp hg hu
      have := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
        (hg.comp hX₁) (hu.comp hX₂) hind
      have e : ∫⁻ ω, g (X₁ ω) * u (X₂ ω) ∂P = (∫⁻ ω, g (X₁ ω) ∂P) * M := by
        rw [← hM2]; exact this
      rw [e]
      gcongr
    have h3 : M ≤ A * (T + (2 * A)⁻¹ * M) := by
      have h4 : M ≤ ∫⁻ ω, (1 + D ω) * min (u (X₁ ω)) (u (X₂ ω)) ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [h₁, h₂] with ω a b
        rcases min_choice (u (X₁ ω)) (u (X₂ ω)) with h | h
        · rw [h]; exact step hp hδ a
        · rw [h]; exact step hp hδ b
      have hw : Measurable fun q : ℝ≥0∞ × ℝ≥0∞ => min (u q.1) (u q.2) :=
        (hu.comp measurable_fst).min (hu.comp measurable_snd)
      have hind : IndepFun (fun ω => 1 + D ω) (fun ω => min (u (X₁ ω)) (u (X₂ ω))) P :=
        (hiD.comp hw (measurable_const_add 1)).symm
      have h5 := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun (hD.const_add 1)
        (hw.comp (hX₁.prodMk hX₂)) hind
      have h6 : ∫⁻ ω, (1 + D ω) ∂P = A := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, hA]
      calc M ≤ _ := h4
        _ = A * ∫⁻ ω, min (u (X₁ ω)) (u (X₂ ω)) ∂P := by rw [← h6]; exact h5
        _ ≤ _ := by gcongr
    have h7 : A * (T + (2 * A)⁻¹ * M) = A * T + M / 2 := by
      rw [mul_add, ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]
      congr 1
      rw [mul_comm (2 : ℝ≥0∞)⁻¹, ← mul_assoc, ← mul_assoc, ENNReal.mul_inv_cancel hA0 hAt,
        one_mul, div_eq_mul_inv, mul_comm]
    rw [h7] at h3
    have h8 : M / 2 ≠ ⊤ := ne_top_of_le_ne_top hMt ENNReal.half_le_self
    have h9 : M / 2 ≤ A * T := by
      have : M / 2 + M / 2 ≤ A * T + M / 2 := by rw [ENNReal.add_halves]; exact h3
      exact (ENNReal.add_le_add_iff_right h8).1 this
    calc ∫⁻ ω, (X ω + δ) ^ (-p) ∂P = M / 2 + M / 2 := (ENNReal.add_halves M).symm
      _ ≤ A * T + A * T := add_le_add h9 h9
      _ = _ := (two_mul _).symm
  have hd : Tendsto (fun n : ℕ => ((n : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
    have := ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
    refine this.congr fun n => ?_
    simp
  have hlim : ∀ ω, X ω ^ (-p) =
      liminf (fun n : ℕ => (X ω + ((n : ℝ≥0∞) + 1)⁻¹) ^ (-p)) atTop := fun ω => by
    have h1 : Tendsto (fun n : ℕ => X ω + ((n : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 (X ω)) := by
      simpa using (tendsto_const_nhds (x := X ω)).add hd
    exact (((ENNReal.continuous_rpow_const (y := -p)).tendsto _).comp h1).liminf_eq.symm
  simp_rw [hlim]
  refine (lintegral_liminf_le fun n => (hX.add_const _).pow_const _).trans ?_
  refine liminf_le_of_frequently_le' (Frequently.of_forall fun n => key _ ?_)
  exact ENNReal.inv_ne_zero.2 (ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top n, ENNReal.one_ne_top⟩)

/-- Convergence in probability in the sense of S04 is the one of Mathlib. -/
theorem tendstoInMeasure_of {T : Type*} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {l : Filter T} {X : T → Ω → ℝ} {Y : Ω → ℝ} (h : S04.InProbability P l X Y) :
    TendstoInMeasure P X l Y := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h (ε / 2) (by linarith))
    (fun _ => zero_le) fun t => measure_mono fun ω hω => ?_
  have hω' : ε ≤ ‖X t ω - Y ω‖ := hω
  rw [Real.norm_eq_abs] at hω'
  change ε / 2 < |X t ω - Y ω|
  linarith

/-- A bound for moments of any order (positive or negative) passes to the
limit in probability at two. A factor which converges pointwise is allowed. -/
theorem moment_limit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X c : ℝ → Ω → ℝ} {Y c₀ : Ω → ℝ} {γ₀ s : ℝ} (hγ₀ : γ₀ < 2)
    (hX : ∀ γ ∈ Ioo γ₀ 2, AEMeasurable (fun ω => c γ ω * X γ ω) P)
    (hXY : TendstoInMeasure P X (𝓝[<] (2 : ℝ)) Y)
    (hc : ∀ ω, Tendsto (fun γ => c γ ω) (𝓝[<] (2 : ℝ)) (𝓝 (c₀ ω))) {C : ℝ≥0∞}
    (hb : ∀ γ ∈ Ioo γ₀ 2, ∫⁻ ω, ENNReal.ofReal (c γ ω * X γ ω) ^ s ∂P ≤ C) :
    ∫⁻ ω, ENNReal.ofReal (c₀ ω * Y ω) ^ s ∂P ≤ C := by
  obtain ⟨g, hg, hae⟩ := hXY.exists_seq_tendsto_ae'
  have hev : ∀ᶠ n in atTop, g n ∈ Ioo γ₀ 2 := hg.eventually (Ioo_mem_nhdsLT hγ₀)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  have hlim : ∀ᵐ ω ∂P, ENNReal.ofReal (c₀ ω * Y ω) ^ s =
      liminf (fun n => ENNReal.ofReal (c (g (n + N)) ω * X (g (n + N)) ω) ^ s) atTop := by
    filter_upwards [hae] with ω hω
    have h1 := (((hc ω).comp hg).mul hω).comp (tendsto_add_atTop_nat N)
    exact (((ENNReal.continuous_rpow_const (y := s)).tendsto _).comp
      ((ENNReal.continuous_ofReal.tendsto _).comp h1)).liminf_eq.symm
  rw [lintegral_congr_ae hlim]
  have hm : ∀ n, g (n + N) ∈ Ioo γ₀ 2 := fun n => hN _ (Nat.le_add_left _ _)
  refine (lintegral_liminf_le' fun n => (hX _ (hm n)).ennreal_ofReal.pow_const s).trans ?_
  exact liminf_le_of_frequently_le' (Frequently.of_forall fun n => hb _ (hm n))

/-- A positive limit in probability gives uniformly small lower tails. -/
theorem lower_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X : ℝ → Ω → ℝ} {Y : Ω → ℝ} (hY : AEMeasurable Y P) (h0 : ∀ᵐ ω ∂P, 0 < Y ω)
    (hXY : TendstoInMeasure P X (𝓝[<] (2 : ℝ)) Y) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ γ₀ δ : ℝ, γ₀ < 2 ∧ 0 < δ ∧ ∀ γ ∈ Ioo γ₀ 2, P {ω | X γ ω < δ} ≤ ε := by
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  have he : P (⋂ n : ℕ, {ω | Y ω < 2 * ((n : ℝ) + 1)⁻¹}) = 0 := by
    refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 h0)
    intro hpos
    have ht : Tendsto (fun n : ℕ => 2 * ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
      simpa using this
    obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds hpos)).exists
    exact lt_asymm hn (mem_iInter.1 hω n)
  have ht := tendsto_measure_iInter_atTop
    (fun n : ℕ => nullMeasurableSet_lt hY (aemeasurable_const (b := 2 * ((n : ℝ) + 1)⁻¹)))
    (fun n m hnm ω hω => lt_of_lt_of_le (show Y ω < 2 * ((m : ℝ) + 1)⁻¹ from hω) (by
      have : (n : ℝ) ≤ m := by exact_mod_cast hnm
      gcongr)) ⟨0, measure_ne_top P _⟩
  rw [he] at ht
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds hε2)).exists
  set δ : ℝ := ((n : ℝ) + 1)⁻¹ with hδ
  have hδ0 : 0 < δ := by positivity
  have hc := (tendstoInMeasure_iff_norm.1 hXY δ hδ0).eventually (gt_mem_nhds hε2)
  obtain ⟨γ₀, hγ₀, hγ⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' (by norm_num : (1 : ℝ) < 2)).1 hc
  refine ⟨γ₀, δ, hγ₀, hδ0, fun γ hγ' => ?_⟩
  have hsub : {ω | X γ ω < δ} ⊆ {ω | Y ω < 2 * δ} ∪ {ω | δ ≤ ‖X γ ω - Y ω‖} := by
    intro ω hω
    have hω' : X γ ω < δ := hω
    by_cases hy : Y ω < 2 * δ
    · exact Or.inl hy
    · right
      change δ ≤ ‖X γ ω - Y ω‖
      rw [Real.norm_eq_abs, abs_sub_comm]
      exact le_trans (by linarith [not_lt.1 hy]) (le_abs_self _)
  calc P {ω | X γ ω < δ} ≤ _ := measure_mono hsub
    _ ≤ _ := measure_union_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add hn.le (hγ hγ').le
    _ = ε := ENNReal.add_halves ε

/-- A finite limit in probability gives one uniform upper quantile. -/
theorem upper_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X : ℝ → Ω → ℝ} {Y : Ω → ℝ} (hY : AEMeasurable Y P)
    (hXY : TendstoInMeasure P X (𝓝[<] (2 : ℝ)) Y) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ γ₀ T : ℝ, γ₀ < 2 ∧ 1 ≤ T ∧ ∀ γ ∈ Ioo γ₀ 2, P {ω | T < X γ ω} ≤ ε := by
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  have he : (⋂ n : ℕ, {ω | (n : ℝ) < Y ω}) = ∅ := by
    apply eq_empty_iff_forall_notMem.2
    intro ω hω
    obtain ⟨n, hn⟩ := exists_nat_ge (Y ω)
    exact (not_lt_of_ge hn) (mem_iInter.1 hω n)
  have ht := tendsto_measure_iInter_atTop
    (fun n : ℕ => nullMeasurableSet_lt (aemeasurable_const (b := (n : ℝ))) hY)
    (fun n m hnm ω hω => lt_of_le_of_lt (show (n : ℝ) ≤ m by exact_mod_cast hnm) hω)
    ⟨0, measure_ne_top P _⟩
  rw [he, measure_empty] at ht
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds hε2)).exists
  have hc := (tendstoInMeasure_iff_norm.1 hXY 1 zero_lt_one).eventually (gt_mem_nhds hε2)
  obtain ⟨γ₀, hγ₀, hγ⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' (by norm_num : (1 : ℝ) < 2)).1 hc
  refine ⟨γ₀, n + 1, hγ₀, by simp, fun γ hγ' => ?_⟩
  have hsub : {ω | (n : ℝ) + 1 < X γ ω} ⊆
      {ω | (n : ℝ) < Y ω} ∪ {ω | 1 ≤ ‖X γ ω - Y ω‖} := by
    intro ω hω
    have hω' : (n : ℝ) + 1 < X γ ω := hω
    by_cases hy : (n : ℝ) < Y ω
    · exact Or.inl hy
    · exact Or.inr (le_trans (by linarith) (le_abs_self (X γ ω - Y ω)))
  calc P {ω | (n : ℝ) + 1 < X γ ω} ≤ _ := measure_mono hsub
    _ ≤ _ := measure_union_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add hn.le (hγ hγ').le
    _ = ε := ENNReal.add_halves ε

/-- `(xy)^s ≤ x^{2s} + y^{2s}`: products without independence or Hölder. -/
theorem mul_rpow_le {s : ℝ} (hs : 0 ≤ s) (x y : ℝ≥0∞) :
    (x * y) ^ s ≤ x ^ (2 * s) + y ^ (2 * s) := by
  have h2 : ∀ z : ℝ≥0∞, z ^ (2 * s) = (z * z) ^ s := fun z => by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hs, ← ENNReal.rpow_add_of_nonneg _ _ hs hs]
    congr 1; ring
  rcases le_total x y with h | h
  · exact (ENNReal.rpow_le_rpow (mul_le_mul_left h y) hs).trans ((h2 y).ge.trans le_add_self)
  · exact (ENNReal.rpow_le_rpow (mul_le_mul_right h x) hs).trans ((h2 x).ge.trans le_self_add)

/-- The same for negative powers: `X ≥ e^{-M} Y`. -/
theorem neg_rpow_le {p M : ℝ} (hp : 0 < p) {X Y : ℝ≥0∞}
    (h : ENNReal.ofReal (Real.exp (-M)) * Y ≤ X) :
    X ^ (-p) ≤ ENNReal.ofReal (Real.exp (2 * p * M)) + Y ^ (-(2 * p)) := by
  rcases eq_or_ne Y 0 with rfl | hY
  · rw [ENNReal.zero_rpow_of_neg (by linarith)]; simp
  · calc X ^ (-p) ≤ (ENNReal.ofReal (Real.exp (-M)) * Y) ^ (-p) := neg_antitone hp h
      _ = ENNReal.ofReal (Real.exp (p * M)) * Y ^ (-p) := by
          rw [ENNReal.mul_rpow_of_ne_zero (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' hY,
            ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
          congr 3; ring
      _ = (ENNReal.ofReal (Real.exp (p * M)) * Y ^ (-p)) ^ (1 : ℝ) := (ENNReal.rpow_one _).symm
      _ ≤ _ := mul_rpow_le zero_le_one _ _
      _ = _ := by
          rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul, ← ENNReal.rpow_mul]
          congr 3 <;> ring_nf

end CriticalFK.P93
