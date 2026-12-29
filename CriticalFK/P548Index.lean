import CriticalFK.P524Extraction
import CriticalFK.P524Growth
import CriticalFK.P524Backward
import CriticalFK.P70Units
import CriticalFK.I01DefsSurface

/-! P548: a rigid ordinary extraction along every sequence of dyadic sizes, with bounds for its factor which are
chosen first; and the choice of sizes along which the perimeter is a convergent multiple of a power of two. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal
namespace CriticalFK.P548
open I01

/-- All late sizes pass the tests and all backward limits are comparable, so backward ratios are bounded. -/
theorem boundedBackward (hb : U9_6b) (hc : U9_6c) {e : QuantileLevels} (he : e.Positive) {ξ : Ioi (0 : ℝ)}
    {D : ST2.DGMetric} (hD : ST2.IsCriticalDG ξ D) {j : ℕ → ℕ} (hj : Tendsto j atTop atTop) :
    P524.BoundedBackward (quantileSequence e) ξ.val j := by
  have hξ : 0 < ξ.val := ξ.property
  obtain ⟨M, d, slack, hM, hd, hs, hse, ht⟩ := hc e he ξ D hD
  obtain ⟨m, J, hm, hJ⟩ := ht (ξ.val / 2) (by linarith) (by linarith)
  obtain ⟨L, hL, hlim⟩ := hb e he ξ D hD (ξ.val / 2) M d slack (by linarith) (by linarith) hM hd hs hse m hm
  have ha : ∀ n, 0 < quantileSequence e n := fun n => S18.A_pos ..
  refine ⟨L ^ 2 + 1, by positivity, fun i => ?_⟩
  by_contra hn
  have hbad : ∃ᶠ k in atTop, ¬ quantileSequence e (j k - i) / quantileSequence e (j k) ≤
      (L ^ 2 + 1) * S18.weight ξ.val i := by simpa only [Filter.Frequently, not_not] using hn
  obtain ⟨s, hs', hbad⟩ := extraction_of_frequently_atTop hbad
  have hjs : Tendsto (j ∘ s) atTop atTop := hj.comp hs'.tendsto_atTop
  obtain ⟨t, r, ht', hr, h0, hrl, hmem⟩ := P524.backward_limit_exists (ξ := ξ.val) ha hM hjs (fun i =>
    ((hjs.eventually (eventually_ge_atTop (J + i)))).mono fun k hk =>
      ⟨by change i ≤ (j ∘ s) k; omega, hJ _ (by change J ≤ (j ∘ s) k - i; omega)⟩)
  have hle : r i ≤ L ^ 2 := by simpa [h0] using ((hlim r hmem).2.2.2 i 0).2
  have hw : 0 < S18.weight ξ.val i := by unfold S18.weight; positivity
  have hge : L ^ 2 + 1 ≤ r i := by
    refine ge_of_tendsto (hrl i) (Eventually.of_forall fun k => ?_)
    have h1 := not_le.1 (hbad (t k))
    have h2 := ha ((j ∘ s) (t k))
    change L ^ 2 + 1 ≤ quantileSequence e (j (s (t k)) - i) / (quantileSequence e (j (s (t k))) * S18.weight ξ.val i)
    rw [← div_div, le_div_iff₀ hw]
    exact h1.le
  linarith

/-- Along every sequence of dyadic sizes there is a rigid ordinary extraction in the units A, and the bounds for
its factor depend on nothing but the metric. -/
theorem rigid_ordinary (hex : OrdinaryExtractionExists) (h98 : L9_8) (h97 : P9_7) (hb : U9_6b) (hc : U9_6c)
    (h13 : E9_13_actual) {ξ : Ioi (0 : ℝ)} {D : ST2.DGMetric} (hD : ST2.IsCriticalDG ξ D)
    (hF : P524.FiniteUpper fixedLevels ξ D) :
    ∃ lo hi : ℝ≥0, 0 < lo ∧ lo ≤ hi ∧ ∀ j : ℕ → ℕ, StrictMono j →
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (z : OrdinaryExtractions Ω) (r : ℕ → ℕ) (a : ℝ≥0),
        StrictMono r ∧ z.val.index = j ∘ r ∧ z.val.unit = A ∘ j ∘ r ∧ lo ≤ a ∧ a ≤ hi ∧
          (z.val.comparison ξ D).Rigid a := by
  obtain ⟨d₀, D₀, d₁, hd₀, hdD, hd₁, h⟩ := h98.2 fixedLevels fixedLevels_positive ξ D hD
  have hD₀ : 0 < D₀ := hd₀.trans hdD
  refine ⟨(1 / D₀).toNNReal, (1 / d₀).toNNReal, Real.toNNReal_pos.2 (by positivity),
    Real.toNNReal_le_toNNReal (one_div_le_one_div_of_le hd₀ hdD.le), fun j hj => ?_⟩
  obtain ⟨Ω, m, x, r, hr, hi, hu, hx, ht⟩ := hex j (A ∘ j) hj fun n => S18.A_pos ..
  let z : OrdinaryExtractions Ω := ⟨x, hx, ht⟩
  have hden : (z.val.passage ξ.val 0).denominator = fun k => quantileSequence fixedLevels (z.val.index k) := by
    funext k
    change x.unit k * S18.weight ξ.val 0 = A (x.index k)
    simp only [hu, hi, Function.comp_apply, S18.weight_zero, mul_one]
  have hdiv : (z.val.passage ξ.val 0).DivergingUnits := by
    rw [S17.PassageData.DivergingUnits, hden]
    have h1 := (h13 ξ D hD).2.comp (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℝ) < 2))
    have h2 : (S18.scale A ∘ fun n : ℕ => (2 : ℝ) ^ n) = A := by
      funext n
      change A (S18.dyadicIndex ((2 : ℝ) ^ n)) = A n
      congr 1
      have h3 : Real.log ((2 : ℝ) ^ n) / Real.log 2 = n := by
        rw [Real.log_pow, mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne']
      rw [S18.dyadicIndex, h3, Int.floor_natCast, Int.toNat_natCast]
    rw [h2] at h1
    exact h1.comp hx.1.tendsto_atTop
  have hC := hF Ω z hdiv hden (boundedBackward hb hc fixedLevels_positive hD hx.1.tendsto_atTop)
  obtain ⟨h1, h2, -⟩ := h Ω z hdiv hC hden
  obtain ⟨a, ha, hrig⟩ := h97 ξ D hD Ω z hdiv
    ((ENNReal.ofReal_pos.2 (by positivity)).trans_le h1) hC
  have hCa : (z.val.comparison ξ D).C 0 = a := (hrig 0).1
  have h1' : ENNReal.ofReal (1 / D₀) ≤ (z.val.comparison ξ D).C 0 := h1
  have h2' : (z.val.comparison ξ D).C 0 ≤ ENNReal.ofReal (1 / d₀) := h2
  rw [hCa] at h1' h2'
  exact ⟨Ω, m, z, r, a, hr, hi, hu, ENNReal.coe_le_coe.1 h1', ENNReal.coe_le_coe.1 h2', hrig⟩

/-- Sizes along which the dyadic indices increase and the perimeter is a convergent multiple of the power of two. -/
theorem exists_sizes {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) :
    ∃ (r : ℕ → ℕ) (ρ : ℝ), StrictMono r ∧ 1 ≤ ρ ∧ ρ ≤ 2 ∧
      StrictMono (fun k => S18.dyadicIndex (S03.B (n (r k) + 1))) ∧
      Tendsto (fun k => unitScale (n (r k)) / (2 : ℝ) ^ S18.dyadicIndex (S03.B (n (r k) + 1))) atTop (𝓝 ρ) := by
  have hB : Tendsto (fun k => S03.B (n k + 1)) atTop atTop :=
    P70.B_tendsto.comp ((tendsto_add_atTop_nat 1).comp hn)
  obtain ⟨r₁, hr₁, h1⟩ := strictMono_subseq_of_tendsto_atTop (P381.dyadicIndex_tendsto.comp hB)
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hB.comp hr₁.tendsto_atTop).eventually (eventually_ge_atTop 2))
  let r₂ : ℕ → ℕ := fun k => r₁ (k + N)
  have hr₂ : StrictMono r₂ := fun a b h => hr₁ (by omega)
  have h2 : ∀ k, 2 ≤ S03.B (n (r₂ k) + 1) := fun k => hN (k + N) (by omega)
  have hu : ∀ k, unitScale (n (r₂ k)) = S03.B (n (r₂ k) + 1) := fun k => max_eq_right (h2 k)
  let q : ℕ → ℝ := fun k => unitScale (n (r₂ k)) / (2 : ℝ) ^ S18.dyadicIndex (S03.B (n (r₂ k) + 1))
  have hq : ∀ k, q k ∈ Icc (1 : ℝ) 2 := fun k => by
    obtain ⟨h3, h4⟩ := P381.dyadicIndex_bounds (one_le_two.trans (h2 k))
    have hp : (0 : ℝ) < 2 ^ S18.dyadicIndex (S03.B (n (r₂ k) + 1)) := by positivity
    have hB0 : 0 < S03.B (n (r₂ k) + 1) := two_pos.trans_le (h2 k)
    rw [Real.le_logb_iff_rpow_le one_lt_two hB0, Real.rpow_natCast] at h3
    rw [Real.logb_lt_iff_lt_rpow one_lt_two hB0, Real.rpow_add two_pos, Real.rpow_natCast, Real.rpow_one] at h4
    simp only [q, hu]
    exact ⟨(one_le_div hp).2 h3, (div_le_iff₀ hp).2 (by linarith)⟩
  obtain ⟨ρ, hρ, s, hs, hlim⟩ := isCompact_Icc.tendsto_subseq hq
  refine ⟨r₂ ∘ s, ρ, hr₂.comp hs, hρ.1, hρ.2, fun a b h => h1 ?_, hlim⟩
  have := hs h
  change s a + N < s b + N
  omega

end CriticalFK.P548
