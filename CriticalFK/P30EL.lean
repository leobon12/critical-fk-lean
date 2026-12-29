import CriticalFK.S15DefsExtremal
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! P30: elementary facts on the variational definition of extremal length. -/

noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal
namespace CriticalFK.P30
open CriticalFK.S15

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

theorem extremalLength_anti (A : Measure X) {Γ Δ : Set (Curve X)} (h : Γ ⊆ Δ) :
    extremalLength A Δ ≤ extremalLength A Γ := by
  refine iSup₂_mono fun ρ _ => ?_
  gcongr ?_ ^ 2 / _
  exact biInf_mono h

theorem extremalLength_empty (A : Measure X) (h : ∃ ρ, AdmissibleDensity A ρ) :
    extremalLength A ∅ = ∞ := by
  obtain ⟨ρ, hρ⟩ := h
  rw [extremalLength, eq_top_iff]
  refine le_trans ?_ (le_iSup₂ (α := ℝ≥0∞) ρ hρ)
  simp [ENNReal.top_div_of_ne_top hρ.2.2.ne]

theorem lineIntegral_mono {ρ σ : X → ℝ≥0∞} (h : ∀ x, ρ x ≤ σ x) (γ : Curve X) :
    lineIntegral ρ γ ≤ lineIntegral σ γ := lintegral_mono h

theorem lineIntegral_congr_on {ρ σ : X → ℝ≥0∞} {γ : Curve X} {U : Set X}
    (hU : arcMeasure γ Uᶜ = 0) (h : ∀ x ∈ U, ρ x = σ x) :
    lineIntegral ρ γ = lineIntegral σ γ := by
  refine lintegral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.2 hU] with x hx
  exact h x (not_notMem.1 hx)

/-- A density of small energy and large crossing length bounds the extremal length from below; the
density may vanish almost everywhere. -/
theorem le_extremalLength {A : Measure X} (hA : ∃ ρ, AdmissibleDensity A ρ) {Γ : Set (Curve X)}
    {ρ : X → ℝ≥0∞} (hρ : Measurable ρ) {E ℓ : ℝ≥0∞} (hE : E ≠ 0) (hE' : E ≠ ∞)
    (he : energy A ρ ≤ E) (hℓ : ∀ γ ∈ Γ, ℓ ≤ lineIntegral ρ γ) :
    ℓ ^ 2 / E ≤ extremalLength A Γ := by
  have main : ∀ τ : X → ℝ≥0∞, Measurable τ → (∀ x, ρ x ≤ τ x) → energy A τ ≠ 0 →
      energy A τ ≤ E → ℓ ^ 2 / E ≤ extremalLength A Γ := by
    intro τ hτ h1 h2 h3
    refine le_trans ?_ (le_iSup₂ (α := ℝ≥0∞) τ
      ⟨hτ, pos_iff_ne_zero.2 h2, h3.trans_lt (lt_top_iff_ne_top.2 hE')⟩)
    gcongr
    exact le_iInf₂ fun γ hγ => (hℓ γ hγ).trans (lineIntegral_mono h1 γ)
  by_cases h0 : energy A ρ = 0
  · obtain ⟨ρ₀, h₀, h₁, h₂⟩ := hA
    have hz : ρ =ᵐ[A] 0 := by
      have := (lintegral_eq_zero_iff (hρ.pow_const 2)).1 h0
      filter_upwards [this] with x hx
      simpa using hx
    obtain ⟨ε, hε, hle⟩ : ∃ ε : ℝ≥0∞, ε ≠ 0 ∧ ε ^ 2 * energy A ρ₀ ≤ E := by
      refine ⟨min 1 (E / energy A ρ₀), ?_, ?_⟩
      · exact (lt_min one_pos (ENNReal.div_pos hE h₂.ne)).ne'
      · calc _ ≤ (E / energy A ρ₀) * energy A ρ₀ := by
              gcongr
              rw [pow_two]
              calc _ ≤ 1 * min 1 (E / energy A ρ₀) := by gcongr; exact min_le_left _ _
                _ ≤ _ := by rw [one_mul]; exact min_le_right _ _
          _ ≤ E := (ENNReal.div_mul_cancel h₁.ne' h₂.ne).le
    have he2 : energy A (fun x => ρ x + ε * ρ₀ x) = ε ^ 2 * energy A ρ₀ := by
      rw [energy, energy, ← lintegral_const_mul _ (h₀.pow_const 2)]
      refine lintegral_congr_ae ?_
      filter_upwards [hz] with x hx
      simp only [Pi.zero_apply] at hx
      rw [hx, zero_add, mul_pow]
    refine main (fun x => ρ x + ε * ρ₀ x) (hρ.add (h₀.const_mul ε)) (fun x => le_self_add) ?_ ?_
    · rw [he2]; exact mul_ne_zero (pow_ne_zero 2 hε) h₁.ne'
    · rw [he2]; exact hle
  · exact main ρ hρ (fun _ => le_rfl) h0 he

/-- An upper bound of extremal length is checked on admissible densities. -/
theorem extremalLength_le {A : Measure X} {Γ : Set (Curve X)} {C : ℝ≥0∞}
    (h : ∀ ρ, AdmissibleDensity A ρ → (⨅ γ ∈ Γ, lineIntegral ρ γ) ^ 2 ≤ C * energy A ρ) :
    extremalLength A Γ ≤ C :=
  iSup₂_le fun ρ hρ => ENNReal.div_le_of_le_mul (h ρ hρ)

theorem extremalLength_eq_zero_of_no_density {A : Measure X} (Γ : Set (Curve X))
    (h : ¬ ∃ ρ, AdmissibleDensity A ρ) : extremalLength A Γ = 0 := by
  refine le_antisymm (iSup₂_le fun ρ hρ => absurd ⟨ρ, hρ⟩ h) zero_le

/-- Comparison of two families by comparison of the arclength measures. -/
theorem extremalLength_le_of_arcMeasure_le {A : Measure X} {Γ Δ : Set (Curve X)}
    (h : ∀ γ ∈ Γ, ∃ η ∈ Δ, arcMeasure η ≤ arcMeasure γ) :
    extremalLength A Δ ≤ extremalLength A Γ := by
  refine iSup₂_mono fun ρ _ => ?_
  gcongr ?_ ^ 2 / _
  refine le_iInf₂ fun γ hγ => ?_
  obtain ⟨η, hη, hle⟩ := h γ hγ
  exact (iInf₂_le η hη).trans (lintegral_mono' hle le_rfl)

/-- The series law, from comparison of the arclength measures. -/
theorem series_of_arcMeasure_le {A : Measure X} {m : ℕ} {U : Fin m → Set X}
    {Δ : Fin m → Set (Curve X)} {Γ : Set (Curve X)}
    (hU : ∀ i, MeasurableSet (U i)) (hd : ∀ i j, i ≠ j → Disjoint (U i) (U j))
    (hΔ : ∀ i, ∀ γ ∈ Δ i, arcMeasure γ (U i)ᶜ = 0)
    (hΓ : ∀ i, ∀ γ ∈ Γ, ∃ η ∈ Δ i, arcMeasure η ≤ arcMeasure γ) :
    ∑ i, extremalLength A (Δ i) ≤ extremalLength A Γ := by
  by_cases hA : ∃ ρ, AdmissibleDensity A ρ
  swap
  · rw [Finset.sum_eq_zero fun i _ => extremalLength_eq_zero_of_no_density _ hA]; exact zero_le
  -- finite lower bounds with finite densities
  have key : ∀ i, ∀ c : ℝ≥0∞, c < extremalLength A (Δ i) → c ≠ 0 →
      ∃ ρ : X → ℝ≥0∞, Measurable ρ ∧ (∀ x ∉ U i, ρ x = 0) ∧ energy A ρ ≤ c ∧
        ∀ γ ∈ Δ i, c ≤ lineIntegral ρ γ := by
    intro i c hc hc0
    have hct : c ≠ ∞ := hc.ne_top
    simp only [extremalLength, lt_iSup_iff] at hc
    obtain ⟨ρ, ⟨h1, h2, h3⟩, h4⟩ := hc
    set L := ⨅ γ ∈ Δ i, lineIntegral ρ γ
    -- a finite length below L with square above c·E
    have h5 : c * energy A ρ < L ^ 2 :=
      (ENNReal.lt_div_iff_mul_lt (Or.inl h2.ne') (Or.inl h3.ne)).1 h4
    obtain ⟨ℓ, hℓL, hℓt, hℓ⟩ : ∃ ℓ, ℓ ≤ L ∧ ℓ ≠ ∞ ∧ c * energy A ρ ≤ ℓ ^ 2 := by
      by_cases hL : L = ∞
      · refine ⟨c * energy A ρ + 1, by rw [hL]; exact le_top,
          ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top hct h3.ne, ENNReal.one_ne_top⟩, ?_⟩
        rw [pow_two]
        calc c * energy A ρ ≤ (c * energy A ρ + 1) * 1 := by rw [mul_one]; exact le_self_add
          _ ≤ _ := by gcongr; exact le_add_self
      · exact ⟨L, le_rfl, hL, h5.le⟩
    have hℓ0 : ℓ ≠ 0 := by
      rintro rfl
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, nonpos_iff_eq_zero,
        mul_eq_zero] at hℓ
      exact hℓ.elim hc0 h2.ne'
    refine ⟨(U i).indicator fun x => c / ℓ * ρ x, (h1.const_mul _).indicator (hU i),
      fun x hx => indicator_of_notMem hx _, ?_, fun γ hγ => ?_⟩
    · calc energy A ((U i).indicator fun x => c / ℓ * ρ x)
          ≤ energy A (fun x => c / ℓ * ρ x) :=
            lintegral_mono fun x => pow_le_pow_left' (indicator_le_self _ _ x) 2
        _ = (c / ℓ) ^ 2 * energy A ρ := by
            simp only [energy, mul_pow]; rw [lintegral_const_mul _ (h1.pow_const 2)]
        _ = c / ℓ ^ 2 * (c * energy A ρ) := by
            rw [div_eq_mul_inv, div_eq_mul_inv, mul_pow, ENNReal.inv_pow]; ring
        _ ≤ c / ℓ ^ 2 * ℓ ^ 2 := by gcongr
        _ ≤ c := (ENNReal.div_mul_cancel (pow_ne_zero 2 hℓ0) (ENNReal.pow_ne_top hℓt)).le
    · have e1 : lineIntegral ((U i).indicator fun x => c / ℓ * ρ x) γ =
          c / ℓ * lineIntegral ρ γ := by
        rw [lineIntegral_congr_on (hΔ i γ hγ) (fun x hx => indicator_of_mem hx _),
          lineIntegral, lintegral_const_mul _ h1]; rfl
      rw [e1]
      calc c = c / ℓ * ℓ := (ENNReal.div_mul_cancel hℓ0 hℓt).symm
        _ ≤ _ := by gcongr; exact hℓL.trans (iInf₂_le γ hγ)
  -- the sum of lower bounds
  have sum_le : ∀ c : Fin m → ℝ≥0∞, (∀ i, c i = 0 ∨ c i < extremalLength A (Δ i)) →
      ∑ i, c i ≤ extremalLength A Γ := by
    intro c hc
    have h1 : ∀ i, ∃ ρ : X → ℝ≥0∞, Measurable ρ ∧ (∀ x ∉ U i, ρ x = 0) ∧ energy A ρ ≤ c i ∧
        ∀ γ ∈ Δ i, c i ≤ lineIntegral ρ γ := by
      intro i
      by_cases h0 : c i = 0
      · exact ⟨fun _ => 0, measurable_const, fun _ _ => rfl, by simp, by simp [h0]⟩
      · exact key i (c i) ((hc i).resolve_left h0) h0
    choose ρ hm hs he hl using h1
    have hct : ∑ i, c i ≠ ∞ := by
      refine (ENNReal.sum_lt_top.2 fun i _ => ?_).ne
      rcases hc i with h | h
      · rw [h]; exact ENNReal.zero_lt_top
      · exact h.trans_le le_top
    by_cases h0 : ∑ i, c i = 0
    · rw [h0]; exact zero_le
    have hsq : ∀ x, (∑ i, ρ i x) ^ 2 = ∑ i, ρ i x ^ 2 := by
      intro x
      by_cases hx : ∃ i, x ∈ U i
      · obtain ⟨i, hi⟩ := hx
        have hz : ∀ j ≠ i, ρ j x = 0 := fun j hj =>
          hs j x fun h => disjoint_left.1 (hd j i hj) h hi
        rw [Finset.sum_eq_single i (fun j _ hj => hz j hj) (by simp),
          Finset.sum_eq_single i (fun j _ hj => by rw [hz j hj]; simp) (by simp)]
      · have hz : ∀ j, ρ j x = 0 := fun j => hs j x fun h => hx ⟨j, h⟩
        simp [hz]
    have hE : energy A (fun x => ∑ i, ρ i x) ≤ ∑ i, c i := by
      simp only [energy, hsq]
      rw [lintegral_finsetSum _ fun i _ => (hm i).pow_const 2]
      exact Finset.sum_le_sum fun i _ => he i
    have := le_extremalLength (Γ := Γ) hA (Finset.measurable_sum _ fun i _ => hm i) h0 hct hE
      (ℓ := ∑ i, c i) (fun γ hγ => by
        rw [lineIntegral, lintegral_finsetSum _ fun i _ => hm i]
        refine Finset.sum_le_sum fun i _ => ?_
        obtain ⟨η, hη, hle⟩ := hΓ i γ hγ
        exact (hl i η hη).trans (lintegral_mono' hle le_rfl))
    rwa [pow_two, ENNReal.mul_div_cancel_right h0 hct] at this
  have hseq : ∀ i, ∃ u : ℕ → ℝ≥0∞, (∀ n, u n = 0 ∨ u n < extremalLength A (Δ i)) ∧
      Tendsto u atTop (𝓝 (extremalLength A (Δ i))) := by
    intro i
    by_cases h0 : extremalLength A (Δ i) = 0
    · exact ⟨fun _ => 0, fun _ => Or.inl rfl, by rw [h0]; exact tendsto_const_nhds⟩
    · obtain ⟨u, -, h2, h3⟩ := exists_seq_strictMono_tendsto' (pos_iff_ne_zero.2 h0)
      exact ⟨u, fun n => Or.inr (h2 n).2, h3⟩
  choose u hu1 hu2 using hseq
  exact le_of_tendsto' (tendsto_finsetSum Finset.univ fun i _ => hu2 i)
    fun n => sum_le (fun i => u i n) fun i => hu1 i n

end CriticalFK.P30
