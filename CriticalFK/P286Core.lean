import CriticalFK.P286Walk

/-! P286, 7: from the comparison of masses to the equality of two measures. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open MoT.POIA (nexp nexp_le_one measurable_nexp nexp_eq_zero nexp_ne_top)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P286

variable {Ω D : Type} [MeasurableSpace Ω] [MeasurableSpace D]
variable {P : Measure Ω} {ℓ : D → ℝ≥0∞} {X : Ω → D} {U V : ℝ → Ω → D}

/-- **Comparison.** -/
theorem Walk.compare (w : Walk P ℓ X U V) {A : ℕ → ℝ → D → ℝ≥0∞} (hA : ∀ n, Measurable (Function.uncurry (A n)))
    (hV : ∀ n, ∀ u : ℝ, 0 ≤ u → ∀ᵐ ω ∂P, ∀ T : ℝ, 0 < T → A n ((ℓ (U u ω)).toReal + T) (X ω) = A n T (V u ω))
    {s : ℝ} {k : D → D} (hk : Measurable k) (hkU : ∀ u : ℝ, 0 ≤ u → ∀ᵐ ω ∂P, ENNReal.ofReal s ≤ ℓ (U u ω) → k (X ω) = k (U u ω))
    {h : D → ℝ≥0∞} (hh : Measurable h) (h1 : ∀ x, h x ≤ 1) {A₀ ρ : ℝ≥0∞} (hA0 : A₀ ≠ ⊤)
    (l1 : A₀ ≤ liminf (fun n => ∫⁻ ω, zet (A n) 0 (X ω) ∂P) atTop)
    (l2 : Tendsto (fun n => ∫⁻ ω, h (k (X ω)) * zet (A n) s (X ω) ∂P) atTop (𝓝 ρ)) :
    beyond P ℓ U (ENNReal.ofReal s) (fun x => h (k x)) * A₀ ≤ green P ℓ U * ρ := by
  have key : ∀ ε : ℝ, 0 < ε → crossing P ℓ U ε (ENNReal.ofReal s) (fun x => h (k x)) * A₀ ≤ ρ := fun ε hε => by
    refine ENNReal.mul_le_of_forall_lt fun c hc a ha => ?_
    have h2 : ∀ᶠ n in atTop, a < ∫⁻ ω, zet (A n) 0 (X ω) ∂P := eventually_lt_of_lt_liminf (ha.trans_le l1)
    refine ge_of_tendsto l2 (h2.mono fun n hn => ?_)
    exact (mul_le_mul' hc.le hn.le).trans (w.lower (hA n) (hV n) hk hkU hh hε)
  have key2 : ∀ ε : ℝ, 0 < ε → beyond P ℓ U (ENNReal.ofReal s) (fun x => h (k x)) * A₀ ≤ ENNReal.ofReal ε * A₀ + green P ℓ U * ρ := fun ε hε =>
    calc _ ≤ (ENNReal.ofReal ε + crossing P ℓ U ε (ENNReal.ofReal s) (fun x => h (k x)) * green P ℓ U) * A₀ :=
          mul_le_mul_left (w.upper hk hkU hh h1 hε) _
      _ = ENNReal.ofReal ε * A₀ + green P ℓ U * (crossing P ℓ U ε (ENNReal.ofReal s) (fun x => h (k x)) * A₀) := by ring
      _ ≤ _ := by gcongr; exact key ε hε
  have l3 : Tendsto (fun ε : ℝ => ENNReal.ofReal ε * A₀ + green P ℓ U * ρ) (𝓝[>] 0) (𝓝 (0 * A₀ + green P ℓ U * ρ)) := by
    refine Tendsto.add_const _ (ENNReal.Tendsto.mul_const ?_ (Or.inr hA0))
    have := ENNReal.continuous_ofReal.tendsto 0
    rw [ENNReal.ofReal_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  rw [zero_mul, zero_add] at l3
  exact ge_of_tendsto l3 (eventually_mem_nhdsWithin.mono fun ε hε => key2 ε hε)

/-- Two finite measures on a product with the same mass, one below the other on rectangles. -/
theorem eq_of_rect {C₁ C₂ : Type} [MeasurableSpace C₁] [MeasurableSpace C₂] {μ ν : Measure (C₁ × C₂)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hu : μ univ = ν univ) (h : ∀ B₁ B₂, MeasurableSet B₁ → MeasurableSet B₂ → μ (B₁ ×ˢ B₂) ≤ ν (B₁ ×ˢ B₂)) : μ = ν := by
  refine Measure.ext_prod fun {B₁ B₂} h1 h2 => le_antisymm (h B₁ B₂ h1 h2) ?_
  have hd : ∀ ρ : Measure (C₁ × C₂), ρ univ = ρ (B₁ ×ˢ B₂) + (ρ (B₁ᶜ ×ˢ univ) + ρ (B₁ ×ˢ B₂ᶜ)) := fun ρ => by
    rw [← measure_union (Set.disjoint_left.2 fun x a b => a.1 b.1) (h1.prod h2.compl), ← measure_union
      (Set.disjoint_left.2 fun x a b => b.elim (fun b => b.1 a.1) fun b => b.2 a.2) ((h1.compl.prod MeasurableSet.univ).union (h1.prod h2.compl))]
    congr 1; ext x
    simp only [mem_univ, mem_union, mem_prod, mem_compl_iff, and_true]
    by_cases a : x.1 ∈ B₁ <;> by_cases b : x.2 ∈ B₂ <;> simp [a, b]
  have e := (hd μ).symm.trans (hu.trans (hd ν))
  have l : μ (B₁ᶜ ×ˢ univ) + μ (B₁ ×ˢ B₂ᶜ) ≤ ν (B₁ᶜ ×ˢ univ) + ν (B₁ ×ˢ B₂ᶜ) :=
    add_le_add (h _ _ h1.compl MeasurableSet.univ) (h _ _ h1 h2.compl)
  have hf : ν (B₁ᶜ ×ˢ univ) + ν (B₁ ×ˢ B₂ᶜ) ≠ ⊤ := ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, measure_ne_top _ _⟩
  refine (ENNReal.add_le_add_iff_right hf).1 ?_
  rw [← e]
  gcongr

/-! ## The information in the parts below the levels -/

/-- The sets "the length is more than `q`, and the part below `q` is in `B`". -/
def evs (ℓ : D → ℝ≥0∞) (k : ℝ → D → D) : Set (Set D) :=
  {S | ∃ q : ℚ, 0 < q ∧ ∃ B, MeasurableSet B ∧ S = {x | ENNReal.ofReal q < ℓ x ∧ k q x ∈ B}}

def info (ℓ : D → ℝ≥0∞) (k : ℝ → D → D) : MeasurableSpace D := MeasurableSpace.generateFrom (evs ℓ k)

theorem meas_ev (hℓ : Measurable ℓ) {k : ℝ → D → D} (hk : ∀ q, Measurable (k q)) (q : ℝ) {B : Set D} (hB : MeasurableSet B) :
    MeasurableSet {x | ENNReal.ofReal q < ℓ x ∧ k q x ∈ B} := (measurableSet_lt measurable_const hℓ).inter (hk q hB)

theorem info_le (hℓ : Measurable ℓ) {k : ℝ → D → D} (hk : ∀ q, Measurable (k q)) : info ℓ k ≤ ‹MeasurableSpace D› := by
  refine MeasurableSpace.generateFrom_le ?_
  rintro _ ⟨q, -, B, hB, rfl⟩
  exact meas_ev hℓ hk q hB

/-- **Uniqueness.** Two finite measures which agree on these events integrate all functions equally, if the point is a function of this
information. -/
theorem unique (hℓ : Measurable ℓ) {k : ℝ → D → D} (hk : ∀ q, Measurable (k q)) (hkk : ∀ q t : ℝ, q ≤ t → ∀ x, k q (k t x) = k q x)
    {μ ν : Measure D} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hu : μ univ = ν univ)
    (h : ∀ q : ℚ, 0 < q → ∀ B, MeasurableSet B → μ {x | ENNReal.ofReal q < ℓ x ∧ k q x ∈ B} = ν {x | ENNReal.ofReal q < ℓ x ∧ k q x ∈ B})
    {J : D → D} (hJ : Measurable[info ℓ k] J) (h1 : ∀ᵐ x ∂μ, J x = x) (h2 : ∀ᵐ x ∂ν, J x = x) : μ = ν := by
  have hle := info_le hℓ hk
  have ht : μ.trim hle = ν.trim hle := by
    have : IsFiniteMeasure (μ.trim hle) := isFiniteMeasure_trim hle
    refine @ext_of_generate_finite D (info ℓ k) _ _ (evs ℓ k) rfl ?_ _ ?_ ?_
    · rintro _ ⟨q, hq, B, hB, rfl⟩ _ ⟨t, ht, C, hC, rfl⟩ -
      rcases le_total q t with hqt | hqt
      · refine ⟨t, ht, k q ⁻¹' B ∩ C, (hk q hB).inter hC, ?_⟩
        ext x
        have hl : ENNReal.ofReal (q : ℝ) ≤ ENNReal.ofReal (t : ℝ) := ENNReal.ofReal_le_ofReal (by exact_mod_cast hqt)
        simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, hkk q t (by exact_mod_cast hqt)]
        exact ⟨fun a => ⟨a.2.1, a.1.2, a.2.2⟩, fun a => ⟨⟨hl.trans_lt a.1, a.2.1⟩, a.1, a.2.2⟩⟩
      · refine ⟨q, hq, B ∩ k t ⁻¹' C, hB.inter (hk t hC), ?_⟩
        ext x
        have hl : ENNReal.ofReal (t : ℝ) ≤ ENNReal.ofReal (q : ℝ) := ENNReal.ofReal_le_ofReal (by exact_mod_cast hqt)
        simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, hkk t q (by exact_mod_cast hqt)]
        exact ⟨fun a => ⟨a.1.1, a.1.2, a.2.2⟩, fun a => ⟨⟨a.1, a.2.1⟩, hl.trans_lt a.1, a.2.2⟩⟩
    · rintro _ ⟨q, hq, B, hB, rfl⟩
      have hm : MeasurableSet[info ℓ k] {x | ENNReal.ofReal q < ℓ x ∧ k q x ∈ B} := MeasurableSpace.measurableSet_generateFrom ⟨q, hq, B, hB, rfl⟩
      rw [trim_measurableSet_eq hle hm, trim_measurableSet_eq hle hm]
      exact h q hq B hB
    · rw [trim_measurableSet_eq hle MeasurableSet.univ, trim_measurableSet_eq hle MeasurableSet.univ, hu]
  refine Measure.ext fun B hB => ?_
  have hm : MeasurableSet[info ℓ k] (J ⁻¹' B) := hJ hB
  have e : ∀ ρ : Measure D, (∀ᵐ x ∂ρ, J x = x) → ρ B = ρ.trim hle (J ⁻¹' B) := fun ρ hρ => by
    rw [trim_measurableSet_eq hle hm]
    exact measure_congr (hρ.mono fun x hx => propext (by show x ∈ B ↔ J x ∈ B; rw [hx]))
  rw [e μ h1, e ν h2, ht]

end CriticalFK.P286
