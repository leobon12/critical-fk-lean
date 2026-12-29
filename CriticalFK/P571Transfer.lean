import CriticalFK.P571Occ
import CriticalFK.P30Traffic

/-! P571: a condition on the limiting flow which is open and has positive probability bounds the extremal length
of every family which the finite flows then have to cross. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal
namespace CriticalFK.P571
open CriticalFK.S15 CriticalFK.P30

variable {X : Type} [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]
  {A : Measure X} [SigmaFinite A] {ψ : ℕ → C(X, ℂ)} {D : ℕ → Set X} {b : ℕ → ℝ}
  {P : ℕ → Measure (Curve X)} {c C a : ℝ}

theorem restrict_bound (h : FlowData A ψ D b P c C a) (n : ℕ) {B : Set (Curve X)}
    (hB : MeasurableSet B) (hpos : 0 < P n B) {F : Set (Curve X)}
    (hF : ∀ γ ∈ B, range γ ⊆ D n → ∃ η ∈ F, arcMeasure η ≤ arcMeasure γ) :
    extremalLength A F ≤ (P n B)⁻¹ ^ 2 * ENNReal.ofReal (4 * b n) := by
  have := h.prob n
  obtain ⟨σ, hσ, hE⟩ := h.flow n
  have hlt : energy A σ < ∞ := hE.trans_lt ENNReal.ofReal_lt_top
  obtain ⟨hp, ht, -⟩ := (traffic_bound X A (P n) univ σ hσ.2.1 MeasurableSet.univ measure_univ hσ
    hlt).2.1 B hB hpos
  have hac : restrictFlow (P n) B ≪ P n :=
    (Measure.smul_absolutelyContinuous).trans Measure.absolutelyContinuous_restrict
  have h1 : extremalLength A {γ : Curve X | γ ∈ B ∧ range γ ⊆ D n} ≤
      energy A (fun x => (P n B)⁻¹ * σ x) := by
    refine extremalLength_le_of_traffic (Q := restrictFlow (P n) B) (hσ.1.const_mul _)
      ((aemeasurable_arcMeasure (P n) hσ.2.1).mono_ac hac) ?_ (ht.trans (le_of_eq ?_))
    · have h2 : ∀ᵐ γ ∂restrictFlow (P n) B, γ ∈ B :=
        Measure.smul_absolutelyContinuous.ae_le (ae_restrict_mem hB)
      filter_upwards [hac.ae_le (h.paths n), h2] with γ h3 h4 using ⟨h4, h3.1⟩
    · rw [hσ.2.2]; exact (withDensity_smul _ hσ.1).symm
  have h2 : energy A (fun x => (P n B)⁻¹ * σ x) = (P n B)⁻¹ ^ 2 * energy A σ := by
    simp only [energy, mul_pow]; rw [lintegral_const_mul _ (hσ.1.pow_const 2)]
  refine (extremalLength_le_of_arcMeasure_le fun γ hγ => hF γ hγ.1 hγ.2).trans (h1.trans ?_)
  rw [h2]; gcongr

theorem transfer (h : FlowData A ψ D b P c C a) {r : ℕ → ℕ}
    {Q : Measure (Curve ℂ)} (hQ : S09.FiniteWeakly (fun j => clocked ψ P (r j)) Q)
    {O : Set (Curve ℂ)} (hO : IsOpen O) (hQO : 0 < Q O) {F : ℕ → Set (Curve X)}
    (hF : ∀ n (γ : Curve X), range γ ⊆ D n → retimedPath ((ψ n).comp γ) ∈ O →
      ∃ η ∈ F n, arcMeasure η ≤ arcMeasure γ) :
    ∃ K : ℝ≥0∞, K < ∞ ∧ ∀ᶠ j in atTop,
      extremalLength A (F (r j)) / ENNReal.ofReal (b (r j)) ≤ K := by
  obtain ⟨hν, ht⟩ := weak_prob (fun j => (flowIn_clocked h (r j)).1) hQ
  have h1 := ProbabilityMeasure.le_liminf_measure_open_of_tendsto ht hO
  obtain ⟨p, hp0, hp⟩ := exists_between hQO
  have h2 : ∀ᶠ j in atTop, p < clocked ψ P (r j) O := eventually_lt_of_lt_liminf (hp.trans_le h1)
  refine ⟨4 * p⁻¹ ^ 2, ENNReal.mul_lt_top (by simp)
    (ENNReal.pow_lt_top (ENNReal.inv_lt_top.2 hp0)), ?_⟩
  filter_upwards [h2] with j hj
  have hmeas : Measurable fun γ : Curve X => retimedPath ((ψ (r j)).comp γ) :=
    P328.measurable_retimed.comp (comp_measurable _)
  rw [clocked_eq, Measure.map_apply hmeas hO.measurableSet] at hj
  have hb := ENNReal.ofReal_pos.2 (h.b_pos (r j))
  have h3 := restrict_bound h (r j) (hmeas hO.measurableSet) (hp0.trans hj)
    (fun γ hγ hD => hF (r j) γ hD hγ)
  rw [ENNReal.div_le_iff_le_mul (Or.inl hb.ne') (Or.inl ENNReal.ofReal_ne_top)]
  refine h3.trans ?_
  rw [ENNReal.ofReal_mul (by norm_num)]
  calc _ ≤ p⁻¹ ^ 2 * (ENNReal.ofReal 4 * ENNReal.ofReal (b (r j))) := by gcongr
    _ = _ := by norm_num; ring

/-- The part of the clock between two times. -/
def seg (t₁ t₂ : Time) : C(Time, Time) :=
  ⟨fun t => projIcc 0 1 zero_le_one ((t₁ : ℝ) + t * ((t₂ : ℝ) - t₁)), by fun_prop⟩

theorem seg_val {t₁ t₂ : Time} (h : t₁ ≤ t₂) (t : Time) :
    (seg t₁ t₂ t : ℝ) = (t₁ : ℝ) + t * ((t₂ : ℝ) - t₁) := by
  have h' : (t₁ : ℝ) ≤ t₂ := h
  change ((projIcc 0 1 zero_le_one ((t₁ : ℝ) + t * ((t₂ : ℝ) - t₁)) : Time) : ℝ) = _
  rw [projIcc_of_mem zero_le_one ⟨by nlinarith [t.2.1, t₁.2.1], by nlinarith [t.2.2, t.2.1, t₂.2.2]⟩]

theorem seg_mem {t₁ t₂ : Time} (h : t₁ ≤ t₂) (t : Time) : seg t₁ t₂ t ∈ Icc t₁ t₂ := by
  have h' : (t₁ : ℝ) ≤ t₂ := h
  constructor
  · change (t₁ : ℝ) ≤ seg t₁ t₂ t; rw [seg_val h]; nlinarith [t.2.1]
  · change (seg t₁ t₂ t : ℝ) ≤ t₂; rw [seg_val h]; nlinarith [t.2.2]

theorem seg_zero {t₁ t₂ : Time} (h : t₁ ≤ t₂) : seg t₁ t₂ ⟨0, by norm_num⟩ = t₁ :=
  Subtype.ext (by rw [seg_val h]; simp)

theorem seg_one {t₁ t₂ : Time} (h : t₁ ≤ t₂) : seg t₁ t₂ ⟨1, by norm_num⟩ = t₂ :=
  Subtype.ext (by rw [seg_val h]; simp)

theorem seg_mono {t₁ t₂ : Time} (h : t₁ ≤ t₂) : Monotone (seg t₁ t₂) := fun s t hst => by
  have h' : (t₁ : ℝ) ≤ t₂ := h
  have h'' : (s : ℝ) ≤ t := hst
  change (seg t₁ t₂ s : ℝ) ≤ seg t₁ t₂ t
  rw [seg_val h, seg_val h]; nlinarith

end CriticalFK.P571

#print axioms CriticalFK.P571.transfer
