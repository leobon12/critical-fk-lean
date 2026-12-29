import CriticalFK.P33Paths
import CriticalFK.P33Maximal
import CriticalFK.P33Likelihood

/-! Uniform equicontinuity of the bridges at both ends. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal BigOperators Classical
namespace CriticalFK.P33

variable {w : ℤ → ℝ}

lemma bridge_support (h : LogTail w) {n : ℕ} {z : S12.IntegerEndpoint} (hz : 0 < endMass w n z) :
    wordBridge w n z {v | S12.integerEndpoint v ≠ z} = 0 := by
  rw [wordBridge_eq h hz, Measure.smul_apply,
    Measure.restrict_apply (Set.to_countable _).measurableSet]
  have : {v : Fin n → S08.RawMove | S12.integerEndpoint v ≠ z} ∩
      {v | S12.integerEndpoint v = z} = ∅ := by
    ext v; simp
  rw [this, measure_empty, smul_zero]

lemma bridge_prefix_le (h : LogTail w) {m n : ℕ} (hmn : m ≤ n) {z : S12.IntegerEndpoint}
    (hz : 0 < endMass w n z) {C : ℝ} (hC : ∀ y, prefixLikelihood w m n z y ≤ C)
    (A : Set (Fin m → S08.RawMove)) :
    wordBridge w n z (takePrefix hmn ⁻¹' A) ≤ ENNReal.ofReal C * wordLaw w m A := by
  have mA : MeasurableSet A := (Set.to_countable _).measurableSet
  rw [← Measure.map_apply (measurable_of_countable _) mA, (prefix_law h hmn hz).2,
    withDensity_apply _ mA]
  refine (lintegral_mono fun u => ENNReal.ofReal_le_ofReal (hC _)).trans ?_
  rw [lintegral_const, Measure.restrict_apply_univ]

theorem bridge_end_oscillation (h : LogTail w) {a A ε η : ℝ} (ha : 0 < a)
    (hA : a < A) (hε : 0 < ε) (hη : 0 < η) {K : Set (ℝ × ℝ)} (hK : IsCompact K) :
    ∃ δ P₀ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧ ∀ P ≥ P₀, 1 < P → ∀ t ∈ Icc a A,
      ∀ z : S12.IntegerEndpoint, S12.scaledEndpoint P z ∈ K →
        IsProbabilityMeasure (pathBridge w P t z) ∧
        pathBridge w P t z {p | S12.bridgeEndOscillation ε δ (S12.scaledEndpoint P z) p} <
          ENNReal.ofReal η := by
  have ha2 : 0 < a / 2 := half_pos ha
  have hA2 : a / 2 < A + 1 := by linarith
  have hA0 : 0 < A + 1 := by linarith
  obtain ⟨c, P₁, hc, G⟩ := joint_mass_ge h ha2 hA2 hK
  obtain ⟨C, P₂, hC, L⟩ := prefix_likelihood_le h ha2 hA2 hK (δ := 1 / 2) (by norm_num)
  obtain ⟨δ₁, P₃, hδ₁, W⟩ := walk_short_oscillation h hε (η := η / (4 * C)) (by positivity)
  obtain ⟨P₄, D⟩ := eventually_duration (η := min (a / 2) 1) (by positivity)
  obtain ⟨P₅, T⟩ := eventually_atTop.1
    (tendsto_peelingTime.eventually (eventually_ge_atTop (max (8 / a) (2 / δ₁))))
  set δ : ℝ := min (1 / 4) (δ₁ / (2 * (A + 1))) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ4 : δ ≤ 1 / 4 := min_le_left _ _
  have hδA : δ * (A + 1) ≤ δ₁ / 2 := by
    calc _ ≤ δ₁ / (2 * (A + 1)) * (A + 1) := by gcongr; exact min_le_right _ _
      _ = _ := by field_simp
  refine ⟨δ, max P₁ (max P₂ (max P₃ (max P₄ P₅))), hδ0, by linarith, fun P hP h1 t ht z hz => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hP
  obtain ⟨p1, p2, p3, p4, p5⟩ := hP
  have hP0 : 0 < P := by linarith
  set n := S12.stepCount P t with hn
  have hd := abs_le.1 (D P p4 h1 t (ha.le.trans ht.1))
  have hdn : duration P n ∈ Icc (a / 2) (A + 1) := by
    have := min_le_left (a / 2) 1
    have := min_le_right (a / 2) 1
    constructor <;> linarith [ht.1, ht.2]
  have hT := peelingTime_pos h1
  have hT1 : 8 / a ≤ F05.peelingTime P := (le_max_left _ _).trans (T P p5)
  have hT2 : 2 / δ₁ ≤ F05.peelingTime P := (le_max_right _ _).trans (T P p5)
  have hnd : (n : ℝ) = duration P n * F05.peelingTime P := by
    unfold duration; field_simp
  have hn4 : (4 : ℝ) ≤ n := by
    rw [hnd]
    calc (4 : ℝ) = a / 2 * (8 / a) := by field_simp; norm_num
      _ ≤ _ := mul_le_mul hdn.1 hT1 (by positivity) (ha2.le.trans hdn.1)
  have hn0 : 0 < n := by
    have : (0 : ℝ) < n := by linarith
    exact_mod_cast this
  set m := ⌊δ * n⌋₊ + 1 with hmdef
  have hm1 : (m : ℝ) ≤ δ * n + 1 := by
    rw [hmdef]; push_cast
    linarith [Nat.floor_le (a := δ * n) (by positivity)]
  have hm2 : (m : ℝ) ≤ (1 - 1 / 2) * n := by nlinarith
  have hmn : m ≤ n := by
    have : (m : ℝ) ≤ n := by linarith
    exact_mod_cast this
  have hdm : duration P m ≤ δ₁ := by
    have e1 : duration P m ≤ δ * duration P n + 1 / F05.peelingTime P := by
      unfold duration
      calc (m : ℝ) / F05.peelingTime P ≤ (δ * n + 1) / F05.peelingTime P := by gcongr
        _ = _ := by ring
    have e2 : 1 / F05.peelingTime P ≤ δ₁ / 2 := by
      rw [div_le_iff₀ hT]
      rw [div_le_iff₀ hδ₁] at hT2; linarith
    have e3 : δ * duration P n ≤ δ * (A + 1) := by gcongr; exact hdn.2
    linarith
  have hpos : 0 < endMass w n z :=
    (show 0 < c / P ^ 2 by positivity).trans_le (G P p1 h1 n hdn z hz)
  have hprob := (prefix_law h hmn hpos).1
  have mf : Measurable (S12.unitWordPath P : (Fin n → S08.RawMove) → S12.SidePath) :=
    measurable_of_countable _
  refine ⟨by unfold pathBridge; infer_instance, ?_⟩
  have hX : wordBridge w n z (takePrefix hmn ⁻¹' escape m (ε * P)) ≤ ENNReal.ofReal (η / 4) := by
    refine (bridge_prefix_le h hmn hpos (L P p2 h1 n hdn m hm2 z hz) _).trans ?_
    refine (mul_le_mul_right (W P p3 h1 m hdm).le _).trans ?_
    rw [← ENNReal.ofReal_mul hC.le]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by field_simp))
  have hY : wordBridge w n z ((fun v => v ∘ Fin.rev) ⁻¹' (takePrefix hmn ⁻¹' escape m (ε * P))) ≤
      ENNReal.ofReal (η / 4) := by
    rw [← Measure.map_apply (measurable_of_countable _) (Set.to_countable _).measurableSet,
      bridge_rev h hpos]
    exact hX
  unfold pathBridge
  rw [Measure.map_apply mf (measurableSet_oscillation hδ0.le _)]
  have hsub : S12.unitWordPath P ⁻¹'
      {p | S12.bridgeEndOscillation ε δ (S12.scaledEndpoint P z) p} ⊆
      {v : Fin n → S08.RawMove | S12.integerEndpoint v ≠ z} ∪
        (takePrefix hmn ⁻¹' escape m (ε * P) ∪
          (fun v => v ∘ Fin.rev) ⁻¹' (takePrefix hmn ⁻¹' escape m (ε * P))) := by
    intro v hv
    by_cases hvz : S12.integerEndpoint v = z
    · exact Or.inr (oscillation_subset hn0 hP0 hmn hvz hv)
    · exact Or.inl hvz
  refine (measure_mono hsub).trans_lt (((measure_union_le _ _).trans (add_le_add
    (bridge_support h hpos).le ((measure_union_le _ _).trans (add_le_add hX hY)))).trans_lt ?_)
  rw [zero_add, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact (ENNReal.ofReal_lt_ofReal_iff hη).2 (by linarith)

end CriticalFK.P33
