import CriticalFK.P522Plan
import CriticalFK.P1411Arc
import CriticalFK.P02Length

/-! Compact attainment for the protected witness (Gap 4 of the plan of P522).
The length metric is passed explicitly: the window also has its Euclidean
metric as an instance. -/
noncomputable section
open Set IGBlueprint
open scoped ENNReal
namespace CriticalFK.P1411

/-- `exists_arc` in the notation of P02. -/
theorem exists_arc_window {O : Window} (d : P02.Distance O)
    (hd : P02.IsLocalLengthMetric d) {W K : Set O} (hK : IsCompact K) (hKW : K ⊆ W)
    {x y : O} (hpos : 0 < P02.internalDistance d W x y)
    (hfin : P02.internalDistance d W x y < ∞)
    (hexit : P02.internalDistance d W x y < ⨅ q ∈ W \ K, P02.internalDistance d W x q) :
    ∃ γ : C(ℝ, O), (∀ t, γ t ∈ K) ∧ (∀ t ≤ 0, γ t = x) ∧
      (∀ t, (P02.internalDistance d W x y).toReal ≤ t → γ t = y) ∧
      ∀ s ∈ Icc 0 (P02.internalDistance d W x y).toReal,
        ∀ t ∈ Icc 0 (P02.internalDistance d W x y).toReal,
          P02.internalDistance d W (γ s) (γ t) = ENNReal.ofReal |s - t| := by
  simp only [P02.internalDistance_eq_library d hd] at hpos hfin hexit ⊢
  exact @exists_arc O (P02.metricSpace d hd) W K hK hKW x y hpos hfin hexit

theorem Gap4_of : P522.Gap4 := by
  intro O d v hd hv hA hA₁ h0 _
  obtain ⟨-, -, -, hUW, hK, hKU, -, -, -, -, -, -, hs⟩ := hv
  have hKW : v.K ⊆ v.W := hKU.trans (subset_closure.trans hUW)
  have hpos : 0 < v.length d := bot_le.trans_lt hA
  have hfin : v.length d < ∞ := hA₁.trans ENNReal.ofReal_lt_top
  have hexit : v.length d < v.exit d v.p₀ := by
    refine lt_of_le_of_lt ?_ h0
    calc v.length d = 1 * v.length d := (one_mul _).symm
      _ ≤ _ := mul_le_mul' (ENNReal.one_le_ofReal.mpr hs.le) le_rfl
  obtain ⟨γ, hγK, hγ0, hγ1, hγ⟩ := exists_arc_window d hd hK hKW hpos hfin hexit
  have hr : range γ ⊆ v.K := range_subset_iff.mpr hγK
  exact ⟨γ, ⟨ENNReal.toReal_nonneg, hγ0 0 le_rfl, hγ1 _ le_rfl, hr.trans hKW, hγ0, hγ1, hγ,
    (ENNReal.ofReal_toReal hfin.ne).symm⟩, hr⟩

end CriticalFK.P1411
