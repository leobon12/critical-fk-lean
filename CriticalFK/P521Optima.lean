import CriticalFK.I01TopOrdinary
import CriticalFK.I01StatementsOrdinaryShortcuts
import CriticalFK.P364Factor
import CriticalFK.P368
import CriticalFK.P369
import CriticalFK.P546Mesh

/-! P521: the optimal factors of the ordinary experiment are attained, ordered and the same at all offsets. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P521

/-- Deterministic assembly for any extraction with the structural clauses. -/
theorem optima_of_input {Ω : Type} [MeasurableSpace Ω] {O : Window} {W : ℕ → Type} [Nonempty O]
    {μ : Measure Ω} {E : ℤ → S17.PassageData Ω O W} {D : Ω → P02.Distance O}
    {g : S15.ShellGeometry} {s : S15.Shell} {ξ α q a b : ℝ} (hξ : 0 < ξ)
    (h : S17.ExtractionInput μ E D g s ξ α q a b) :
    S18.P9_7_optima (S18.comparisonOf μ E D ξ) := by
  obtain ⟨hμ, -, -, hE, hreg, hτ, -⟩ := h
  have hup : ∀ i : ℤ, S18.upperFactor {μ} (E i) D = S18.upperOptimum (S17.finiteUpper μ (E i) D) := by
    intro i
    simp only [S18.upperFactor, mem_singleton_iff, forall_eq]
    exact congrArg _ (funext fun a => by simp only [S17.finiteUpper, eq_comm])
  have hlo : ∀ i : ℤ, S18.lowerFactor {μ} (E i) D = S18.lowerOptimum (S17.finiteLower μ (E i) D) := by
    intro i
    simp only [S18.lowerFactor, mem_singleton_iff, forall_eq]
    exact congrArg _ (funext fun a => by simp only [S17.finiteLower, eq_comm])
  have hopt := P368.U9_optima_of Ω O W μ (E 0) D
  have hoff := P369.U9_offset_of Ω O W μ E D ξ hξ (hE 0).1 hτ
  constructor
  · change S18.lowerFactor {μ} (E 0) D ≤ S18.upperFactor {μ} (E 0) D
    rw [hup, hlo]
    by_cases hC : S18.upperOptimum (S17.finiteUpper μ (E 0) D) = ∞
    · rw [hC]; exact le_top
    · have hC' := ENNReal.coe_toNNReal hC
      rw [← hC']
      exact (P546.factor_order_local P364.U9_factor_order_of hμ inferInstance (hE 0).2.2 (hE 0).1
        (hreg.mono fun ω hω => ⟨hω.1, (hω.2 0).1⟩) _ (hopt.1 _ hC'.symm)).2
  · intro a hC hc r
    change S18.upperFactor {μ} (E 0) D = a at hC
    change S18.lowerFactor {μ} (E 0) D = a at hc
    rw [hup] at hC
    rw [hlo] at hc
    obtain ⟨h1, h2, h3, h4⟩ := hoff r
    refine ⟨(hup r).trans (h3.trans hC), (hlo r).trans (h4.trans hc), ?_⟩
    intro ν hν
    obtain rfl : ν = μ := hν
    exact ((h1 a).2 (hopt.1 a hC)).and ((h2 a).2 (hopt.2.1 a hc))

instance : Nonempty I01.prototypeChart.1 := ⟨I01.prototypeChart.2⟩

theorem P9_7_optima_of (h1 : CriticalFK.I01.OrdinaryExtractionInput) :
    CriticalFK.I01.P9_7_optima := by
  intro ξ D hD Ω _ x
  obtain ⟨α, q, a, b, -, -, -, -, -, hin⟩ := h1 ξ D hD
  exact optima_of_input ξ.property (hin Ω x)

theorem P9_7_of (h1 : CriticalFK.I01.P9_7_no_gap) (h2 : CriticalFK.I01.OrdinaryExtractionInput) :
    CriticalFK.I01.P9_7 := I01.P9_7_of h1 (P9_7_optima_of h2)

#print axioms P9_7_optima_of
#print axioms P9_7_of
end CriticalFK.P521
