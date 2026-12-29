import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Bases

noncomputable section
open MeasureTheory Set Filter Topology
namespace CriticalFK.P05

/-- A countable upper-ceiling event is Borel, so equality of path laws transfers it. -/
lemma ceiling_of_law_eq {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} (X : Ω → ℕ → ℝ) (Y : Ω' → ℕ → ℝ)
    (hX : Measurable X) (hY : Measurable Y) (he : P.map X = Q.map Y)
    (c : ℕ → ℝ) (hb : ∀ᵐ ω ∂Q, ∃ C : ℝ, ∀ n, Y ω n - c n ≤ C) :
    ∀ᵐ ω ∂P, ∃ C : ℝ, ∀ n, X ω n - c n ≤ C := by
  let E : Set (ℕ → ℝ) := {f | ∃ N : ℕ, ∀ n, f n - c n ≤ N}
  have hE : MeasurableSet E := by
    simp only [E, setOf_exists, setOf_forall]
    exact MeasurableSet.iUnion fun N => MeasurableSet.iInter fun n =>
      measurableSet_le ((measurable_pi_apply n).sub measurable_const) measurable_const
  have hYb : ∀ᵐ f ∂Q.map Y, f ∈ E := by
    apply (ae_map_iff hY.aemeasurable hE).2
    filter_upwards [hb] with ω hω
    obtain ⟨C, hC⟩ := hω
    obtain ⟨N, hN⟩ := exists_nat_ge C
    exact ⟨N, fun n => (hC n).trans hN⟩
  rw [← he] at hYb
  filter_upwards [ae_of_ae_map hX.aemeasurable hYb] with ω hω
  obtain ⟨N, hN⟩ := hω
  exact ⟨N, hN⟩

/-- A continuous upper bound on a dense sequence holds everywhere. -/
lemma ceiling_of_dense {T : Type*} [TopologicalSpace T] {v : ℕ → T}
    (hv : DenseRange v) {f c : T → ℝ} (hf : Continuous f) (hc : Continuous c)
    {C : ℝ} (hb : ∀ n, f (v n) - c (v n) ≤ C) : ∀ t, f t - c t ≤ C := by
  have hs : IsClosed {t | f t - c t ≤ C} := isClosed_le (hf.sub hc) continuous_const
  have hh : closure (range v) ⊆ {t | f t - c t ≤ C} :=
    closure_minimal (by rintro _ ⟨n, rfl⟩; exact hb n) hs
  rw [hv.closure_range] at hh
  exact fun t => hh (mem_univ t)

end CriticalFK.P05
