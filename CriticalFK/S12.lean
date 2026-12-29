import CriticalFK.S12StatementsPrimary
import CriticalFK.S12StatementsPrimaryRepair
import CriticalFK.S12StatementsMosaics
import CriticalFK.S12StatementsBridges
import CriticalFK.S12StatementsAnalysis
import CriticalFK.S12StatementsProjections
import CriticalFK.S12StatementsAffine
import CriticalFK.S12StatementsLattices
import CriticalFK.S12StatementsCoding
import CriticalFK.S12DefsWitnesses
import CriticalFK.S12DefsBudgets

/-! Logical assemblies of every numbered theorem on pp.109–119. These prove
only the assembly, not the analytic and geometric steps. -/
noncomputable section
open MeasureTheory Set Filter CriticalFK.F07
open scoped ENNReal NNReal Classical
namespace CriticalFK.S12
universe u v

theorem L7_2_of {Ω X : Type*} [MeasurableSpace Ω] [MetricSpace X]
    (e : PrimaryExperiment Ω X) {Raw : ℕ → Type*} [∀ n, TopologicalSpace (Raw n)]
    (spatial : Ω → S09.ComparisonData Raw X) (embed : Ω → ∀ n, Raw n → X)
    (h1 : L7_2_encoding_repaired e) (h2 : L7_2_mesh_exact e) (h3 : L7_2_joint_repaired e)
    (h4 : ∀ᵐ ω ∂e.law, S09.SpatialComparison (spatial ω) (embed ω)) :
    L7_2_repaired e spatial embed := ⟨h1, h2, h3, h4⟩

theorem L7_4_of (h1 : L7_4_lower.{u}) (h2 : L7_4_upper.{u})
    (h3 : L7_4_variational.{v}) : L7_4.{u,v} := by
  refine ⟨?_, h3⟩
  intro W a b h
  exact ⟨h1 W a b h, h2 W a b h⟩

theorem L7_6_of {Ω M X : Type*} [MeasurableSpace Ω] [MeasurableSpace M]
    [TopologicalSpace X] {B : ℕ} (e : RetentionExperiment Ω M X B)
    (b : PrivateBuffers B X) (h1 : L7_6_retention e b) (h2 : L7_6_reservoir e b) :
    L7_6 e b := ⟨h1, h2⟩

theorem L7_8_of (h1 : L7_8_kernel) (h2 : L7_8_endpoints) (h3 : L7_8_bridges) :
    L7_8 := ⟨h1, h2, h3⟩

theorem P7_9_of {Ω R C Raw X : Type*} [MeasurableSpace Ω]
    [TopologicalSpace C] [MeasurableSpace Raw] {d r B : ℕ} {dim : Fin B → ℕ}
    (e : LocalReadoutExperiment Ω R C Raw X d r B dim)
    (h1 : P7_9_readouts e) (h2 : U7_9a e) : P7_9 e := ⟨h1, h2⟩

theorem L7_11_of {Ω : Type*} [MeasurableSpace Ω] (e : ProjectionExperiment Ω)
    (h1 : L7_11_split e) (h2 : L7_11_columns e) (h3 : L7_11_fibers e) :
    L7_11 e := ⟨h1, h2, h3⟩

theorem L7_12_of {Ω : Type*} [MeasurableSpace Ω] (e : ProjectionExperiment Ω)
    (h1 : L7_12_bounded e) (h2 : U7_12b) : L7_12 e := by
  intro N
  obtain ⟨R, hR⟩ := h1 N
  refine ⟨{T : Σ n, Σ k, LocalType n k |
    T.1 ≤ N ∧ T.2.1 ≤ N ∧ BoundedLocalType R T.2.2}, h2 N N R, ?_⟩
  intro h
  filter_upwards [hR h] with ω hω
  intro b hb k columns hinj hrange
  exact ⟨(hω b hb).1, (hω b hb).2 k columns hinj hrange⟩

/-- The affine display is a short structural consequence of the compiler. -/
theorem E7_1_proved : E7_1 := by
  intro d r B dim p Y e
  funext b i
  exact (compile_eval (p.row b i) Y e).symm

theorem E7_1_actual_of {Ω R C Raw X : Type*} [MeasurableSpace Ω]
    {d r B : ℕ} {dim : Fin B → ℕ}
    (e : LocalReadoutExperiment Ω R C Raw X d r B dim)
    (h : E7_1_semantic e) : E7_1_actual e := by
  filter_upwards [h] with ω hω
  intro realization hr
  exact (hω realization hr).trans
    (E7_1_proved d r B dim (e.program ω) (e.Y realization) (e.discrepancy realization))

/-- Reuse the finished general algebra without importing F07Statement. -/
theorem U7_12b_proved : U7_12b := F07.bounded_dimension_types

theorem L7_11_split_of {Ω : Type*} [MeasurableSpace Ω] (e : ProjectionExperiment Ω)
    (h : U7_11a e) : L7_11_split e := by
  obtain ⟨bound, hbound⟩ := h
  intro history
  filter_upwards [hbound history] with ω hω
  exact F07.integral_product_splitting (e.projection history ω).M
    (e.generators history ω) hω.1 hω.2.1

end CriticalFK.S12
