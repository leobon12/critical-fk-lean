import CriticalFK.I01DefsAssembly
import CriticalFK.I01StatementsMosaics
import CriticalFK.I01StatementsObservations
import CriticalFK.I01StatementsReferenceAnalysis

noncomputable section
open MeasureTheory
namespace CriticalFK.I01

/-- U7.6a, pp.112--113. from: incidenceAssembly_exact,
U7_6a_offsets, U7_6a_prefixes. This is the actual flag-occurrence quotient. -/
def U7_6a : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω)
    (B : ℕ) (b : S12.PrivateBuffers B ST1.Sphere) j ω h m a,
    S12.U7_6a (incidenceAssembly p b j ω h m a)

/-- U7.9b, p.116. from: U7_6a, finiteProtectionCovered, U7_9b.
Coverage is an explicit geometric premise here, discharged eventually on
the positive-support charts by L7_6_retention_actual. -/
def U7_9b_actual : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω)
    (B : ℕ) (b : S12.PrivateBuffers B ST1.Sphere) j ω h m a,
    finiteProtectionCovered p b j ω h m →
    let z := incidenceAssembly p b j ω h m a
    ∀ u ∈ z.inner, ∀ v, z.whole u v ↔ z.local u v

theorem U7_6a_of (ho : U7_6a_offsets) (hp : U7_6a_prefixes) : U7_6a := by
  intro Ω _ p B b j ω h m a
  exact ⟨incidenceAssembly_exact p b j ω h m a, ho, hp⟩

theorem U7_9b_actual_of (hlocal : U7_9b) : U7_9b_actual := by
  intro Ω _ p B b j ω h m a hc
  exact hlocal _ _ (incidenceAssembly_exact p b j ω h m a)
    (incidenceAssembly_stars p b j ω h m a hc)

end CriticalFK.I01
