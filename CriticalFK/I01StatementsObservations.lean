import CriticalFK.I01DefsCommon
import CriticalFK.S12StatementsPrimaryRepair
import CriticalFK.S12StatementsAnalysis
import CriticalFK.S12StatementsBridges
import CriticalFK.S12StatementsMosaics

/-! Closed observation and general analytic statements. General statements
stay general exactly where the paper does; the numerical array below always
uses the actual decorated FK samples. Obsolete global-caller statements are
not used. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal
namespace CriticalFK.I01

/-- D7.1 Borel carrier, p.109. from: the J1 standard Borel theorem. -/
def D7_1_borel : Prop := S12.D7_1_borel

/-- D7.1 stopped cylinders, pp.109–110. from: deterministic cadlag stopping. -/
def D7_1_cylinders : Prop := S12.D7_1_cylinders

/-- U7.2a, p.110. from: D7_1_borel, regular conditional distributions.
This is the general conditional-product lemma printed in the paper. -/
def U7_2a : Prop := S12.U7_2a.{0,0,0}

/-- D7.3, p.110. from: ObservationMeasurability, PrimalReaders,
VariationalMeasurability. Each natural coordinate encodes a pair (test,slack). -/
def D7_3 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : SpatialData Ω),
    (∀ j, Measurable (x.finite j)) → ∀ T j,
      S12.D7_3 (fun ω q => (observationArray x T ω).value j q.unpair.1 q.unpair.2) ∧
      S12.D7_3 (fun ω q => jointBudgetValue (x.finite j ω) (T (x.index j))
        q.unpair.1 q.unpair.2)

/-- Variational measurability repair, pp.110,136. from: finite conformal
modulus, countable density reduction for S15.extremalLength. The charts must be Borel in
the sample (M02, 1); this is the last clause of IsEarlySpatialExtraction. Same text as
VariationalMeasurability_repaired. -/
def VariationalMeasurability : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : SpatialData Ω),
    IsSpatialExtraction x →
    (∀ j, @Measurable Ω C(ST1.Sphere,ST1.Sphere) inferInstance (borel _)
      (fun ω => ⟨x.coordinate ω j,(x.coordinate ω j).continuous⟩)) → ∀ j,
      S12.D7_3 (fun ω q => (variationalArray x ω).value j q.unpair.1 q.unpair.2)

/-- L7.4 lower envelope, p.111. from: mutual positive-margin sandwiches. -/
def L7_4_lower : Prop := S12.L7_4_lower.{0}

/-- L7.4 upper envelope, p.111. from: mutual positive-margin sandwiches. -/
def L7_4_upper : Prop := S12.L7_4_upper.{0}

/-- L7.4 passage part, p.111. from: L7_4_lower,L7_4_upper. -/
def L7_4_passage : Prop := S12.L7_4_passage.{0}

/-- L7.4 variational part, p.111. from: U7_3a, extremal-length monotonicity.
This deterministic comparison is general in the paper. -/
def L7_4_variational : Prop := S12.L7_4_variational.{0}

/-- L7.4, p.111. from: L7_4_passage,L7_4_variational. -/
def L7_4 : Prop := L7_4_passage ∧ L7_4_variational

/-- U7.5a, pp.111–112. from: countable continuity cutoffs. -/
def U7_5a : Prop := S12.U7_5a.{0,0,0}

/-- U7.6a offset identities, p.113. from: exact paired-prefix incidence. -/
def U7_6a_offsets : Prop := S12.U7_6a_offsets

/-- U7.6a prefix identities, p.113. from: exact paired-prefix incidence. -/
def U7_6a_prefixes : Prop := S12.U7_6a_prefixes

/-- U7.7a exact block disintegration, p.114. from: finite peeling factorization. -/
def U7_7a_exact : Prop := S12.U7_7a_exact

/-- U7.7a positive block tilts, p.114. from: U7_7a_exact. -/
def U7_7a_tilt : Prop := S12.U7_7a_tilt

/-- U7.7a whole-vector factors, p.114. from: U7_7a_exact. -/
def U7_7a_factors : Prop := S12.U7_7a_factors

/-- U7.7a, p.114. from: U7_7a_exact,U7_7a_tilt,U7_7a_factors. -/
def U7_7a : Prop := U7_7a_exact ∧ U7_7a_tilt ∧ U7_7a_factors

/-- L7.8 Fourier estimate, pp.115–116. from: the critical raw increment law. -/
def L7_8_fourier : Prop := S12.L7_8_fourier

/-- L7.8 bridge tightness, pp.115–116. from: L7_8_fourier, L5.10. -/
def L7_8_tightness : Prop := S12.L7_8_tightness

/-- L7.8 kernel formula, p.115. from: Cauchy convolution. -/
def L7_8_kernel : Prop := S12.L7_8_kernel

/-- L7.8 endpoint local limit, pp.115–116. from: L7_8_fourier. -/
def L7_8_endpoints : Prop := S12.L7_8_endpoints

/-- L7.8 bridge convergence, pp.115–116. from: L7_8_endpoints,L7_8_tightness. -/
def L7_8_bridges : Prop := S12.L7_8_bridges

/-- L7.8, pp.115–116. from: L7_8_kernel,L7_8_endpoints,L7_8_bridges. -/
def L7_8 : Prop := L7_8_kernel ∧ L7_8_endpoints ∧ L7_8_bridges

theorem L7_4_of (h : L7_4_passage) (g : L7_4_variational) : L7_4 := ⟨h,g⟩
theorem U7_7a_of (h : U7_7a_exact) (g : U7_7a_tilt) (k : U7_7a_factors) :
    U7_7a := ⟨h,g,k⟩
theorem L7_8_of (h : L7_8_kernel) (g : L7_8_endpoints) (k : L7_8_bridges) :
    L7_8 := ⟨h,g,k⟩

end CriticalFK.I01
