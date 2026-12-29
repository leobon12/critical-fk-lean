import CriticalFK.I01DefsActualVisits
import CriticalFK.I01StatementsOrdinary
import CriticalFK.I01StatementsOrdinaryWitness
import CriticalFK.I01DefsOrdinaryShortcutData
import CriticalFK.S18StatementsRepairs
import CriticalFK.S18StatementsCapsRepair

/-! Section 9 (pp. 161--170): closed statements for the ACTUAL ordinary maps (task I02). They replace the patterns
S18.L9_6, E9_9, U9_5a, E9_10, U9_5b, U9_5c_joint, E9_11 in the "from:" line of P9_7_no_gap. The first two
closed forms are E9_9_actual and U9_5a_actual in I01StatementsOrdinaryWitness; they are not repeated here. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.I01

/-- The standing assumption of 9.4 and 9.5: diverging units, 0 < C < ∞ and the contrary assumption c < C. -/
def ForGapExtractions (P : ∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω],
    OrdinaryData Ω → Ioi (0:ℝ) → ST2.DGMetric → Prop) : Prop :=
  ∀ (ξ : Ioi (0:ℝ)) (D : ST2.DGMetric), ST2.IsCriticalDG ξ D →
    ∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] (x : OrdinaryExtractions Ω),
      (x.val.passage ξ.val 0).DivergingUnits → 0 < (x.val.comparison ξ D).C 0 →
      (x.val.comparison ξ D).C 0 < ∞ → (x.val.comparison ξ D).c 0 < (x.val.comparison ξ D).C 0 →
      P Ω x.val ξ D

/-- Note 3 of M02, pp.125--128,148,161, repaired: without the transport clause, which nobody uses.
from: FieldCompanionExtension, NormalizedSphereLaw, S10.PreliminaryCoupling, kernel disintegration. -/
def OrdinaryFieldExtension_repaired : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : OrdinaryData Ω), IsOrdinaryExtraction x →
    Measurable (ordinaryFieldTarget x) ∧ (ordinaryFieldLaw x).map Prod.fst = x.law ∧
    IsOrdinaryExtraction (ordinaryFieldExtension x) ∧
    (∀ᵐ ω ∂ordinaryFieldLaw x, S10.Enumerates ω.2.2 (ordinaryFieldTarget x ω.1).2)

/-- Note 3 of M02, pp.162--163, repaired in the same way.
from: OrdinaryGivenFields, OrdinaryHeightQuasiInvariant, OrdinaryFieldExtension_repaired, countable products. -/
def OrdinaryProposalRealization_repaired : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] (x : OrdinaryData Ω), IsOrdinaryExtraction x →
    IsProbabilityMeasure (ordinaryProposalLaw x) ∧ (ordinaryProposalLaw x).map Prod.fst = ordinaryFieldLaw x ∧
    IsOrdinaryExtraction (ordinaryProposalExtension x) ∧
    ∀ᵐ ω ∂ordinaryProposalLaw x, ∀ key : OrdinaryProposalKey,
      ordinaryFields x (ω.2 key) = shiftedOrdinaryFields x ω.1 key.2.2

/-- U9.4a, p.162, actual prototype shortcuts. After finitely many position bins the two ends have small safe caps and
the rectangle has a corridor of bounded length, still with positive probability, uniformly in the label; given the
fields, this probability is local. The endpoints are an OUTPUT (a fixed global selection need not be local).
from: S18.U9_4a_repaired (pattern), OrdinaryShortcutCutoffs, OrdinaryGivenFields, L8_8_ordinary_actual, P8_7, S02.L2_10. -/
def U9_4a_actual : Prop :=
  ∀ (ξ : Ioi (0:ℝ)) (D : ST2.DGMetric), ST2.IsCriticalDG ξ D →
    ∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] (x : OrdinaryExtractions Ω),
    ∀ d δ : ℝ, 0 < d → 0 < δ → d + δ < (shellGeometry.outer - shellGeometry.inner) / 100 →
    ∀ (c₁ : ℝ≥0) (p : ℝ), 0 < p → p < 1 → ∃ a A : ℝ, 0 < a ∧ a < A ∧ ∀ e : ℝ, 0 < e →
      let buffer := S17.buffer (O := prototypeChart.1) shellGeometry prototypeShell
      ∃ (R K p' : ℝ) (bins : ℕ) (cap safe : Fin bins → Fin 2 → Set prototypeChart.1)
        (V S : Fin bins → Set prototypeChart.1),
        let ball : Window := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
        let determined : Set (PlaneField × S10.AuxiliaryField) := {F | ∃ wall side,
          S16.WholeWallAround F (Subtype.val '' buffer) ball wall side}
        0 < K ∧ 0 < p' ∧
        (∀ b, IsOpen (V b) ∧ IsOpen (S b) ∧ IsCompact (closure (V b)) ∧ closure (V b) ⊆ S b ∧
          IsCompact (closure (S b)) ∧ closure (S b) ⊆ buffer ∧ Disjoint (closure (cap b 0)) (closure (cap b 1)) ∧
          ∀ j, IsOpen (cap b j) ∧ IsOpen (safe b j) ∧ IsCompact (closure (safe b j)) ∧
            closure (safe b j) ⊆ cap b j ∧ closure (cap b j) ⊆ V b) ∧
        ∀ i : ℤ, ENNReal.ofReal p ≤ x.val.law (ordinaryShortcutEvent x.val ξ D d δ c₁ i) →
          ∃ (f : OrdinaryFieldSample Ω → OrdinaryShortcutDatum) (event : Fin bins → Set (OrdinaryFieldSample Ω)),
            Measurable f ∧ ENNReal.ofReal p' ≤ ordinaryFieldLaw x.val (⋃ b, event b) ∧
            ∀ b, MeasurableSet (event b) ∧
              (∃ chance : S15.LocalPair ball → ℝ≥0∞, Measurable chance ∧
                ∀ᵐ F ∂(ordinaryFieldLaw x.val).map (ordinaryFields x.val), F ∈ determined →
                  ordinaryGivenFields x.val F (event b) = chance (S16.localFields ball F)) ∧
              ∀ ω ∈ event b, ordinaryFields x.val ω ∈ determined ∧ (f ω).Valid x.val ξ D d δ c₁ i ω.1 ∧
                Subtype.val ⁻¹' (f ω).rectangle.carrier ⊆ V b ∧ (f ω).source ∈ safe b 0 ∧ (f ω).target ∈ safe b 1 ∧
                (let q : Fin 2 → prototypeChart.1 := ![(f ω).source, (f ω).target]
                 let m := x.val.metric ξ D ω.1
                 ENNReal.ofReal a ≤ P02.internalDistance m buffer (q 0) (q 1) ∧
                 P02.internalDistance m buffer (q 0) (q 1) ≤ ENNReal.ofReal A ∧
                 P02.internalDistance m (V b) (q 0) (q 1) ≤ ENNReal.ofReal K ∧
                 ∀ j, ∀ z ∈ safe b j, P02.internalDistance m (cap b j) z (q j) ≤ ENNReal.ofReal e)

/-- L9.6 before counting, pp.161--167. A fraction α of the labels is fixed first; then for EVERY q > 0 there is a
finite system of recipes, a private local success test and transports with all clauses of L9.6, whose success
probability in the prototype is at least 1 - q at these labels (packing of compartments, U9.4b).
from: U9_4a_actual, L9_5_density_actual, S18.U9_4b_likelihood, S18.U9_4c, S18.U9_4c_plateaux,
S18.U9_4d_positive_centers, S18.E9_4_metric, S18.E9_7_geometric, S18.E9_7, S18.E9_8, S18.U9_4e_finite_itinerary,
S18.U9_4e_chamber, S18.U9_4e, L8_8_ordinary_actual, OrdinaryProfileProducts_actual,
OrdinaryProposalRealization_repaired, S16.P8_9, L9_4; patterns S18.L9_6, L9_6_effect, U9_4b, U9_4d. -/
def L9_6_shells_actual : Prop :=
  ForGapExtractions (fun Ω _ _ x ξ D => ∃ α : ℝ, 0 < α ∧ ∀ q : ℝ, 0 < q →
    ∃ y : ShellSystem Ω, y.Valid x ξ D (upperReal x ξ D) ∧ y.Likely x α q)

/-- P8.1 for private local tests on the actual ordinary fields, pp.139--142. The failure bound q depends on the
fraction α and the experiment only; β, a, M do not depend on the compact.
from: S15.P8_1 (its proof: there the constants stand after the compact), S15.U8_2_trials, S15.U8_2_overlap,
S15.U8_2_delay, S15.U8_2_localclass, OrdinaryGivenFields, OrdinaryProposalRealization_repaired. -/
def P8_1_ordinary_actual : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] (x : OrdinaryExtractions Ω), ∀ α : ℝ, 0 < α →
    ∃ q : ℝ, 0 < q ∧ ∀ y : ShellSystem Ω, y.Likely x.val α q → ∃ g : AlignedGrid, g.Covers x.val y

/-- L9.6, pp.163--167, with the aligned shells that it is applied to. One system of finitely many recipes, before
any tolerance: every minimizing path of a modified field has the marked saving, and good shells cover.
from: L9_6_shells_actual, P8_1_ordinary_actual; glue: L9_6_actual_of; pattern S18.L9_6. -/
def L9_6_actual : Prop :=
  ForGapExtractions (fun _ _ _ x ξ D => ModificationSpec x ξ D (modification x ξ D))

/-- The visit record is not degenerate, p.167: probability laws, versions of all events, a safe witness with
0 < η < C, and positive probability of E before N. from: E9_9_actual, U9_5a_actual, Comparison_versions,
OrdinaryRetainedMeasurable, OrdinaryFieldExtension_repaired, OrdinaryProposalRealization_repaired, L9_6_actual;
pattern S18.Visits_measurable. -/
def Visits_actual : Prop :=
  ForGapExtractions (fun _ _ _ x ξ D => ∀ η₀ : ℝ, 0 < η₀ →
    IsProbabilityMeasure (ordinaryProposalLaw x) ∧ (visitWitness x ξ D η₀).Safe ∧
    0 < (visitChoice x ξ D η₀).1 ∧ (visitChoice x ξ D η₀).1 < min η₀ (upperReal x ξ D / 2) ∧
    NullMeasurableSet (visitEvent x ξ D η₀) (ordinaryProposalLaw x) ∧
    (∀ e, NullMeasurableSet (relaxedEvent x ξ D η₀ e) (ordinaryProposalLaw x)) ∧
    (∀ c a, NullMeasurableSet (visitHit x ξ D η₀ c a) (ordinaryProposalLaw x)) ∧
    (∀ e c, NullMeasurableSet (visitEligible x ξ D η₀ e c) (ordinaryProposalLaw x)) ∧
    0 < (visitFamily x ξ D η₀).inputLaw (visitFamily x ξ D η₀).event)

/-- U9.5c, exterior cutting, p.169. A cheaper certificate of an output is cut at the first and last approach to a disk
twice as large as the enlarged one; the old certificates of the two outer parts are not more expensive.
from: S18.U9_5c_cutting (pattern), L9_6_actual, L9_4, S16.P8_9. -/
def U9_5c_cutting_actual : Prop :=
  ForGapExtractions (fun Ω _ _ x ξ D => ∀ η₀ : ℝ, 0 < η₀ → ∃ r : VisitErrors Ω,
    (∀ N, 0 ≤ r.1 N ∧ MeasurableSet (r.2 N)) ∧ Antitone r.1 ∧ Tendsto r.1 atTop (𝓝 0) ∧
    Tendsto (fun N => ordinaryProposalLaw x (r.2 N)ᶜ) atTop (𝓝 0) ∧
    let i := visitsWith x ξ D η₀ r
    let v := visitWitness x ξ D η₀
    ∀ N, ∀ e ∈ i.entries N, ∀ᵐ ω ∂i.inputLaw.restrict (i.event ∩ i.hit N e),
      ∀ᵐ ω' ∂visitTransport x ξ D e ω, S18.U9_5c_cutting (visitPassage x ξ) ω ω' v.U
        {z | dist z.1 (actualShell (entryOf e).1).center <
          2 * shellGeometry.enlargement * (actualShell (entryOf e).1).radius} v.p₀ v.p₁ (ENNReal.ofReal (r.1 N)))

/-- U9.5c, p.169, actual hits. One error sequence and one input restriction work for all entries: distances, exits and
certificates of the outputs change by at most ε_N, and the relaxed event has the probability of E in the limit.
from: S18.U9_5c_joint (pattern), U9_5c_cutting_actual, L9_6_actual, Visits_actual, U9_5a_actual, L9_4, S16.P8_9. -/
def U9_5c_joint_actual : Prop :=
  ForGapExtractions (fun _ _ _ x ξ D => ∀ η₀ : ℝ, 0 < η₀ → VisitErrorSpec x ξ D η₀ (visitErrors x ξ D η₀))

/-- (9.10), p.168, actual visits: the expected weight of successful visits is at least c₀ A p_E N, with c₀ before η.
from: S18.E9_10 (pattern), S18.E9_10_accounting, L9_6_actual, U9_5c_joint_actual, Visits_actual, U9_5a_actual. -/
def E9_10_actual : Prop :=
  ForGapExtractions (fun _ _ _ x ξ D => S18.E9_10 (visitFamily x ξ D))

/-- U9.5b, pp.168--169, actual visits: each hit, with all fields and profiles in the hole and outside the enlarged
disk, is carried into the eligible outputs with mass at most Λ, and Λ stands before η.
from: S18.U9_5b (pattern), S18.U9_5b_completion, L9_6_actual, U9_5c_joint_actual, Visits_actual. -/
def U9_5b_actual : Prop :=
  ForGapExtractions (fun _ _ _ x ξ D => 
    S18.U9_5b (visitFamily x ξ D) (visitRetained x ξ) (visitRetained x ξ))

/-- (9.11), p.170, actual outputs: on the relaxed event the eligible weight is at most C₂ η A N, C₂ before η.
from: S18.E9_11 (pattern), S18.E9_11_accounting, S18.U9_5d, L9_6_actual, U9_5c_joint_actual, Visits_actual,
U9_5a_actual, L9_4. -/
def E9_11_actual : Prop :=
  ForGapExtractions (fun _ _ _ x ξ D => S18.E9_11 (visitFamily x ξ D))

/-- P9.7 without gap on standard Borel sample spaces, pp.167--170. from: L9_6_actual, E9_10_actual, U9_5b_actual,
U9_5c_joint_actual, E9_11_actual, Visits_actual, S18.U9_5e; glue: P9_7_no_gap_standard_of. -/
def P9_7_no_gap_standard : Prop :=
  ∀ (ξ : Ioi (0:ℝ)) (D : ST2.DGMetric), ST2.IsCriticalDG ξ D →
    ∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] (x : OrdinaryExtractions Ω),
      S18.P9_7_no_gap (x.val.comparison ξ D)

/-- P9_7_no_gap has an ARBITRARY sample space, but the disintegrations of 9.4 need a standard one, p.156. The two
factors only depend on the joint law of field and offset-zero profiles, so a standard extraction has the same ones.
from: OrdinaryStandardExtractionExists, Comparison_versions, NormalizedSphereLaw. -/
def OrdinaryStandardTransfer : Prop :=
  ∀ (ξ : Ioi (0:ℝ)) (D : ST2.DGMetric), ST2.IsCriticalDG ξ D →
    ∀ (Ω : Type) [MeasurableSpace Ω] (x : OrdinaryExtractions Ω), (x.val.passage ξ.val 0).DivergingUnits →
      ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (_ : StandardBorelSpace Ω') (y : OrdinaryExtractions Ω'),
        (y.val.passage ξ.val 0).DivergingUnits ∧
        (y.val.comparison ξ D).C 0 = (x.val.comparison ξ D).C 0 ∧
        (y.val.comparison ξ D).c 0 = (x.val.comparison ξ D).c 0

end CriticalFK.I01
