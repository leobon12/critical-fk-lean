import CriticalFK.S32StatementsTransfer
import MoT.S03A9AD

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal Classical
namespace CriticalFK.P53

theorem measurable_boundaryBelow (γ : ℝ) {U : Window} {I : Set ℝ}
    (hI : FlatEdge U I) :
    Measurable (S04.boundaryBelow γ I : Fld U → Measure ℝ) := by
  apply Measure.measurable_of_measurable_coe
  intro B hB
  simp only [S04.boundaryBelow, Measure.smul_apply, smul_eq_mul]
  exact ((Measure.measurable_coe hB).comp (MoT.S03A2M.edge_borel γ hI).1).const_mul _

theorem boundaryBelow_add {U : Window} {I : Set ℝ} (hI : FlatEdge U I)
    {γ : ℝ} {h : Fld U} (H : MoT.Sk03.EdgeGood γ I h)
    {F : ℂ → ℝ} (hF : ContinuousOn F (points U ∪ onLine I)) :
    S04.boundaryBelow γ I (h + regular U F) =
      (S04.boundaryBelow γ I h).withDensity
        (fun x => ENNReal.ofReal (Real.exp (γ / 2 * F (x : ℂ)))) := by
  simp only [S04.boundaryBelow, MoT.S03A9A.edge_add hI H hF,
    withDensity_smul_measure]

theorem R3_SubcriticalWeyl_of : S32.R3_SubcriticalWeyl := by
  intro U I hI γ hγ
  refine ⟨measurable_boundaryBelow γ hI, ?_⟩
  intro P _ hP
  filter_upwards [MoT.S03A9A.edge_good hγ hI hP] with h hh
  exact fun F hF => boundaryBelow_add hI hh hF

end CriticalFK.P53
