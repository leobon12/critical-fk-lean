import CriticalFK.P705Defs
import CriticalFK.P545Local

/-! P705: `CompactLocality` (all profiles in a compact K at once) from the locality inside a whole wall for ONE surface,
`P545.SharedWall`, which is `P545.Gap1`. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P705
open I01

/-- A sequence of pairs as a pair of sequences. -/
def unzipProfiles (w : ℕ → ℝ≥0∞ × ℝ≥0∞) : PassageProfiles := (fun q => (w q).1,fun q => (w q).2)

theorem unzipProfiles_measurable : Measurable unzipProfiles := by unfold unzipProfiles; fun_prop

theorem CompactLocality_of (hw : P545.SharedWall) (hC : S02.CLE4SphereLaw) (hU : S10.U6_1b) (hh : S10.U6_1h)
    (hc : I01.OrdinarySurfaceCompanion) (h : I01.P8_7_actual) : CompactLocality := by
  intro Ω _ x ξ i _ K U hK
  have hx := x.property.1
  have hi := P545.fieldInputs hC hU
  obtain ⟨c⟩ := P545.carrier_exists hc (P513.FieldCompanionExtension_of hC hU) hx ξ i
  have := c.prob hi
  obtain ⟨Q, hQ, hl⟩ := c.local_on hw h hC hU hh hK U
  have hF := (P545.ordinaryFields_measurable hx).aemeasurable (μ := ordinaryFieldLaw x.val)
  have hk := c.free h hi hK P545.costOf_measurable
  simp only [← P545.readK_passOf] at hk
  have h1 := c.kernel_eq hx hi (P545.readK_measurable K) hk
  have hY : Measurable fun ω : OrdinaryFieldSample Ω => P545.readK K (ordinaryProfiles x.val ξ i ω.1) :=
    (P545.readK_measurable K).comp ((P545.ordinaryProfiles_measurable hx ξ i).comp measurable_fst)
  have h2 := condDistrib_comp hF hY.aemeasurable unzipProfiles_measurable
  refine ⟨Q.map unzipProfiles, Kernel.IsMarkovKernel.map _ unzipProfiles_measurable, ?_⟩
  have h3 := (c.fields_ac hx hi).ae_le hl
  filter_upwards [ae_of_ae_map hF h1, ae_of_ae_map hF h2, ae_of_ae_map hF h3] with ω a1 a2 a3 hw
  have e : condDistrib (unzipProfiles ∘ fun ω : OrdinaryFieldSample Ω => P545.readK K (ordinaryProfiles x.val ξ i ω.1))
      (ordinaryFields x.val) (ordinaryFieldLaw x.val) (ordinaryFields x.val ω) =
        Q.map unzipProfiles (S16.localFields U (ordinaryFields x.val ω)) := by
    rw [a2, Kernel.map_apply _ unzipProfiles_measurable, a1, Kernel.map_apply _ unzipProfiles_measurable]
    exact congrArg (Measure.map unzipProfiles) (a3 hw)
  exact e

end CriticalFK.P705

#print axioms CriticalFK.P705.CompactLocality_of
