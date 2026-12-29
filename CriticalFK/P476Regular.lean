import CriticalFK.P155Main
import CriticalFK.S44Bridge
import CriticalFK.S44StatementsTexts
import CriticalFK.S44StatementsMap

/-! P476: the regular critical readout, with the new geometry law. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped NNReal ENNReal Real
namespace CriticalFK.P476
open S04 S05 S07 P155 P230

theorem ae_read (h1 : S44.P5_3) (h3 : S44.CritMap_exists) {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) :
    ∀ᵐ p ∂S44.cutLaw z, P112.Marks p.1 ∧ P100.Fair p.2 ∧ Read p.1 p.2 := by
  have hs : 0 < z.1 + z.2 := add_pos hz.1 hz.2
  have h := h1 (z.1 + z.2) (z.1 / (z.1 + z.2)) hs (div_pos hz.1 hs)
    ((div_lt_one hs).2 (by linarith [hz.2]))
  have ez : ((z.1 + z.2) * (z.1 / (z.1 + z.2)), (z.1 + z.2) * (1 - z.1 / (z.1 + z.2))) = z := by
    refine Prod.ext ?_ ?_ <;> simp only <;> field_simp
    ring
  simp only [ez] at h
  obtain ⟨hread, hlaw, hev⟩ := h
  have hbp : AEMeasurable (fun p => branchPath (cutReadout 2 p)) (S44.cutLaw z) :=
    hread.2.1.comp_aemeasurable hread.1
  have c1 : ∀ᵐ v ∂cornerLaw z, (0 < v.1 ∧ v.1 < ⊤) ∧
      ∀ T : ℝ≥0, (T : ℝ≥0∞) < v.1 → S11.UniformClock v T := by
    filter_upwards [(P229.cornerLaw_spec hz).2.2.1, P229.U6_clockReadout_of z hz] with v a b
    exact ⟨⟨a.2.1, a.2.2.1⟩, b.1⟩
  rw [← hlaw.2.1] at c1
  have c2 := ae_of_ae_map hbp c1
  have := S44.critLaw_prob
  have c3 : ∀ᵐ p ∂S44.cutLaw z, P100.Fair p.2 :=
    Measure.quasiMeasurePreserving_snd.ae (S44.critLaw_fair h3)
  have c4 : ∀ᵐ p ∂S44.cutLaw z, P112.Marks p.1 :=
    Measure.quasiMeasurePreserving_fst.ae ((P228.ae_parent P158.l44 hz).mono fun d hd => hd.marks)
  filter_upwards [hev, c2, c3, c4] with p a1 a2 a3 a4
  exact ⟨a4, a3, a1.2.2.2.2.1, a2.2,
    late_of a4 a3 a1.2.2.2.2.1 a2.2 a2.1.1 a2.1.2 a1.2.2.1⟩


end CriticalFK.P476
