import CriticalFK.P1052Chart
import CriticalFK.P1052Cells
import CriticalFK.P1000
import CriticalFK.P1001
import CriticalFK.P1106
import CriticalFK.P1107
import CriticalFK.P1108

/-! P1052: the laws of one round, `P615.Gap2`. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P1052
open S49 ST3 P467 P610 S44

/-- The law of the normalized disk with a mark from its area. -/
theorem kernel_law : P888.Gap3 := P1002.Gap3_plan P1106.Gap1_of P1107.Gap2_of P1108.Gap3_of

theorem marked_sfinite : SFinite markedLaw := by
  have := P1002.sigma_D2
  have : SFinite duoLaw := by unfold duoLaw; infer_instance
  have e : markedLaw = duoLaw ⊗ₘ areaKernel := by
    ext B hB
    rw [marked_apply hB, Measure.compProd_apply hB]
    rfl
  rw [e]
  infer_instance

theorem dat_measurable (c1 : S41.C1) (c2 : S41.C2) (s : Side) {σ : List ℕ} (hσ : σ ≠ []) : AEMeasurable (P615.dat s σ) duoLaw :=
  (measurable_datV s σ).aemeasurable.congr (datV_ae c1 c2 s hσ)

theorem Gap2_of : CriticalFK.P615.Gap2 := by
  intro c1 c2 _ R hR
  obtain ⟨V, hV⟩ := P1000.Gap1_of c1 c2 R hR
  have hK := kernel_law R hR V hV
  refine ⟨marked_sfinite, fun s σ hσ => ⟨dat_measurable c1 c2 s hσ, occupied c1 c2 s hσ⟩, hV.mview, ?_,
    fun Φ mΦ => P888.whole mΦ, P888.lengths c1 c2, ?_, ?_⟩
  · intro Φ mΦ
    refine (lintegral_congr_ae ?_).trans (P1001.Gap2_of R hR V hV Φ mΦ)
    filter_upwards [hV.root] with p hp
    rw [hp]
    rfl
  · intro s σ hσ
    have h := hV.mcell c1 c2 s hσ
    exact ⟨h.1, (marked_fst_aemeasurable (dat_measurable c1 c2 s hσ)).restrict, h.2, incl_measurable c1 c2 s hσ⟩
  · intro s σ hσ Φ mΦ
    refine (lintegral_congr_ae ?_).trans (cells c1 c2 hV.measurable hK s hσ mΦ)
    filter_upwards [hV.cell s σ hσ] with p hp
    rw [hp]
    rfl

end CriticalFK.P1052
#print axioms CriticalFK.P1052.Gap2_of
