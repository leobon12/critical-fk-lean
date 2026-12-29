import CriticalFK.P1309Chart

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical
namespace CriticalFK.P1309
open S10 P801 P1081 P1183 P201
open SupercriticalConformalCovariance (confPushTest)
open SupercriticalConformalCovariance.ZBConformal (integral_mul_confPushTest)

section Tests
variable (D : SphereSample) {a : ℂ} (ha : pt a ∉ closure (D.wall.side D.side))

def backTest (ψ : Test D.U) : Test (smp D ha).U :=
  up (confPushTest (forward D ha) ψ)

theorem backTest_coe (ψ : Test D.U) :
    ⇑(backTest D ha ψ) = confPushTest (forward D ha) ψ := coe_up _

theorem backTest_field : ∀ᵐ ω : D.Ω ∂D.P, ∀ ψ : Test D.U,
    (smp D ha).h ω (backTest D ha ψ) = D.h ω ψ := by
  letI := D.probability
  filter_upwards [ext_ae (P := D.P) (bd D ha) D.c (measurable_fk D ha) (fk_char D ha)] with ω hω ψ
  have he : (smp D ha).h ω (backTest D ha ψ) =
      D.h ω (confPushTest (bij D.valid ha) (confPushTest (forward D ha) ψ)) :=
    (P1183.restrict_apply ((smp D ha).h ω) (confPushTest (forward D ha) ψ)).symm.trans
      (congrArg (fun T => T (confPushTest (forward D ha) ψ)) hω)
  exact he.trans (congrArg (D.h ω)
    (Lib.N48_2Fin.Prj.push_inv (forward D ha) (bij D.valid ha) (fun _ _ => bk_inv a) ψ))

theorem backTest_green (B : Layer) (ψ : Test D.U) :
    gv (off (smp D ha).U B : Set ℂ) (backTest D ha ψ) =
      gv (off D.U (backLayer D ha B) : Set ℂ) ψ := by
  let O := off D.U (backLayer D ha B)
  let O' := off (smp D ha).U B
  have he : fw a '' (O : Set ℂ) = (O' : Set ℂ) \ {0} := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨(tr_off (chart D ha) (off_le _ _ hz)).1 hz,
        (fw_mem D ha (off_le _ _ hz)).2⟩
    · rintro ⟨hw, hw0⟩
      have hp : w ∈ punct (smp D ha).U := ⟨off_le _ _ hw, hw0⟩
      have hz := (bij D.valid ha).2.mapsTo hp
      exact ⟨bk a w, (tr_off (chart D ha) hz).2 (by rwa [fw_bk D ha hp]),
        fw_bk D ha hp⟩
  rw [← gv_punct (off (smp D ha).U B) 0, gv_coe _ (backTest_coe D ha ψ)]
  exact Lib.N4_1.greenCov_subdomain_transport (forward D ha) (off_le _ _)
    O.isOpen (O'.isOpen.sdiff isClosed_singleton) he ψ ψ

theorem backTest_rch (B : Layer) (ψ : Test D.U) :
    rch (smp D ha).U B (backTest D ha ψ) = rch D.U (backLayer D ha B) ψ := by
  unfold rch
  rw [backTest_green, backTest_coe, integral_mul_confPushTest]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  change layerMean (smp D ha).U B (fw a z) * ψ z =
    layerMean D.U (backLayer D ha B) z * ψ z
  by_cases hz : z ∈ D.U
  · rw [tr_mean (chart D ha) hz]
  · have he : ψ z = 0 := ψ.zero_on_compl hz
    rw [he, mul_zero, mul_zero]

end Tests
end CriticalFK.P1309
