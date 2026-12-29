import CriticalFK.P888Plan
import CriticalFK.P607Marks
import CriticalFK.P626Normalize

/-! P1002: separate loop disintegration, the scalar disk integral, and
uniformity over all tests. The auxiliary field is integrated before any
conditional length is fixed. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P1002
open S49 ST3 P719
attribute [local irreducible] P607.halfTest P467.nrm

def diskTest (F : Core → ℝ≥0∞) (h : HField) : ℝ≥0∞ :=
  P607.halfTest (fun p => ∫⁻ Γ, F (p.1, Γ) ∂nest) 0 h

theorem measurable_diskTest {F : Core → ℝ≥0∞} (mF : Measurable F) :
    Measurable (diskTest F) := by
  have m : Measurable (fun p : PField × ℝ => ∫⁻ Γ, F (p.1, Γ) ∂nest) :=
    mF.lintegral_prod_right'.comp measurable_fst
  exact (P607.measurable_halfTest m).comp
    (measurable_id.prodMk measurable_const)

/-- A scalar test equality before length disintegration. -/
def NormalizedReadout : Prop := ∀ R : Reader, Reads R →
  ∀ V : MDuo → Core, P888.ViewVersion R V →
  ∀ F : Core → ℝ≥0∞, Measurable F → ∀ᵐ h ∂S41.D2,
    (∫⁻ ψ, P610.areaMean (fun p => F (V p)) (P467.nrm h, ψ)
      ∂(S41.heights 0 0).law) = diskTest F (P467.nrm h)

/-- The field-only conditional disk calculation. -/
def ScalarDisk : Prop := ∀ F : Core → ℝ≥0∞, Measurable F →
  ∀ᵐ q ∂P467.rho 2,
    (∫⁻ h, diskTest F (P467.nrm h) ∂P467.kb 2 q) =
      ∫⁻ y, F y ∂coreLaw (q.1 + q.2)

/-- Upgrade test-dependent exceptional sets using equality of measures. -/
def UniformKernel : Prop := ∀ V : MDuo → Core, Measurable V →
  (∀ v : ℝ, ∀ F : Core → ℝ≥0∞, Measurable F → ∀ᵐ q ∂P467.rho 2,
    (∫⁻ x, P610.areaMean (fun p => F (V p)) (P610.zeroLevel v x)
      ∂P467.kd 2 (S41.heights v v) q) =
        ∫⁻ y, F y ∂coreLaw (q.1 + q.2)) → P888.KernelLaw V

theorem conditional_scalar (hn : NormalizedReadout) (hd : ScalarDisk)
    (R : Reader) (hR : Reads R) (V : MDuo → Core)
    (hV : P888.ViewVersion R V) (v : ℝ)
    (F : Core → ℝ≥0∞) (mF : Measurable F) :
    ∀ᵐ q ∂P467.rho 2,
      (∫⁻ x, P610.areaMean (fun p => F (V p)) (P610.zeroLevel v x)
        ∂P467.kd 2 (S41.heights v v) q) =
          ∫⁻ y, F y ∂coreLaw (q.1 + q.2) := by
  have mg := P610.measurable_areaMean (mF.comp hV.measurable)
  filter_upwards [P467.ae_kb (Or.inl rfl) (hn R hR V hV F mF), hd F mF]
    with q hq he
  rw [← he]
  trans ∫⁻ h, ∫⁻ ψ,
    P610.areaMean (fun p => F (V p)) (P610.zeroLevel v (P467.nrm h, ψ))
    ∂(S41.heights v v).law ∂P467.kb 2 q
  · exact (P467.mean_kd 2 (S41.heights v v)
      (F := fun x => P610.areaMean (fun p => F (V p)) (P610.zeroLevel v x))
      (mg.comp (P610.measurable_zeroLevel v)) q).symm
  apply lintegral_congr_ae
  filter_upwards [hq] with h hh
  rw [← hh, ← P610.zeroLevel_law v]
  exact (lintegral_map
    (f := fun ψ => P610.areaMean (fun p => F (V p)) (P467.nrm h, ψ))
    (mg.comp (measurable_const.prodMk measurable_id))
    (P467.measurable_aff true (-v))).symm

theorem outline (hn : NormalizedReadout) (hd : ScalarDisk) (hu : UniformKernel) :
    P888.Gap3 := by
  intro R hR V hV
  exact hu V hV.measurable (conditional_scalar hn hd R hR V hV)

end CriticalFK.P1002
#print axioms CriticalFK.P1002.outline
