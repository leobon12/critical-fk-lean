import CriticalFK.S49Statements1
import CriticalFK.P88Main

/-! P601: the explicit chart centered at the area mark. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P601
open S49
attribute [local irreducible] chg

theorem ring_open (r : ℝ) : IsOpen (ring r) :=
  (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)

theorem points_ring (r : ℝ) : points (ringWin r) = ring r :=
  (ring_open r).interior_eq

theorem punctured_le_disk : pWin ≤ dWin := by
  intro u hu
  change u ∈ points (ringWin 0) at hu
  rw [points_ring] at hu
  exact P88.mem_disk.2 hu.2

abbrev InteriorMark := {z : ℂ // ‖z‖ < 1}

theorem one_add_ne_zero (z : InteriorMark) : 1 + (z : ℂ) ≠ 0 := by
  intro h
  have hz : (z : ℂ) = -1 := by linear_combination h
  have := z.property
  rw [hz, norm_neg, norm_one] at this
  exact lt_irrefl _ this

def rootPhase (z : InteriorMark) : ℂ := -(1 + (z : ℂ)) / (1 + star (z : ℂ))

theorem rootPhase_norm (z : InteriorMark) : ‖rootPhase z‖ = 1 := by
  have he : 1 + star (z : ℂ) = star (1 + (z : ℂ)) := by simp
  rw [rootPhase, norm_div, norm_neg, he, norm_star]
  exact div_self (norm_ne_zero_iff.2 (one_add_ne_zero z))

def rootAut (z : InteriorMark) : S04.DiskAut :=
  ⟨((z : ℂ), (rootPhase z)⁻¹), z.property, by rw [norm_inv, rootPhase_norm, inv_one]⟩

theorem rootMap_eq (z : InteriorMark) : rootMap z = S04.autInv (rootAut z) := by
  funext u
  simp only [S49.rootMap, S04.autInv, rootAut, rootPhase, div_inv_eq_mul]
  congr 1 <;> ring

theorem conf_rootMap (z : InteriorMark) : Conf (rootMap z) dWin dWin := by
  rw [rootMap_eq, show S04.autInv (rootAut z) = S04.autMap (P88.autI (rootAut z)) from
    funext (P88.autInv_eq (rootAut z))]
  exact P88.conf_aut _

theorem conf_discChart (z : InteriorMark) :
    Conf (fun u => Complex.log (S04.uncayley (rootMap z u))) pWin quantumStrip := by
  exact S06P9.conf_log.comp (P88.conf_uncayley.comp
    (S03S2.conf_mono (conf_rootMap z) punctured_le_disk))

theorem measurable_rootMap : Measurable (fun p : ℂ × ℂ => rootMap p.1 p.2) := by
  unfold S49.rootMap
  fun_prop

theorem measurable_discChart (u : ℂ) :
    Measurable (fun z : InteriorMark => Complex.log (S04.uncayley (rootMap z u))) := by
  have hm : Measurable (fun z : InteriorMark => rootMap z u) :=
    measurable_rootMap.comp (measurable_subtype_coe.prodMk measurable_const)
  unfold S04.uncayley
  exact Complex.measurable_log.comp
    ((measurable_const.mul (measurable_const.add hm)).div (measurable_const.sub hm))

theorem measurable_centeredField (γ : ℝ) :
    Measurable (fun p : S04.StripField × InteriorMark =>
      chg γ pWin (fun u => Complex.log (S04.uncayley (rootMap p.2 u))) p.1) :=
  S05M6.measurable_chg_family γ conf_discChart (fun u _ => measurable_discChart u)

end CriticalFK.P601
