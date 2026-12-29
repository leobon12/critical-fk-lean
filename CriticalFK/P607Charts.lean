import CriticalFK.P607Center
import CriticalFK.P603Mob

/-! P607: identification of the canonical pointed chart with the charts in S49. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P607
open S04 S49 P104

theorem plus_ne {z : ℂ} (hz : ‖z‖ < 1) : 1 + z ≠ 0 := by
  intro he
  have h : z = -1 := eq_neg_of_add_eq_zero_right he
  simpa [h] using hz

def toPoint (z : ℂ) (hz : ‖z‖ < 1) : DiskAut :=
  ⟨(z, -(1 + star z) / (1 + z)), hz, by
    rw [norm_div, norm_neg, show 1 + star z = star (1 + z) by simp, norm_star]
    exact div_self (norm_ne_zero_iff.2 (plus_ne hz))⟩

def fromPoint (z : ℂ) (hz : ‖z‖ < 1) : DiskAut := P88.autI (toPoint z hz)

theorem toPoint_zero {z : ℂ} (hz : ‖z‖ < 1) : autMap (toPoint z hz) z = 0 := by
  simp [autMap, toPoint]

theorem toPoint_root {z : ℂ} (hz : ‖z‖ < 1) : autMap (toPoint z hz) (-1) = 1 := by
  have h1 := plus_ne hz
  have h2 : 1 + star z ≠ 0 := plus_ne (by simpa using hz)
  change (-(1 + star z) / (1 + z)) * (-1 - z) / (1 - star z * -1) = 1
  simp only [mul_neg, mul_one, sub_neg_eq_add]
  field_simp [h1, h2]
  <;> ring

theorem fromPoint_zero {z : ℂ} (hz : ‖z‖ < 1) : autMap (fromPoint z hz) 0 = z := by
  rw [← toPoint_zero hz]
  exact P88.autI_autMap _ hz.le

theorem fromPoint_root {z : ℂ} (hz : ‖z‖ < 1) : autMap (fromPoint z hz) 1 = -1 := by
  have he := P88.autI_autMap (toPoint z hz) (z := -1) (by norm_num)
  rwa [toPoint_root hz] at he

theorem fromPoint_map {z : ℂ} (hz : ‖z‖ < 1) (u : ℂ) :
    autMap (fromPoint z hz) u = rootMap z u := by
  rw [fromPoint, ← P88.autInv_eq]
  have he : u / (toPoint z hz).1.2 = -(1 + z) / (1 + star z) * u := by
    change u / (-(1 + star z) / (1 + z)) = _
    have h1 := plus_ne hz
    have h2 : 1 + star z ≠ 0 := plus_ne (by simpa using hz)
    field_simp [h1, h2]
    <;> ring
  unfold autInv
  rw [he]
  dsimp only [toPoint, S49.rootMap]
  congr 1 <;> ring

theorem conf_rootMap {z : ℂ} (hz : ‖z‖ < 1) : Conf (rootMap z) pWin dWin := by
  have he : rootMap z = autMap (fromPoint z hz) := (funext (fromPoint_map hz)).symm
  rw [he]
  exact S03S2.conf_mono (P88.conf_aut _) P603.p_le_d

theorem centered_zero (γ : ℝ) (h : S04.DiskField) :
    centered γ h 0 1 = chg γ pWin id h := by
  unfold centered
  rw [pointField_eq]
  have he : back (-Real.log (Sk26.rootAt (mk1 1) 0).im)
      (-Real.exp (-Real.log (Sk26.rootAt (mk1 1) 0).im) *
      (Sk26.rootAt (mk1 1) 0).re) (mk1 1) = S04.cayley := by
    funext w
    simp [mk1, Sk26.rootAt, back]
  rw [he, chg_comp γ P88.conf_cayley conf_uncayley_p]
  apply S03S2.chg_congr'
  intro u hu
  exact P88.cayley_uncayley (fun he => by
    have h := (P603.mem_p.1 hu).2
    simpa [he] using h)

theorem centered_rootMap (γ : ℝ) (h : S04.DiskField) {z : ℂ} (hz : ‖z‖ < 1) :
    centered γ h z (-1) = chg γ pWin (rootMap z) h := by
  have he := centered_aut γ (fromPoint z hz) h (z := 0) (r := 1) (by simp) (by simp)
  rw [fromPoint_zero hz, fromPoint_root hz, centered_zero] at he
  rw [← he]
  change chg γ pWin id (chg γ dWin (autMap (fromPoint z hz)) h) = _
  have hi : Conf id pWin dWin := ⟨differentiableOn_id, injOn_id _, P603.p_le_d⟩
  rw [chg_comp γ (P88.conf_aut _) hi]
  apply S03S2.chg_congr'
  intro u _
  exact fromPoint_map hz u

end CriticalFK.P607
#print axioms CriticalFK.P607.centered_rootMap
