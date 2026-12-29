import CriticalFK.P601Critical
import CriticalFK.P131Law

/-! P601: subcritical area, including removal of the area mark. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal Classical
namespace CriticalFK.P601
open S04 S49 P88
attribute [local irreducible] chg

theorem qarea_map {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) {U V : Window}
    {h : Fld U} (H : Sk03.AreaGood γ h) {f : ℂ → ℂ} (hf : ConfOnto f V U) :
    (qArea γ (chg γ V f h)).map f = qArea γ h :=
  P53.map_eq_of_conf_values hf (P87.qArea_local γ _).1
    (P87.qArea_local γ _).1 (fun B hBV hB => (S03A4.area_chart hγ H hf.conf).2 B hBV hB)

theorem qarea_puncture {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) {h : Fld dWin}
    (H : Sk03.AreaGood γ h) (hn : qArea γ h {0} = 0) :
    qArea γ (chg γ pWin id h) = qArea γ h := by
  have hf : Conf id pWin dWin := S03S2.conf_incl punctured_le_disk
  have hp : qArea γ h (points pWin)ᶜ = 0 := by
    rw [points_p, compl_sdiff]
    exact measure_union_null hn (P87.qArea_local γ h).1
  ext B hB
  calc
    _ = qArea γ (chg γ pWin id h) (B ∩ points pWin) :=
      (measure_inter_conull (P87.qArea_local γ _).1).symm
    _ = qArea γ h (B ∩ points pWin) := by
      simpa only [image_id] using (S03A4.area_chart hγ H hf).2
        (B ∩ points pWin) inter_subset_right (hB.inter pWin.isOpen.measurableSet)
    _ = qArea γ h B := measure_inter_conull hp

theorem cayley_onto : ConfOnto S04.cayley hWin dWin := by
  refine ⟨conf_cayley.diff, conf_cayley.maps, conf_cayley.inj, fun w hw => ?_⟩
  exact ⟨uncayley w, conf_uncayley.maps hw, cayley_uncayley (ne_one_of (mem_disk.1 hw))⟩

theorem qarea_disk_half {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) {h : HField}
    (H : Sk03.AreaGood γ h) :
    qArea γ (chg γ dWin uncayley h) = (qArea γ h).map S04.cayley := by
  have hd := (S03A4.area_chart hγ H conf_uncayley).1
  have hc : chg γ hWin S04.cayley (chg γ dWin uncayley h) = h := by
    rw [chg_comp γ conf_uncayley conf_cayley]
    exact (S03S2.chg_congr' γ (V := hWin) (g := id) (fun z hz => uncayley_cayley (le_of_lt hz)) h).trans
      (chg_id γ h)
  have he := qarea_map hγ hd cayley_onto
  rw [hc] at he
  exact he.symm

theorem below_punctured_half {γ : ℝ} (hγ : Subcritical γ) {h : HField}
    (H : Sk03.AreaGood γ h) (hn : ∀ z, qArea γ h {z} = 0) :
    S41.area γ (chg γ pWin uncayley h) = P104.AM γ h := by
  have hmem := P90.sub_mem hγ
  have hd := (S03A4.area_chart hmem H conf_uncayley).1
  have hn0 : qArea γ (chg γ dWin uncayley h) {0} = 0 := by
    rw [(S03A4.area_chart hmem H conf_uncayley).2 {0}
      (singleton_subset_iff.2 (mem_disk.2 (by simp))) (measurableSet_singleton _), image_singleton, hn]
  have he : chg γ pWin id (chg γ dWin uncayley h) = chg γ pWin uncayley h := by
    rw [chg_comp γ conf_uncayley (S03S2.conf_incl punctured_le_disk)]
    rfl
  unfold S41.area
  rw [ite_eq_right hγ.2.ne]
  change (ENNReal.ofReal (2 * (2 - γ)))⁻¹ • qArea γ (chg γ pWin uncayley h) = _
  rw [← he, qarea_puncture hmem hd hn0, qarea_disk_half hmem H]
  rfl

theorem qarea_noatoms_chg {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) {U V : Window}
    {h : Fld U} (H : Sk03.AreaGood γ h) (hn : ∀ z, qArea γ h {z} = 0)
    {f : ℂ → ℂ} (hf : Conf f V U) : ∀ z, qArea γ (chg γ V f h) {z} = 0 := by
  intro z
  by_cases hz : z ∈ points V
  · rw [(S03A4.area_chart hγ H hf).2 {z} (singleton_subset_iff.2 hz)
      (measurableSet_singleton _), image_singleton, hn]
  · exact measure_mono_null (singleton_subset_iff.2 hz) (P87.qArea_local γ _).1

#print axioms below_punctured_half
end CriticalFK.P601
