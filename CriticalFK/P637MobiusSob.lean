import CriticalFK.P637SphereField
import CriticalFK.P637SobolevLocal
import CriticalFK.S50Statements1
import CriticalFK.P46PlanarCharts

/-! P637: two regular sphere charts give regularity in every Möbius chart. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set IGBlueprint MoT
open scoped Classical

namespace CriticalFK.P637
open ST2 S01 MoT.S06O2

def inverseSphere : Sphere ≃ₜ Sphere :=
  (P10.exists_frac 0 1 1 0 (by norm_num)).choose

theorem inverseSphere_values (z : Sphere) : inverseSphere z = P10.frac 0 1 1 0 z :=
  (P10.exists_frac 0 1 1 0 (by norm_num)).choose_spec z

theorem inverseSphere_mobius : IsMobius inverseSphere :=
  ⟨0, 1, 1, 0, by norm_num, inverseSphere_values⟩

theorem inverseSphere_zero : inverseSphere (pt 0) = pole := by
  simp [inverseSphere_values]

theorem inverseSphere_pt {z : ℂ} (hz : z ≠ 0) :
    inverseSphere (pt z) = pt (1 / z) := by
  simp [inverseSphere_values, hz]

theorem inverseSphere_symm_pole : inverseSphere.symm pole = pt 0 := by
  apply inverseSphere.injective
  rw [Homeomorph.apply_symm_apply, inverseSphere_zero]

theorem criticalCylinder_inverse_sobolev :
    ∀ᵐ ω ∂shapeLaw, NegSobolev (1 / 8)
      (localField 2 (recoordinate 2 (criticalCylinderState ω).1 inverseSphere)) := by
  have hsob := (Measure.quasiMeasurePreserving_snd
    (μ := vectorWiener) (ν := vectorWiener.prod lateralLaw)).ae
    (Measure.quasiMeasurePreserving_snd.ae S15O3.ae_latC)
  have hinv := (Measure.quasiMeasurePreserving_snd
    (μ := vectorWiener) (ν := vectorWiener.prod lateralLaw)).ae
    (Measure.quasiMeasurePreserving_snd.ae P11.lateral_inverse_regular)
  filter_upwards [P49.radialDeficit_good, hsob, hinv, P54.critical_round_rep]
    with ω hr hY hI hrep
  obtain ⟨Z, hZ, heZ⟩ := hI
  have hX := criticalRadial_good (hr 0)
  have hX' := goodPath_reverse hX
  have hk := S15O3.radField_neg 2 hX' hZ
  have he : localField 2 (recoordinate 2 (criticalCylinderState ω).1 inverseSphere) =
      radField 2 (fun t => criticalRadial ω (-t)) Z := by
    apply localField_eq_of_deleted hk
    rw [P46.recoordinate_chg _ _ inverseSphere_mobius S04C1.conf_inv_plane
      (fun z hz => inverseSphere_pt ((S03F3.mem_deleted z).1 hz)),
      criticalCylinder_eq_rad (hr 0) hY hrep, S04C1.rest_rad le_top hX]
    rw [S04C1.chg_rad S04C1.conf_inv_plane hX hX' (fun z hz hz0 => ?_) _, heZ,
      ← S04C1.rest_rad le_top hX']
    rw [S04C1.corr_inv hz0]
    simp only [SRO3.rad, one_div, norm_inv, Real.log_inv]
    ring
  rwa [he]

theorem recoordinate_chart_sobolev {H : HMinusOne}
    (hh : NegSobolev (1 / 8) (localField 2 H))
    (N : Sphere ≃ₜ Sphere) (hN : IsMobius N) {a b c d : ℂ}
    (hd : a * d - b * c ≠ 0) (hv : ∀ z, N z = P10.frac a b c d z) :
    NegSobolev (1 / 8)
      (restrictField (P10.mobiusWindow c d) (localField 2 (recoordinate 2 H N))) := by
  rw [P46.recoordinate_chg H N hN (P10.mobiusLocal_conf a b c d hd)
    (fun z hz => by rw [hv, P10.frac_pt, if_neg hz]; rfl), P11.restrict_top]
  exact S15O3.chg_neg 2 (P10.mobiusLocal_conf a b c d hd) (by norm_num) (by norm_num) hh

theorem mobius_sobolev {H : HMinusOne}
    (hh : NegSobolev (1 / 8) (localField 2 H))
    (hi : NegSobolev (1 / 8) (localField 2 (recoordinate 2 H inverseSphere)))
    (N : Sphere ≃ₜ Sphere) (hN : IsMobius N) :
    NegSobolev (1 / 8) (localField 2 (recoordinate 2 H N)) := by
  let M := N.trans inverseSphere.symm
  have hM : IsMobius M := P46.isMobius_trans inverseSphere.symm N
    (P46.isMobius_symm _ inverseSphere_mobius) hN
  obtain ⟨a, b, c, d, hd, hv⟩ := hN
  obtain ⟨a', b', c', d', hd', hv'⟩ := hM
  have hN : IsMobius N := ⟨a, b, c, d, hd, hv⟩
  have hM : IsMobius M := ⟨a', b', c', d', hd', hv'⟩
  have hcomp : recoordinate 2 (recoordinate 2 H inverseSphere) M = recoordinate 2 H N := by
    rw [P46.recoordinate_comp H inverseSphere M inverseSphere_mobius hM]
    congr 1
    ext z
    exact inverseSphere.apply_symm_apply (N z)
  have h1 := recoordinate_chart_sobolev hh N hN hd hv
  have h2 := recoordinate_chart_sobolev hi M hM hd' hv'
  rw [hcomp] at h2
  let V : Bool → Window := fun i => if i then P10.mobiusWindow c' d' else P10.mobiusWindow c d
  apply sobolev_finite_cover V (fun _ => le_top) ?_ (by norm_num) (by norm_num)
  · intro i
    cases i
    · exact h1
    · exact h2
  · intro z hz
    by_cases hden : c * z + d ≠ 0
    · exact mem_iUnion.2 ⟨false, hden⟩
    · have hnp : N (pt z) = pole := by
        rw [hv]
        change P10.frac a b c d (pt z) = pole
        rw [P10.frac_pt, if_pos (not_ne_iff.1 hden)]
      have hmp : M (pt z) = pt 0 := by
        change inverseSphere.symm (N (pt z)) = pt 0
        rw [hnp, inverseSphere_symm_pole]
      exact mem_iUnion.2 ⟨true, (P10.frac_finite ((hv' _).symm.trans hmp)).1⟩

theorem criticalCylinder_tame : ∀ᵐ ω ∂shapeLaw, S50.Tame (criticalCylinderState ω) := by
  filter_upwards [criticalCylinder_sobolev, criticalCylinder_inverse_sobolev] with ω h h'
  exact mobius_sobolev h h'

end CriticalFK.P637
