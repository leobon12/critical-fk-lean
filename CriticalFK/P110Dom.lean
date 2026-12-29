import CriticalFK.P100Cov
import CriticalFK.P106Ae
import CriticalFK.P110Rel
import CriticalFK.P110Auto
import CriticalFK.P104Run

/-! P110: the component of the target, for a parent with any two marks, is the Loewner domain read in
the chart of the parent. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped NNReal ENNReal
namespace CriticalFK.P110
open S05
open S04 (DiskAut autMap)
open P106 (Gen drv dom)

theorem scaled_one (g : Geometry) : P100.Scaled 1 g g where
  pos := one_pos
  full s := by simp
  driver s := by simp
  force s := by simp
  exc s e := by simp

/-- The automorphism which carries the marks `-1, 1` to the marks of `d`. -/
theorem cov_std (γ : ℝ) {d : MarkedD} (hd : P112.Marks d) :
    ∃ (A : DiskAut) (h : S04.StripField), P100.Cov γ A 1 d (fieldParent h) := by
  have hx : ‖d.1.2‖ = 1 := hd.1
  have hm := P101.mid_im hd.1 hd.2.1 hd.2.2
  have hm1 := P101.mid_norm d.1.2 d.2
  refine ⟨aut hx hm1 hm one_pos, (pulledDisk γ d.1.1 (autMap (aut hx hm1 hm one_pos))).1, hd, ?_, fun w hw => ?_, ?_, ?_⟩
  · exact ⟨show ‖(-1 : ℂ)‖ = 1 by simp, show ‖(1 : ℂ)‖ = 1 by simp, show (-1 : ℂ) ≠ 1 by norm_num⟩
  · have e : P101.mid (fieldParent (pulledDisk γ d.1.1 (autMap (aut hx hm1 hm one_pos))).1).1.2
        (fieldParent (pulledDisk γ d.1.1 (autMap (aut hx hm1 hm one_pos))).1).2 = Complex.I := P106.mid_strip
    rw [e]
    show autMap _ (Mo (-1) Complex.I w) = _
    have h1 : ‖S04.cayley w‖ ≤ 1 := by
      rw [← P106.cayley_mo hw]
      rcases hw.eq_or_lt with h | h
      · exact (mo_real (by simp) Complex.norm_I (by simp) h.symm).le
      · exact (mo_lt (by simp) Complex.norm_I (by simp) h).le
    rw [P106.cayley_mo hw, aut_apply hx hm1 hm one_pos h1 (P101.cayley_ne_one _), P101.uncayley_cayley hw]
    simp
  · show autMap _ 1 = d.2
    rw [aut_one]
    exact P101.mid_sq hd.1 hd.2.1
  · exact P104.unit_pulled γ d.1.1 (P88.conf_aut _)

/-- **The component of the target.** -/
theorem target_dom {d : MarkedD} (hd : P112.Marks d) {g : Geometry} (hg : Gen g) (s : ℝ≥0) :
    targetComponent d g s = Mo d.1.2 (P101.mid d.1.2 d.2) '' dom g s := by
  obtain ⟨A, h, k⟩ := cov_std 1 hd
  have h1 := k.target (scaled_one g) ⟨hg.tame, hg.full0⟩ s
  rw [one_mul] at h1
  rw [← h1, P106.target_eq h hg, image_image]
  refine image_congr fun w hw => ?_
  have hw' : 0 ≤ w.im := le_of_lt hw.1
  have h2 := k.chart w hw'
  have e : P110.Mo (fieldParent h).1.2 (P101.mid (fieldParent h).1.2 (fieldParent h).2) w = S04.cayley w := by
    rw [show P101.mid (fieldParent h).1.2 (fieldParent h).2 = Complex.I from P106.mid_strip]
    exact P106.cayley_mo hw'
  rw [e] at h2
  rw [h2]; simp

end CriticalFK.P110
