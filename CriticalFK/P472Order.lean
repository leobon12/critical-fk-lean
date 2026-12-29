import CriticalFK.P472Box
import CriticalFK.P114Restart
import CriticalFK.P114Born
import IGBlueprint.Lib.N8_3FinReal
import IGBlueprint.Lib.N4_5ZB
import InteractingSLE.Foundations.Loewner.YuanSimpleApproxTrans
import InteractingSLE.Spec.Sec7.SideHeightGeom

/-! P472, part 27: the order of the boundary points of a state. A point of the side `i` lies on the curve after the time `s`, or it and all
points behind it are boundary points of the state at the time `s`. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal
namespace CriticalFK.P472
open S05 S44 P112
open P106 (Gen drv dom)
open P114 (sg Alv rl tch tgt pp Aff)
open QuantumZipper (H Hbar fwdMap fwdMapInv fwdHull IsForwardSol)
open QuantumZipper.RS (shiftDrive)
open InteractingSLE (IsLoewnerTrace)
open InteractingSLE.YuanSimpleApprox (trMap trMap_trMap trMap_zero trMap_mapsTo_Hbar trMap_zero_left isLoewnerTrace_shift')

/-- Points behind an image are images. -/
theorem alive_up {V : ℝ → ℝ} {η : ℝ → ℂ} (hη : IsLoewnerTrace V η) (hV : Continuous V) (hV0 : V 0 = 0) (i : Bool) {ρ : ℝ} (hρ : 0 ≤ ρ) {z x' : ℝ}
    (hz : 0 < z) (ha : Alv V (sg i * z) ρ) (hx : rl V i ρ z ≤ x') : ∃ z' ≥ z, Alv V (sg i * z') ρ ∧ rl V i ρ z' = x' := by
  have al : ∀ y ≥ z, Alv V (sg i * y) ρ := fun y hy => P114.alv_mono hV hV0 i hρ hz hy ha
  have hB := hη.hasBdryLimits hV hV0 hρ
  have val : ∀ y ≥ z, extendFrom H (fwdMapInv V ρ) ((sg i * rl V i ρ y : ℝ) : ℂ) = ((sg i * y : ℝ) : ℂ) := fun y hy => by
    obtain ⟨w, hw⟩ := al y hy
    rw [← P114.rl_eq hV i hρ ⟨w, hw⟩, InteractingSLE.fwdMap_eq_of_isForwardSol hV hw ⟨hρ, le_rfl⟩]
    exact InteractingSLE.Sec7.SideHeight.extendFrom_eq_of_isForwardSol' hB hV hV0 hρ (InteractingSLE.ofReal_mem_Hbar _) hw
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := ρ)).exists_bound_of_continuousOn hV.continuousOn
  set C := 24 * M + 8 * Real.sqrt ρ
  have far : ∀ y ≥ z, y - C ≤ rl V i ρ y := fun y hy => by
    have h1 := IGBlueprint.Lib.N8_3Fin.norm_ext_sub_le hη hV hV0 hρ (fun r hr => by simpa using hM r hr) (InteractingSLE.ofReal_mem_Hbar (sg i * rl V i ρ y))
    rw [show IGBlueprint.Lib.N8_3Fin.ext V ρ ((sg i * rl V i ρ y : ℝ) : ℂ) = _ from val y hy, ← Complex.ofReal_sub, Complex.norm_real, ← mul_sub, norm_mul] at h1
    have h2 : ‖sg i‖ = 1 := by cases i <;> simp [sg]
    rw [h2, one_mul, Real.norm_eq_abs] at h1
    linarith [le_abs_self (y - rl V i ρ y)]
  have hc : ContinuousOn (rl V i ρ) (Icc z (max z (x' + C))) := fun y hy => by
    have h1 : ContinuousAt (fwdMap V ρ) ((sg i * y : ℝ) : ℂ) := by
      have : IGBlueprint.Lib.N5_4Fin.Alive V ((sg i * y : ℝ) : ℂ) ρ := al y hy.1
      exact (this.differentiableAt hV hρ).continuousAt
    have h2 : ContinuousAt (fun y : ℝ => ((sg i * y : ℝ) : ℂ)) y := by fun_prop
    exact (continuousAt_const.mul (Complex.continuous_re.continuousAt.comp (ContinuousAt.comp (f := fun y : ℝ => ((sg i * y : ℝ) : ℂ)) h1 h2))).continuousWithinAt
  have h3 := far _ (le_max_left z (x' + C))
  obtain ⟨z', h4, h5⟩ := intermediate_value_Icc (le_max_left z (x' + C)) hc ⟨hx, by linarith [le_max_right z (x' + C)]⟩
  exact ⟨z', h4.1, al z' h4.1, h5⟩

/-- The boundary value of the chart of a time. -/
def bv (g : Geometry) (t : ℝ≥0) (x : ℝ) : ℂ := extendFrom H (fwdMapInv (drv g) t) (x : ℂ)

/-- **The dichotomy.** -/
theorem split_line {d : MarkedD} (hd : Marks d) {g : Geometry} (hg : Gen g) {s u : ℝ≥0} (hsu : s ≤ u) (i : Bool) {x : ℝ} (hx : 0 < x) :
    bv g u (sg i * x) ∈ g.full '' Icc s u ∨ ∀ x' ≥ x, ∃ z : ℝ, bv g u (sg i * x') = bv g s z := by
  have hη := P114.tl_trace hg
  have hW := hg.drv_cont
  have hW0 := hg.drv_zero
  have hsu' : (s : ℝ) ≤ u := NNReal.coe_le_coe.2 hsu
  have hs0 := s.coe_nonneg
  set V := shiftDrive (drv g) s with hV
  have hVc : Continuous V := QuantumZipper.RS.continuous_shiftDrive hW s
  have hV0 : V 0 = 0 := by simp [hV, shiftDrive]
  have hηV := isLoewnerTrace_shift' hη hW hW0 hs0
  set ρ : ℝ := u - s with hρ
  have hρ0 : 0 ≤ ρ := sub_nonneg.2 hsu'
  have hB := hηV.hasBdryLimits hVc hV0 hρ0
  have comp : ∀ y : ℝ, bv g u y = trMap (drv g) 0 s (trMap (drv g) s u (y : ℂ)) := fun y => by
    rw [trMap_trMap hη hW hW0 le_rfl hs0 hsu' (InteractingSLE.ofReal_mem_Hbar y), trMap_zero_left hW0]; rfl
  set v := trMap (drv g) s u ((sg i * x : ℝ) : ℂ) with hv
  have hvb : v ∈ Hbar := trMap_mapsTo_Hbar hη hW hW0 hs0 hsu' (InteractingSLE.ofReal_mem_Hbar _)
  by_cases h1 : v ∈ InteractingSLE.loewnerTip V '' Icc 0 ρ
  · obtain ⟨r, hr, e⟩ := h1
    left
    rw [comp, ← hv, ← e, trMap_zero_left hW0, (hη.isLoewnerTrace_shift_and_extendFrom hW hW0 hs0).2 r hr.1]
    refine ⟨(s + r).toNNReal, ⟨?_, ?_⟩, rfl⟩
    · exact NNReal.le_toNNReal_of_coe_le (by linarith [hr.1])
    · exact Real.toNNReal_le_iff_le_coe.2 (by linarith [hr.2])
  rcases (show 0 ≤ v.im from hvb).lt_or_eq with h2 | h2
  · -- the value is an inner point of the earlier state
    left
    have e1 : trMap (drv g) 0 s v = fwdMapInv (drv g) s v := by
      rw [trMap_zero_left hW0]
      exact InteractingSLE.extendFrom_H_eq (InteractingSLE.continuousOn_fwdMapInv hW hW0 hs0) h2
    have h3 : bv g u (sg i * x) ∈ dom g s := by rw [comp, ← hv, e1]; exact (P106.inv_mem hg s h2)
    obtain ⟨A, B, hA⟩ := P114.exists_aff hd hg u
    have h4 := P114.tch_real hd hg hA (sg i * x)
    have hn := P114.pp_norm (P114.tgt_spec hd hg.tame hg.full0 u).1 (A * (sg i * x) + B)
    rcases tch_edge hd hg u hn with h5 | ⟨r, hr, e⟩
    · rw [h4] at h5
      have := P114.ma_bij hd |>.mapsTo h3.1
      rw [mem_ball_zero_iff] at this
      exact absurd h5 this.ne
    · rw [h4, P114.ma_trace hd hg.tame] at e
      have e2 : g.full r = bv g u (sg i * x) := P114.ma_inj hd (hg.tame.2 r) (show (0 : ℝ) ≤ (bv g u (sg i * x)).im from le_of_lt h3.1) e
      refine ⟨r, ⟨?_, hr⟩, e2⟩
      by_contra k
      rw [← e2] at h3
      exact h3.2 (P114.trace_hull hg (not_le.1 k).le h3.1)
  · -- a real point which is alive
    right
    have e1 : v = ((v.re : ℝ) : ℂ) := Complex.ext (by simp) (by rw [Complex.ofReal_im]; exact h2.symm)
    obtain ⟨h3, h4⟩ := IGBlueprint.Lib.N8_3Fin.alive_of_value hηV hVc hV0 hρ0 (x := sg i * x) (y := v.re) (by rw [← e1]; rfl) (by rwa [← e1])
    have hy0 : v.re ≠ 0 := by
      intro k
      refine h1 ⟨0, ⟨le_rfl, hρ0⟩, ?_⟩
      rw [e1, k, hηV.1]; simp
    -- the side
    have key : ∃ z, 0 < z ∧ v.re = sg i * z := by
      by_contra k
      push Not at k
      have h5 : 0 < sg (!i) * v.re := by
        have h6 := k (sg i * v.re)
        rw [P114.sg_sq] at h6
        have h7 : sg i * v.re ≤ 0 := not_lt.1 fun h => h6 h rfl
        have h8 : sg (!i) = - sg i := by cases i <;> simp [sg]
        rw [h8]
        have h9 : sg i * v.re ≠ 0 := mul_ne_zero (P114.sg_ne i) hy0
        have := lt_of_le_of_ne h7 h9
        linarith
      have h6 : Alv V (sg (!i) * (sg (!i) * v.re)) ρ := by rw [P114.sg_sq]; exact h3
      have h7 := P114.rl_pos hVc hV0 (!i) h5 hρ0 h6
      rw [rl, P114.sg_sq, h4] at h7
      cases i <;> simp [sg] at h7 <;> linarith
    obtain ⟨z, hz, hze⟩ := key
    intro x' hx'
    have h5 : rl V i ρ z = x := by rw [rl, ← hze, h4, Complex.ofReal_re, P114.sg_sq]
    obtain ⟨z', hz', h6, h7⟩ := alive_up hηV hVc hV0 i hρ0 hz (by rw [← hze]; exact h3) (h5.trans_le hx')
    refine ⟨sg i * z', ?_⟩
    have h8 : trMap (drv g) s u ((sg i * x' : ℝ) : ℂ) = ((sg i * z' : ℝ) : ℂ) := by
      obtain ⟨w, hw⟩ := h6
      rw [← h7, ← P114.rl_eq hVc i hρ0 ⟨w, hw⟩, InteractingSLE.fwdMap_eq_of_isForwardSol hVc hw ⟨hρ0, le_rfl⟩]
      exact InteractingSLE.Sec7.SideHeight.extendFrom_eq_of_isForwardSol' hB hVc hV0 hρ0 (InteractingSLE.ofReal_mem_Hbar _) hw
    rw [comp, h8, trMap_zero_left hW0]; rfl

end CriticalFK.P472
