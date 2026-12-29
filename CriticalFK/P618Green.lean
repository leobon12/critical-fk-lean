import CriticalFK.P201Green
import CriticalFK.P25Green
import CriticalFK.P25Chart
import CriticalFK.P38ConformalField
import LQGMetric.Field.ZeroBoundaryAffine
import MoT.S05M2

/-! P618: the loss of Green variance of a small bump at 0, from a disk to a cell, is the logarithm of the
ratio of the conformal radii. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open MoT.S05M2 (rmap rinv Disky IsNorm cpt)
open QuantumZipper (greenH zeroGFFTestCov)
open InteractingSLE.GFF
open scoped ComplexOrder

namespace CriticalFK.P618

/-- Logarithm of the conformal radius at 0 of the component of 0. -/
def lcr (W : Window) : ℝ := Real.log ‖deriv (rmap W 0) 0‖

theorem measurable_lcr : Measurable lcr := by
  have hm := (MoT.S05M2.measurable_deriv_rmap 1).comp
    ((measurable_id (α := Window)).prodMk
      (measurable_const (a := ((0 : ℂ), (0 : ℂ)))))
  refine Real.measurable_log.comp ?_
  simpa [iteratedDeriv_one] using hm.norm

/-- A bounded simply connected domain which contains 0. -/
structure Dsk (W : Window) : Prop where
  bdd : Bornology.IsBounded (points W)
  conn : IsConnected (points W)
  sc : IsSimplyConnected (points W)
  zero : (0 : ℂ) ∈ points W

theorem Dsk.ne_univ {W : Window} (h : Dsk W) : points W ≠ univ := fun e => by
  have := h.bdd
  rw [e] at this
  exact NoncompactSpace.noncompact_univ (X := ℂ) (Metric.isCompact_of_isClosed_isBounded isClosed_univ this)

theorem Dsk.cpt_eq {W : Window} (h : Dsk W) : cpt W 0 = W :=
  Opens.ext ((connectedComponentIn_subset _ _).antisymm
    (h.conn.isPreconnected.subset_connectedComponentIn h.zero subset_rfl))

theorem Dsk.disky {W : Window} (h : Dsk W) : Disky W 0 := by
  refine ⟨h.zero, ?_, ?_⟩ <;> rw [h.cpt_eq]
  exacts [h.sc, h.ne_univ]

theorem dsk_of {W : Window} (h : S43.BoundedDisk W) (h0 : (0 : ℂ) ∈ points W) : Dsk W := by
  obtain ⟨φ, hφ⟩ := P25.exists_chart h
  have hH : IsConnected (points hWin) := by
    show IsConnected H
    exact ⟨⟨Complex.I, by show (0 : ℝ) < _; simp⟩, (convex_halfSpace_im_gt 0).isPreconnected⟩
  refine ⟨h.2, ?_, ?_, h0⟩
  · rw [← hφ.2.image_eq]
    exact hH.image _ hφ.1.continuousOn
  · exact InteractingSLE.isSimplyConnected_of_isConformalBijection hWin.isOpen hφ
      InteractingSLE.isSimplyConnected_H

/-- The shifted Riemann map as a cell in the sense of P25. -/
theorem Dsk.cell {W : Window} (h : Dsk W) (a : ℂ) :
    P25.Cell ((fun y => y + a) '' points W) a (fun y => rinv W 0 (y - a)) (fun x => rmap W 0 x + a) := by
  obtain ⟨h1, h2, h3⟩ := MoT.S05M2.rinv_spec h.disky
  have h4 := MoT.S05M2.rmap_isNorm h.disky
  rw [h.cpt_eq] at h1 h3
  have h41 := h4.1
  rw [h.cpt_eq] at h41
  have hm : ∀ y ∈ (fun y => y + a) '' points W, y - a ∈ points W := by
    rintro _ ⟨y, hy, rfl⟩; simpa using hy
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (Homeomorph.addRight a).isOpenMap _ W.isOpen
  · exact h1.1.comp (by fun_prop) hm
  · exact fun y hy => h1.2.mapsTo (hm y hy)
  · exact h41.1.add_const a
  · exact fun x hx => ⟨_, h41.2.mapsTo hx, rfl⟩
  · intro x hx; show rinv W 0 (rmap W 0 x + a - a) = x; rw [add_sub_cancel_right]; exact h2 x hx
  · intro y hy; show rmap W 0 (rinv W 0 (y - a)) + a = y; rw [h3 _ (hm y hy)]; ring
  · show rmap W 0 0 + a = a; rw [h4.2.1, zero_add]

theorem Dsk.cr_eq {W : Window} (h : Dsk W) (a : ℂ) :
    Real.log (P25.cr (fun y => rinv W 0 (y - a)) a) = lcr W := by
  have hc := h.cell a
  have h1 := hc.deriv_mul (x := 0) (by simp)
  have h2 : deriv (fun x => rmap W 0 x + a) 0 = deriv (rmap W 0) 0 := deriv_add_const _
  have h0 : rmap W 0 0 + a = a := by rw [(MoT.S05M2.rmap_isNorm h.disky).2.1, zero_add]
  rw [h2] at h1
  rw [h0] at h1
  have h3 : rinv W 0 (a - a) = 0 := hc.φ_zero
  unfold P25.cr lcr
  show Real.log ((1 - ‖rinv W 0 (a - a)‖ ^ 2) / _) = _
  rw [h3]
  congr 1
  have h4 : ‖deriv (fun y => rinv W 0 (y - a)) a‖ * ‖deriv (rmap W 0) 0‖ = 1 := by
    rw [← norm_mul, h1, norm_one]
  rw [norm_zero, zero_pow two_ne_zero, sub_zero, one_div]
  exact inv_eq_of_mul_eq_one_right h4

theorem Dsk.pos {W : Window} (h : Dsk W) : 0 < ‖deriv (rmap W 0) 0‖ :=
  norm_pos_iff.2 (MoT.S05M2.rmap_isNorm h.disky).2.2.ne'

/-- Variance of the bump at 0. -/
theorem Dsk.green {W : Window} (h : Dsk W) {R δ : ℝ} (hR : points W ⊆ ball 0 R) (hδ : 0 < δ)
    (hB : closedBall 0 δ ⊆ points W) :
    greenCov (points W) (bumpFun 0 δ) (bumpFun 0 δ) =
      zeroGFFTestCov QuantumZipper.H (bumpFun (R * Complex.I) δ) (bumpFun (R * Complex.I) δ) -
        (δ ^ 2 * bumpMass) ^ 2 * (Real.log (2 * R) - lcr W) := by
  set a : ℂ := R * Complex.I with ha
  have hWH : (fun y => y + a) '' points W ⊆ QuantumZipper.H := by
    rintro _ ⟨y, hy, rfl⟩
    have h1 : ‖y‖ < R := by simpa using hR hy
    have h2 := (abs_le.1 (Complex.abs_im_le_norm y)).1
    show 0 < (y + a).im
    simp [ha]; linarith
  have hB' : closedBall a δ ⊆ (fun y => y + a) '' points W := fun y hy =>
    ⟨y - a, hB (by rw [mem_closedBall_zero_iff, ← dist_eq_norm]; exact hy), by simp⟩
  have h1 := P25.cov_two_point hWH (h.cell a) hδ hB' hB'
  have h2 := P25.greenDiff_diag hWH (h.cell a) (h.cell a).mem
  rw [h.cr_eq a] at h2
  have him : a.im = R := by simp [ha]
  rw [him] at h2
  have h3 := LQGMetric.zeroGFFTestCov_affine (z := a) (one_ne_zero : (1 : ℝ) ≠ 0) (U := W)
    (bumpTest 0 hδ hB) (bumpTest 0 hδ hB)
  have e1 : ((LQGMetric.zbPull 1 a one_ne_zero (bumpTest 0 hδ hB) : LQGMetric.TestOn _) : ℂ → ℝ) =
      bumpFun a δ := by
    funext x
    rw [LQGMetric.zbPull_apply]
    show bumpFun 0 δ (LQGMetric.affMap 1 a x) = _
    simp [bumpFun, LQGMetric.affMap, sub_eq_add_neg]
  have e2 : ((LQGMetric.affOpens 1 a W : Opens ℂ) : Set ℂ) = (fun y => y + a) '' points W := by
    ext x
    have ex : LQGMetric.affMap 1 a x = x - a := by simp [LQGMetric.affMap, sub_eq_add_neg]
    show LQGMetric.affMap 1 a x ∈ points W ↔ _
    rw [ex]
    constructor
    · exact fun hx => ⟨_, hx, sub_add_cancel _ _⟩
    · rintro ⟨y, hy, rfl⟩
      show y + a - a ∈ points W
      rwa [add_sub_cancel_right]
  rw [e1, e2] at h3
  have h4 : zeroGFFTestCov ((fun y => y + a) '' points W) (bumpFun a δ) (bumpFun a δ) =
      zeroGFFTestCov (points W) (bumpFun 0 δ) (bumpFun 0 δ) := by
    rw [h3, one_pow, one_mul]; rfl
  show zeroGFFTestCov (points W) (bumpFun 0 δ) (bumpFun 0 δ) = _
  rw [← h4, ← h2, ← h1]
  ring

/-- **The loss of variance is the logarithm of the ratio of the conformal radii.** -/
theorem green_drop {U C : Window} (hU : Dsk U) (hC : Dsk C) {O : Set ℂ} (hCO : points C ⊆ O)
    (hOU : O ⊆ points U) (hO : IsOpen (O \ points C)) {δ : ℝ} (hδ : 0 < δ)
    (hB : closedBall 0 δ ⊆ points C) :
    greenCov (points U) (bumpFun 0 δ) (bumpFun 0 δ) - greenCov O (bumpFun 0 δ) (bumpFun 0 δ) =
      (δ ^ 2 * bumpMass) ^ 2 * (lcr U - lcr C) := by
  obtain ⟨R, hR⟩ := hU.bdd.subset_ball 0
  have h0 : ∀ z ∉ points C, bumpFun 0 δ z = 0 := P25.bump_zero_off hδ hB
  have e1 := hU.green hR hδ (hB.trans (hCO.trans hOU))
  have e2 := hC.green ((hCO.trans hOU).trans hR) hδ hB
  have e3 : greenCov O (bumpFun 0 δ) (bumpFun 0 δ) = greenCov (points C) (bumpFun 0 δ) (bumpFun 0 δ) :=
    Lib.N80_5FinGrf.green_clopen C.isOpen hCO hO h0 h0
  rw [e1, e3, e2]
  ring

#print axioms green_drop
end CriticalFK.P618
