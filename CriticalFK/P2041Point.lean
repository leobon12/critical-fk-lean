import CriticalFK.P1991Contacts

/-! P2041, part 1: **where a target is cut off, the trunk stands on the rim**, at the height to which the side falls (`at_cut`): the first label of the contour with this height is linked to the
label of the rim (`P472.Full4.direct`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint Metric
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2041
open S07 P1862 P472
open S10 (MarkSample heightGap childDomain)
open P1905 (hgt lab low)
open P1991 (Rim)

theorem trunk_label {H : IGBlueprint.HField} {d : S05.MarkedD} {g : S05.Geometry} (E : Full4 H d g) (hP : Polarity (branchPath (cutReadout 2 (d, g)))) {t : ℝ≥0} {a : S07.Side}
    (hj : IsJump (branchPath (cutReadout 2 (d, g))) (t, a)) (hn : sideJump (branchPath (cutReadout 2 (d, g))) a t < 0)
    (h : sidePath (branchPath (cutReadout 2 (d, g))) a t < low (branchPath (cutReadout 2 (d, g))) a t) :
    completedTrunk (cutReadout 2 (d, g)) t =
      lab (d.1.1.2.2 : Measure ℂ) ((d.1.1.2.2 : Measure ℂ) univ).toReal d.2 a (sidePath (branchPath (cutReadout 2 (d, g))) a t) := by
  have hv := E.env.smp.corner
  obtain ⟨l1, -⟩ := P1905.side_lt E a
  have hF := fun (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) => P1905.front_at E a hu
  have hT := fun (s : ℝ≥0) (u : Occurrence (branchPath (cutReadout 2 (d, g)))) => E.tip_val (t := s) (u := u)
  have hD := fun (r₁ r₂ : ℝ) => E.direct hP.1 (a := a) (r₁ := r₁) (r₂ := r₂)
  set b := cutReadout 2 (d, g) with hb
  set v := branchPath b with hvd
  set c := sidePath v a t with hcd
  have hc00 : 0 ≤ c := P183.sidePath_nonneg hv a t
  have hE := P183.after_lt_end hv.2.1 a hj.2.1
  have hB1 := P472.before_one (v := v) (a := a) t
  have hBA := P1905.open_ap hj
  have hc0 : c < sidePath v a 0 := h.trans_le (P1905.low_le hv hj.1)
  set u := c / sidePath v a 0 with hu
  have hu0 : 0 ≤ u := div_nonneg hc00 l1.le
  have hu1 : u < 1 := (div_lt_one l1).2 hc0
  have huc : u * sidePath v a 0 = c := div_mul_cancel₀ _ l1.ne'
  have hhu : contourHeight v a u = c := by rw [front_height hu1.le, huc]
  obtain ⟨-, t2⟩ := P142.height_tips hv (a := a) hj.2.1
  have hw : contourAfter v a t ∈ Icc (contourBefore v a t) (contourAfter v a t) := ⟨hBA.le, le_rfl⟩
  have hhigh := P1905.before_high hv hj hn h hw t2 huc.ge
  have k := hD u (contourAfter v a t) hu0 (by linarith) hE.le (hhu.trans t2.symm) (by rw [hhu]; exact hhigh)
  let W : Occurrence v := ⟨(a, contourAfter v a t), by show (0 : ℝ) ≤ _; linarith, hE.le⟩
  have hWt : IsTipCopy v t W := ⟨hj.2.1, Or.inr rfl⟩
  rw [hF u ⟨hu0, hu1.le⟩, huc] at k
  rw [k, ← hT t W hWt, ← point_occ]

/-- **The trunk at a cut.** -/
theorem at_cut {m : MarkSample} {c : ℝ} {J : Fld dWin} (R : Rim m c J) {j : ℕ} {t : ℝ≥0} {σ : S07.Side} (hj : IsJump (branchPath (br m c J j)) (t,σ))
    (hn : sideJump (branchPath (br m c J j)) σ t < 0) {i : ℕ} (hS : Stay m c J j (t,σ) i) :
    completedTrunk (br m c J j) t = lab (m.1.2.2 : Measure ℂ) ((m.1.2.2 : Measure ℂ) univ).toReal (m.2.2 j) σ (sidePath (branchPath (br m c J j)) σ t) := by
  obtain ⟨H, g, e, E, hP⟩ := R.full j
  have h : sidePath (branchPath (br m c J j)) σ t < low (branchPath (br m c J j)) σ t := lt_trans hS.1 hS.2
  rw [e] at hj hn hP h ⊢
  exact trunk_label E hP hj hn h

end CriticalFK.P2041
#print axioms CriticalFK.P2041.at_cut
