import CriticalFK.P183Contour
import CriticalFK.S10StatementsCapture
import IGBlueprint.Lib.N4_3Rep
import IGBlueprint.Lib.N4_7Dim

/-! P212: the birth record of a cut whose root is a point of the trunk. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped Classical NNReal ENNReal
namespace CriticalFK.P212
open S10

/-- The value of `Curve.ofFun` on a function which is not continuous. -/
def junk : Curve := Curve.ofRaw (Classical.epsilon fun _ : RawCurve => False)

/-- A curve given by a function is the junk curve or has the values of the function. -/
theorem ofFun_or (f : ℝ → Sph) : Curve.ofFun f = junk ∨ ((Curve.ofFun f).trace = f '' unitInterval ∧
    (Curve.ofFun f).start = f 0 ∧ (Curve.ofFun f).finish = f 1) := by
  by_cases h : ∃ p : RawCurve, ∀ u, p u = f u
  · right
    have h1 : ∀ u : unitInterval, (Classical.epsilon fun p : RawCurve => ∀ u : unitInterval, p u = f u) u = f u :=
      Classical.epsilon_spec h
    unfold Curve.ofFun
    refine ⟨?_, ?_, ?_⟩
    · rw [Lib.N4_7Dim.trace_ofRaw]
      ext z
      constructor
      · rintro ⟨u, rfl⟩; exact ⟨u, u.2, (h1 u).symm⟩
      · rintro ⟨u, hu, rfl⟩; exact ⟨⟨u, hu⟩, h1 ⟨u, hu⟩⟩
    · rw [Lib.N4_3Rep.start_ofRaw, h1]; rfl
    · rw [Lib.N4_3Rep.finish_ofRaw, h1]; rfl
  · left
    unfold Curve.ofFun junk
    congr 2
    funext p
    exact eq_false fun hp => h ⟨p, hp⟩

/-- A point of the open disk on the trunk is the image of an occurrence. -/
theorem exists_cut (d : S04.DiskState) (c : ℝ) {x y : ℂ} (h : Fld dWin) (hxy : x ≠ y) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hs : (branch dWin c (pt x) (pt y) h).start = pt x) (hf : (branch dWin c (pt x) (pt y) h).finish = pt y)
    (hj : branch dWin c (pt x) (pt y) h ≠ junk)
    (hl : let b := fullFanBranch d c x y h
      branch dWin c (pt x) (pt y) h = Curve.ofFun fun u =>
        pt (S07.completedTrunk b (u.toNNReal * b.exploration.lifetime.toNNReal)))
    {z : ℂ} (hz : pt z ∈ (branch dWin c (pt x) (pt y) h).trace) (hzD : ‖z‖ < 1) :
    ∃ u : S07.Occurrence (S07.branchPath (fullFanBranch d c x y h)), S07.occurrenceImage (fullFanBranch d c x y h) u = z := by
  set b := fullFanBranch d c x y h with hb
  dsimp only at hl
  have hi : ∀ {v w : ℂ}, pt v = pt w → v = w := fun e => OnePoint.coe_injective e
  rcases ofFun_or (fun u => pt (S07.completedTrunk b (u.toNNReal * b.exploration.lifetime.toNNReal))) with k | ⟨h1, h2, h3⟩
  · exact absurd (hl.trans k) hj
  rw [← hl] at h1 h2 h3
  have e0 : S07.completedTrunk b 0 = x := by
    rw [hs] at h2; simp only [Real.toNNReal_zero, zero_mul] at h2; exact (hi h2).symm
  have e1 : S07.completedTrunk b b.exploration.lifetime.toNNReal = y := by
    rw [hf] at h3; simp only [Real.toNNReal_one, one_mul] at h3; exact (hi h3).symm
  have hfin : b.exploration.lifetime < ⊤ := by
    refine lt_top_iff_ne_top.2 fun k => hxy ?_
    rw [k] at e1; simp only [ENNReal.toNNReal_top] at e1; exact e0.symm.trans e1
  rw [h1] at hz
  obtain ⟨u, -, hu⟩ := hz
  have hu' : S07.completedTrunk b (u.toNNReal * b.exploration.lifetime.toNNReal) = z := hi hu
  set t := u.toNNReal * b.exploration.lifetime.toNNReal with ht
  have ht0 : 0 < t := by
    refine pos_iff_ne_zero.2 fun k => ?_
    rw [k, e0] at hu'; rw [← hu', hx] at hzD; exact lt_irrefl _ hzD
  have ht1 : (t : ℝ≥0∞) < b.exploration.lifetime := by
    by_contra k
    have h4 := S07.completedTrunk_after b t (not_lt.1 k)
    have h5 := S07.completedTrunk_after b b.exploration.lifetime.toNNReal (by rw [ENNReal.coe_toNNReal hfin.ne])
    rw [← hu', h4, ← h5, e1, hy] at hzD; exact lt_irrefl _ hzD
  rw [S07.completedTrunk_before b t ht1] at hu'
  set v := S07.branchPath b with hv
  have b1 : 1 < S07.contourBefore v .left t := by
    have := P183.before_ge v .left t
    have : (0 : ℝ) < t := ht0
    linarith
  have b2 : S07.contourBefore v .left t < S07.contourEnd v .left :=
    (P183.before_le_after v .left t).trans_lt (P183.after_lt_end (v := v) hfin .left ht1)
  refine ⟨⟨(.left, S07.contourBefore v .left t), by linarith, b2.le⟩, ?_⟩
  have e2 := P183.time_eq v .left (t := t) le_rfl (P183.before_le_after v .left t)
  unfold S07.occurrenceImage
  simp only
  rw [ite_eq_right (not_le.2 b1), ite_eq_right (not_le.2 b2), e2, ite_eq_right (fun k => lt_irrefl _ k.1)]
  exact hu'

/-- The birth record. -/
theorem exists_record {d : S04.DiskState} {c : ℝ} {x y : ℂ} {h : Fld dWin} {i : ℕ} {b : S05.PinchDisk S05.D}
    (hb : (fullFanBranch d c x y h).exploration.offspring i = some b)
    (hcut : ∃ u : S07.Occurrence (S07.branchPath (fullFanBranch d c x y h)),
      S07.occurrenceImage (fullFanBranch d c x y h) u = b.root)
    (ho : originalTargets x (childDomain b) = ∅) :
    ∃ R : S11.BirthData S05.D ℂ, BirthDescribes d c x y h i b R ∧ R.inherited = none := by
  obtain ⟨u, hu⟩ := hcut
  refine ⟨⟨fullFanBranch d c x y h, i, u, b.disk.2, default, .negative, none, false⟩, ⟨rfl, rfl, hb, hu, rfl, rfl, ?_⟩, rfl⟩
  rw [ho]; rfl

end CriticalFK.P212
