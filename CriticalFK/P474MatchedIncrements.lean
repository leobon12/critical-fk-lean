import CriticalFK.P229Match

/-! Equal increments from matching oriented offspring. This argument uses the
cadlag paths and their matched jumps, not pointwise raw length readouts. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P474
open S07

/-- The data needed to match the jumps before a horizon. -/
def SameOffspringBefore (b d : CriticalBranch) (H : ℝ≥0) : Prop :=
  ∀ n ch, b.exploration.offspring n = some ch → ch.time ≤ H →
    ∃ dh, d.exploration.offspring n = some dh ∧ dh.time = ch.time ∧
      dh.side = ch.side ∧ dh.perimeter = ch.perimeter ∧ dh.positive = ch.positive

theorem matched_jump_value {b d : CriticalBranch} {H t : ℝ≥0} {a : S07.Side}
    (hb : MatchedJumps b) (hd : MatchedJumps d) (he : SameOffspringBefore b d H)
    (ht : t ≤ H) (hj : IsJump (branchPath b) (t, a)) :
    sideJump (branchPath b) a t = sideJump (branchPath d) a t := by
  obtain ⟨ch, hc⟩ := P229.component_some hb hj
  obtain ⟨n, hn, htime, hside⟩ := P229.component_mem hc
  obtain ⟨dh, hdn, hdt, hds, hdp, hdpos⟩ := he n ch hn (htime ▸ ht)
  obtain ⟨a', ha', _, hp', hpos'⟩ := hd.1 n dh hdn
  have hea : a' = a := P230.toBool_inj (ha'.trans (hds.trans hside))
  subst a'
  have ht' : dh.time = t := hdt.trans htime
  rw [ht'] at hp' hpos'
  obtain ⟨_, hp, hpos⟩ := P229.component_jump hb hc
  have habs : |sideJump (branchPath b) a t| = |sideJump (branchPath d) a t| :=
    hp.symm.trans (hdp.symm.trans hp')
  have hsign : 0 < sideJump (branchPath b) a t ↔ 0 < sideJump (branchPath d) a t := by
    rw [← hpos, ← hpos', hdpos]
  rcases abs_eq_abs.1 habs with heq | heq
  · exact heq
  · rcases lt_or_gt_of_ne hj.2.2 with hlt | hgt
    · have hgt' : 0 < sideJump (branchPath d) a t := by linarith
      exact (not_lt_of_ge hlt.le (hsign.2 hgt')).elim
    · have := hsign.1 hgt
      linarith

theorem matched_jumps_eq {b d : CriticalBranch} {H : ℝ≥0}
    (hb : MatchedJumps b) (hd : MatchedJumps d)
    (hbH : (H : ℝ≥0∞) < b.exploration.lifetime)
    (hdH : (H : ℝ≥0∞) < d.exploration.lifetime)
    (he : SameOffspringBefore b d H) (he' : SameOffspringBefore d b H)
    {t : ℝ≥0} (ht : t ∈ Ioc 0 H) (a : S07.Side) :
    sideJump (branchPath b) a t = sideJump (branchPath d) a t := by
  by_cases h0 : sideJump (branchPath b) a t = 0
  · by_cases h0' : sideJump (branchPath d) a t = 0
    · exact h0.trans h0'.symm
    · exact (matched_jump_value hd hb he' ht.2
        ⟨ht.1, (ENNReal.coe_le_coe.2 ht.2).trans_lt hdH, h0'⟩).symm
  · exact matched_jump_value hb hd he ht.2
      ⟨ht.1, (ENNReal.coe_le_coe.2 ht.2).trans_lt hbH, h0⟩

theorem increments_of_jumps {v w : CornerPath} {H : ℝ≥0}
    (hv : P229.PathRecovery v) (hw : P229.PathRecovery w)
    (hvH : (H : ℝ≥0∞) < v.1) (hwH : (H : ℝ≥0∞) < w.1)
    (he : ∀ t ∈ Ioc 0 H, ∀ a, sideJump v a t = sideJump w a t)
    {t : ℝ≥0} (ht : t ≤ H) : v.2.val t - v.2.val 0 = w.2.val t - w.2.val 0 := by
  have hvT := (ENNReal.coe_le_coe.2 ht).trans_lt hvH
  have hwT := (ENNReal.coe_le_coe.2 ht).trans_lt hwH
  have hi (a : S07.Side) : sidePath v a t - sidePath v a 0 =
      sidePath w a t - sidePath w a 0 := by
    have hr : P229.rest v a 0 t ∅ = P229.rest w a 0 t ∅ := by
      ext u
      constructor
      · rintro ⟨hu, hj, hf⟩
        exact ⟨hu, by rwa [← he u ⟨hu.1, hu.2.trans ht⟩ a], hf⟩
      · rintro ⟨hu, hj, hf⟩
        exact ⟨hu, by rwa [he u ⟨hu.1, hu.2.trans ht⟩ a], hf⟩
    have hbij : BijOn id (P229.rest v a 0 t ∅) (P229.rest w a 0 t ∅) := by
      rw [hr]
      exact bijOn_id _
    have hinc := P229.increments_eq hv hw (zero_le : (0 : ℝ≥0) ≤ t)
      (zero_le : (0 : ℝ≥0) ≤ t) hvT hwT hbij
      (fun u hu => (he u ⟨hu.1.1, hu.1.2.trans ht⟩ a).symm)
    simpa only [S11.localIncrement, Finset.sum_empty, sub_zero] using hinc
  exact Prod.ext (hi .left) (hi .right)

theorem increments_of_offspring {b d : CriticalBranch} {H : ℝ≥0}
    (hb : MatchedJumps b) (hd : MatchedJumps d)
    (rb : P229.PathRecovery (branchPath b)) (rd : P229.PathRecovery (branchPath d))
    (hbH : (H : ℝ≥0∞) < b.exploration.lifetime)
    (hdH : (H : ℝ≥0∞) < d.exploration.lifetime)
    (he : SameOffspringBefore b d H) (he' : SameOffspringBefore d b H)
    {t : ℝ≥0} (ht : t ≤ H) :
    b.exploration.lengths.val t - b.exploration.lengths.val 0 =
      d.exploration.lengths.val t - d.exploration.lengths.val 0 :=
  increments_of_jumps rb rd hbH hdH (fun _ ht a => matched_jumps_eq hb hd hbH hdH he he' ht a) ht

end CriticalFK.P474
