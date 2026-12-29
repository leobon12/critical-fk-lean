import CriticalFK.P163StepJumps
import CriticalFK.P163ValidWords

/-! A nonzero jump of a scaled word is one of its actual letters. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P163
open S08 F14

def pathSide (p : VectorPath) (a : Side) (t : ℝ≥0) : ℝ :=
  S07.coordinate (continuumSide a) (vectorEval p t)

lemma pathSide_cadlag (p : VectorPath) (a : Side) : IsCadlag (pathSide p a) := by
  cases a
  · exact p.cadlag.continuous_comp (PiLp.continuous_apply 2 _ 0)
  · exact p.cadlag.continuous_comp (PiLp.continuous_apply 2 _ 1)

def sideValues (P : ℝ) (b : SideLengths) (w : PeelingSequence) (a : Side) (i : ℕ) : ℝ :=
  ((b.get a : ℝ) + (P165.disp w a i : ℝ)) / P

lemma pathSide_floor {P : ℝ} (hP : 1 < P) (b : SideLengths) (w : PeelingSequence)
    (a : Side) : pathSide (sequencePath P b w) a =
      fun t => sideValues P b w a ⌊t / Real.toNNReal (1 / F05.peelingTime P)⌋₊ := by
  funext t
  exact P165.path_eval hP b w t a

lemma sideValues_succ (P : ℝ) (b : SideLengths) (w : PeelingSequence) (a : Side) (i : ℕ) :
    sideValues P b w a (i + 1) - sideValues P b w a i =
      if (sequenceMove w i).1 = a then ((sequenceMove w i).2 : ℝ) / P else 0 := by
  unfold sideValues
  rw [P165.disp_succ]
  split_ifs with h
  · simp only [h, ite_true, Int.cast_add]
    ring
  · simp only [h, ite_false, add_zero, sub_self]

lemma sequence_jump_letter {P : ℝ} (hP : 1 < P) (b : SideLengths) (w : PeelingSequence)
    (a : Side) {t : ℝ≥0} (ht : 0 < t)
    (hv : ∀ i, (w i).isSome → ∃ c, beforeLengths b w i = some c)
    (hj : pathSide (sequencePath P b w) a t ≠
      Function.leftLim (pathSide (sequencePath P b w) a) t) :
    ∃ i s c, w i = some s ∧ beforeLengths b w i = some c ∧ s.side = a ∧
      stepTime P i = t ∧
      (s.increment : ℝ) / P = pathSide (sequencePath P b w) a t -
        Function.leftLim (pathSide (sequencePath P b w) a) t ∧
      (c.get a : ℝ) / P = Function.leftLim (pathSide (sequencePath P b w) a) t := by
  have hτ : 0 < Real.toNNReal (1 / F05.peelingTime P) :=
    Real.toNNReal_pos.mpr (one_div_pos.mpr (P165.time_pos hP))
  rw [pathSide_floor hP] at hj
  obtain ⟨i, hi, hl, hr⟩ := floor_path_jump hτ ht (sideValues P b w a) hj
  have hd : sideValues P b w a (i + 1) - sideValues P b w a i ≠ 0 := by
    exact sub_ne_zero.mpr (by simpa only [hl, hr] using hj)
  have hside : (sequenceMove w i).1 = a := by
    by_contra hn
    exact hd (by rw [sideValues_succ, if_neg hn])
  obtain ⟨s, hs⟩ : ∃ s, w i = some s := by
    cases hw : w i with
    | none =>
        exfalso
        apply hd
        rw [sideValues_succ, if_pos hside]
        simp [sequenceMove, hw]
    | some s => exact ⟨s, rfl⟩
  obtain ⟨c, hc⟩ := hv i (by simp [hs])
  have hm : sequenceMove w i = forgetStep s := by simp [sequenceMove, hs]
  have hsa : s.side = a := by simpa only [hm, forgetStep] using hside
  refine ⟨i, s, c, hs, hc, hsa, ?_, ?_, ?_⟩
  · have he := congrArg (fun r : ℝ≥0 => (r : ℝ)) hi
    simp only [NNReal.coe_mul, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one,
      Real.coe_toNNReal _ (le_of_lt (one_div_pos.mpr (P165.time_pos hP)))] at he
    change ((i : ℝ) + 1) / F05.peelingTime P = t
    rw [he]
    ring
  · rw [pathSide_floor hP, hl]
    dsimp only
    rw [hr, sideValues_succ, if_pos hside, hm]
    rfl
  · rw [pathSide_floor hP, hl]
    have hc' := congrArg (fun r : ℤ => (r : ℝ)) (P165.before_get b w a i c hc)
    simp only [Int.cast_add, Int.cast_natCast] at hc'
    exact congrArg (fun r : ℝ => r / P) hc'

/-- Uniform comparison under a time change also compares the left endpoint
of a jump; a sufficiently large continuum jump forces a discrete letter. -/
lemma approximate_length_jump {P : ℝ} (hP : 1 < P) (b : SideLengths)
    (w : PeelingSequence) (v : S07.CornerPath) (a : Side) {t : ℝ≥0} (ht : 0 < t)
    (hv : ∀ i, (w i).isSome → ∃ c, beforeLengths b w i = some c)
    (l : ℝ≥0 ≃o ℝ≥0) {ε : ℝ}
    (hl : |(l t : ℝ) - t| ≤ ε)
    (hd : ∀ s ≤ t, dist (vectorEval (sequencePath P b w) (l s)) (v.2.val s) ≤ ε)
    (hε : 2 * ε < |S07.sideJump v (continuumSide a) t|) :
    ∃ i s c, w i = some s ∧ beforeLengths b w i = some c ∧ s.side = a ∧
      |stepTime P i - t| ≤ ε ∧
      |(s.increment : ℝ) / P - S07.sideJump v (continuumSide a) t| ≤ 2 * ε ∧
      |(c.get a : ℝ) / P - S07.sideLeft v (continuumSide a) t| ≤ ε := by
  let f := pathSide (sequencePath P b w) a
  let g := S07.sidePath v (continuumSide a)
  have hfg : ∀ s ≤ t, |f (l s) - g s| ≤ ε := fun s hs =>
    (P165.side_le_dist (continuumSide a) _ _).trans (hd s hs)
  have hleft := timeChange_left_close (pathSide_cadlag _ a)
    (P165.side_cadlag v (continuumSide a)) l ht hfg
  have hjump : |(f (l t) - Function.leftLim f (l t)) -
      S07.sideJump v (continuumSide a) t| ≤ 2 * ε := by
    have h := abs_sub_le (f (l t) - g t) 0 (Function.leftLim f (l t) - Function.leftLim g t)
    rw [sub_zero, zero_sub, abs_neg] at h
    have he : (f (l t) - Function.leftLim f (l t)) - S07.sideJump v (continuumSide a) t =
        (f (l t) - g t) - (Function.leftLim f (l t) - Function.leftLim g t) := by
      unfold S07.sideJump S07.sideLeft g
      ring
    rw [he]
    exact h.trans (by linarith [hfg t le_rfl])
  have hne : f (l t) ≠ Function.leftLim f (l t) := by
    intro he
    rw [he, sub_self, zero_sub, abs_neg] at hjump
    exact (not_le.mpr hε) hjump
  have hzero : l 0 = 0 := l.map_bot
  have hlt : 0 < l t := by simpa only [hzero] using l.strictMono ht
  obtain ⟨i, s, c, h₁, h₂, h₃, h₄, h₅, h₆⟩ := sequence_jump_letter hP b w a hlt hv hne
  refine ⟨i, s, c, h₁, h₂, h₃, ?_, ?_, ?_⟩
  · rwa [h₄]
  · rwa [h₅]
  · rwa [h₆]

#print axioms sequence_jump_letter
#print axioms approximate_length_jump
end CriticalFK.P163
