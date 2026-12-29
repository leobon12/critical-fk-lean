import CriticalFK.P1897
import CriticalFK.P1899Rel
import CriticalFK.P1899Plan
import CriticalFK.P1991Moved
import CriticalFK.P1992Rings
import CriticalFK.P348Pair

/-! P2274, part 2: **the signed field of the prototype is that of the shell, moved** (`moved_base`). `BaseAlike` says only that the directed walls correspond; so the two fields differ by k gaps (`P1897.alike_of`),
the means at the central wall too (`P1897.mean_mate`); blue goes to blue, so k is a multiple of 4, which is the period. Deterministic. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open IGBlueprint hiding Wall Frame
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2274
open S10 S11 P1897
open P1832 (Tour)
open P1864 (signs)
open P1868 (Full)
open P1602 (shellShift shellSphere MovedCaller)
open P1899 (BaseAlike size)
open K13 (caller IsRoot rootCaller)
open P705 (Zero4)

/-- A lift moved by the similarity is a lift of the moved field. -/
theorem lift_pull {z a : ℂ} (ha : a ≠ 0) {J : AuxiliaryField} {l : PlaneField} (h : IsRealLift J l) : IsRealLift (P1915.pull z a J) (mvP z a 0 l) := by
  have h0 : reduceField commonPeriod l = J := h
  have h2 := P348.pull_red (W := ⊤) (U := ⊤) ⟨0, trivial⟩ (af_conf z ha) l
  have h3 : (localField ⊤ J : LocalAuxiliaryField ⊤) = reduceField commonPeriod l := by
    have hr : reduceField commonPeriod J.rep = J := (Lib.N21_2Fin.rep_spec commonPeriod_pos J).1
    show reduceField _ (restrictField ⊤ J.rep) = _
    rw [P701.restrict_top, h0]; exact hr
  show reduceField commonPeriod (mvP z a 0 l) = scalarPullback ⊤ ⊤ (af z a) (localField ⊤ J)
  rw [h3, h2]; unfold mvP; rw [zero_mul, P1897.shift_nil]

/-- Whole periods do not count. -/
theorem lift_period {z a : ℂ} {J : AuxiliaryField} {l : PlaneField} (m : ℤ) (h : IsRealLift J (mvP z a 0 l)) : IsRealLift J (mvP z a ((4 * m : ℤ) : ℝ) l) := by
  have e : mvP z a ((4 * m : ℤ) : ℝ) l = shift (mvP z a 0 l) (m * commonPeriod) := by
    unfold mvP
    rw [P205.shift_shift]; congr 1; unfold commonPeriod; push_cast; ring
  show reduceField commonPeriod _ = J
  rw [e, P348.reduce_per]; exact h

theorem zero_mean {W : S10.Wall} {s : Side} (h : Zero4 (W.datum s)) : ∃ m : ℤ, baseMean W s = 4 * m := by
  obtain ⟨m, hm⟩ := h
  refine ⟨m, ?_⟩
  unfold baseMean
  rw [hm]; exact mul_div_cancel_right₀ _ heightGap_pos.ne'

variable {ε : Finset ℕ → Option Lib.N21_2Fin.CodeIx → ℕ → ℝ}

/-- **The bases correspond.** -/
theorem moved_base (hε : P1895.Scales ε) {c : S15.GridCode} {i : ℕ} {S : Finset ℂ} {ρ : ℝ} {r r' : Full} (F : Fit ε (K13.frameOf r)) (F' : Fit ε (K13.frameOf r'))
    (h : P1991.Known (r.1.1,r.2)) (h' : P1991.Known (r'.1.1,r'.2)) (hr : IsRoot r.2.1 true (rootCaller r.2.1 true)) (hr' : IsRoot r'.2.1 true (rootCaller r'.2.1 true))
    (E : BaseAlike c i S ρ r r') : P1991.MovedBase (shellShift c) (size c) r.2 r'.2 := by
  have ha : size c ≠ 0 := P1897.rad_ne c
  have es : shellSphere c = P1917.aff (shellShift c) (size c) ha := P1897.shell_aff c
  have r5 : SameW (P1917.aff (shellShift c) (size c) ha) (comparisonWalls (K13.frameOf r).2.1) (comparisonWalls (K13.frameOf r').2.1) := by
    have := E.walls
    unfold P1602.SameWalls at this; rw [es] at this; exact this
  have A : Alike (shellShift c) (size c) ha (K13.frameOf r) (K13.frameOf r') := alike_of ha hε F.1 F'.1 (F.2 c) E.root.2.1 (by have := E.root.2.2; rwa [es] at this) r5
  obtain ⟨W, t, oW, -, -, tW, zW, sW⟩ := P1992.root_full h.seen hr (P1991.centred_of h)
  obtain ⟨W', t', oW', -, -, tW', zW', sW'⟩ := P1992.root_full h'.seen hr' (P1991.centred_of h')
  have eA : P1917.aff (shellShift c) (size c) ha '' P1855.centreOf (r'.1.1,r'.2) = P1855.centreOf (r.1.1,r.2) := A.root
  obtain ⟨X, oX, hX⟩ := A.mates.1 W oW
  obtain rfl : X = W' := P1992.wall_one h'.seen oX oW' ((P1917.aff (shellShift c) (size c) ha).injective.image_injective (by rw [tW', eA, ← tW]; exact hX.1))
  obtain rfl : t = t' := by
    have e : decide (t = .left) = decide (t' = .left) := sW.symm.trans (E.blue.2.2.trans sW')
    revert e; cases t <;> cases t' <;> simp
  obtain ⟨k, hk⟩ := A.lifts W X oW oX
  have hm := mean_mate ha F.1 F'.1 A oW oX hX hk t
  obtain ⟨m, e1⟩ := zero_mean (zW.2 rfl)
  obtain ⟨m', e2⟩ := zero_mean (zW'.2 rfl)
  obtain rfl : k = 4 * (m' - m) := by
    rw [e1, e2] at hm
    have : ((4 * m' : ℤ) : ℝ) = ((4 * m + k : ℤ) : ℝ) := by push_cast; exact hm
    have := Int.cast_injective this
    omega
  have l1 := (F.1.nice.lift false W oW).1
  have l2 := (F'.1.nice.lift false X oX).1
  rw [hk] at l2
  have l3 := lift_period (m' - m) (lift_pull (z := shellShift c) ha l1)
  refine ⟨(show reduceField commonPeriod _ = _ from l2).symm.trans l3, ?_⟩
  have : P1855.centreOf (r'.1.1,r'.2) = P701.affineSphere (shellShift c) (size c) ⁻¹' P1855.centreOf (r.1.1,r.2) := by
    rw [← eA, show P701.affineSphere (shellShift c) (size c) = P1917.aff (shellShift c) (size c) ha from es, preimage_image_eq _ (Homeomorph.injective _)]
  exact this

end CriticalFK.P2274
#print axioms CriticalFK.P2274.moved_base
