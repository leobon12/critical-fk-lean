import CriticalFK.P1897
import CriticalFK.P1899Rel
import CriticalFK.P1991Roots
import CriticalFK.P2026Alike

/-! P2029, part 2: **one signed field.** `P1899.BaseAlike` speaks of the traces and left sides of the walls of the two signed fields. Then the second signed field is the first one seen from the shell, exactly: `P1897.field_match`
gives this up to a whole number j of gaps, and the blue side of the central loop shows that 4 divides j (the period is four gaps). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall Frame
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2029
open S10 S11 P1759 P1018 P1895 P1897
open P1868 (Full)
open IGBlueprint.Lib
open IGBlueprint.Lib.N21_2Fin (CodeIx)
open P1602 (shellShift shellSphere rootView)
open P1899 (BaseAlike size ratio)

variable {ε : Finset ℕ → Option CodeIx → ℕ → ℝ}

/-- `P1897.lift_mate`, with the number of gaps up to periods. -/
theorem lift_mate' {z a : ℂ} (ha : a ≠ 0) {J K : AuxiliaryField} {j : ℤ} (hj : K.rep = shift (P1915.pull z a J).rep (j * heightGap)) {l l' : PlaneField}
    (h : IsRealLift J l) (h' : IsRealLift K l') : ∃ k i : ℤ, l' = mvP z a k l ∧ k = j + 4 * i := by
  obtain ⟨i, hi⟩ := P205.lift_eq h
  obtain ⟨i', hi'⟩ := P205.lift_eq h'
  have h1 : IsRealLift (P1915.pull z a J) (MoT.S03F1.comp ⊤ (af z a) J.rep) := by
    have h2 := P348.pull_red (W := ⊤) (U := ⊤) ⟨0, trivial⟩ (af_conf z ha) J.rep
    have h3 : (localField ⊤ J : LocalAuxiliaryField ⊤) = reduceField commonPeriod J.rep := by
      show reduceField _ (restrictField ⊤ J.rep) = _
      rw [P701.restrict_top]
    show reduceField commonPeriod _ = scalarPullback ⊤ ⊤ (af z a) (localField ⊤ J)
    rw [h3]; exact h2.symm
  obtain ⟨i₂, h2⟩ := P205.lift_eq h1
  refine ⟨j + 4 * i' - 4 * i₂ - 4 * i, i' - i₂ - i, ?_, by ring⟩
  unfold mvP
  rw [hi', hj, hi, P53.comp_shift (af_conf z ha), h2, P205.shift_shift, P205.shift_shift, P205.shift_shift]
  congr 1
  unfold commonPeriod
  push_cast; ring

/-- **One signed field.** -/
theorem signed_eq (hε : Scales ε) {c : S15.GridCode} {i : ℕ} {S : Finset ℂ} {ρ : ℝ} {r r' : Full} (h : Fit ε (K13.frameOf r)) (h' : Fit ε (K13.frameOf r'))
    (s : P1992.Sound (r.1.1,r.2)) (s' : P1992.Sound (r'.1.1,r'.2)) {n n' : ℕ} (hn : n = K13.rootCaller r.2.1 true) (hn' : n' = K13.rootCaller r'.2.1 true)
    (R : K13.IsRoot r.2.1 true n) (R' : K13.IsRoot r'.2.1 true n') (H : BaseAlike c i S ρ r r') :
    r'.2.1.1.1 = P1915.pull (shellShift c) (size c) r.2.1.1.1 := by
  have ha : size c ≠ 0 := rad_ne c
  have m := h.2 c
  obtain ⟨-,e1,e2⟩ := H.root
  have e3 := H.walls
  unfold P1602.SameWalls at e3
  rw [shell_aff] at e2 e3
  have A := alike_of ha hε h.1 h'.1 m e1 e2 e3
  have hL : LoopsVia (P1917.aff (shellShift c) (size c) ha) r.2.1.1.1 r'.2.1.1.1 := loopsVia_of h.1.pair h'.1.pair (by
    show SameSystem _ (walls false (rootView r'.1).1.2)
    rw [e1]; exact m.add)
  obtain ⟨j,hj⟩ := field_match hε h'.1.fine m.fine (inside_moved h.1.fine.valid h'.1.fine.valid m.fine.valid m.sys (partners h.1.nice hL e3))
  -- the central walls and their blue sides
  obtain ⟨W,t,x1,x2,x3,x4,x5,x6⟩ := P1992.root_full s.fine.seen R (P1551.centred s.fine.shown)
  obtain ⟨W',t',y1,y2,y3,y4,y5,y6⟩ := P1992.root_full s'.fine.seen R' (P1551.centred s'.fine.shown)
  obtain ⟨X,z1,z2,z3⟩ := A.mates.1 W x1
  have c1 : P1855.centreOf (r.1.1,r.2) = rootTrace r.2.1.1 := rfl
  have c2 : P1855.centreOf (r'.1.1,r'.2) = rootTrace r'.2.1.1 := rfl
  have hX : X = W' := P1992.wall_one s'.fine.seen z1 y1 (by
    refine (P1917.aff (shellShift c) (size c) ha).injective.image_injective ?_
    rw [z2, x4, y4, c1, c2]; exact A.root.symm)
  subst hX
  have ht : t' = t := by
    have b := H.blue.2.2
    rw [← hn, ← hn'] at b
    have b' : decide (t = .left) = decide (t' = .left) := x6.symm.trans (b.trans y6)
    cases t <;> cases t' <;> simp_all
  subst ht
  obtain ⟨k,l,k1,k2⟩ := lift_mate' ha hj (h.1.nice.lift false W x1).1 (h'.1.nice.lift false X y1).1
  have hm := mean_mate ha h.1 h'.1 A x1 y1 ⟨z2,z3⟩ k1 t'
  obtain ⟨q,hq⟩ := x5.2 rfl
  obtain ⟨q',hq'⟩ := y5.2 rfl
  have hg := P202.heightGap_pos'.ne'
  have hj4 : j = 4 * (q' - q - l) := by
    unfold baseMean at hm
    rw [hq, hq', mul_div_cancel_right₀ _ hg, mul_div_cancel_right₀ _ hg] at hm
    have : (4 * q' : ℤ) = 4 * q + k := by exact_mod_cast hm
    omega
  have e : reduceField commonPeriod r'.2.1.1.1.rep = reduceField commonPeriod (P1915.pull (shellShift c) (size c) r.2.1.1.1).rep := by
    have hj' : r'.2.1.1.1.rep = shift (P1915.pull (shellShift c) (size c) r.2.1.1.1).rep ((q' - q - l : ℤ) * commonPeriod) := by
      rw [show ((q' - q - l : ℤ) : ℝ) * commonPeriod = (j : ℝ) * heightGap by rw [hj4]; unfold commonPeriod; push_cast; ring]
      exact hj
    rw [hj', N28_4Fin.reduce_shift_int]
  rwa [N21_2.reduce_rep commonPeriod_pos, N21_2.reduce_rep commonPeriod_pos] at e

end CriticalFK.P2029
#print axioms CriticalFK.P2029.signed_eq
