import CriticalFK.P1232Root
import CriticalFK.P659Directions

/-! P1232: sign and direction of the child `[i]` are those of its step, hence of the jump. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1232
open I01 S08 S48 P656 P658 P842 P909

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}
  {Φ : FanSpace T Z} {M : Master T} {d : ℕ} {X : ℕ → FanInput} {w : ℕ → Window} {z : Z} {A : ℕ → Tapes} {ν : ℕ → M.N}

theorem joined_exact {p : ℕ} {D : S03.Disk p} {J : JoinedDisk p D} (h : joinedDisk D = some J) : J.Exact := by
  unfold joinedDisk at h
  split_ifs at h with h1
  exact Option.some.inj h ▸ h1.choose_spec

theorem Setup.sign (h : Setup Φ M d X w z A ν) (i : ℕ) :
    ∀ᶠ n in atTop, ∀ J ev J' φ, Pack (w n) (X n) (A n) i J ev J' φ →
      (detachedCaller (seeded J (X n).2) (startCaller J (X n).2 (w n)) ev).positive = Φ.positive z [i] ∧
      callerDirection (seeded J (X n).2) (detachedCaller (seeded J (X n).2) (startCaller J (X n).2 (w n)) ev) = Φ.rightward z [i] := by
  obtain ⟨j, hj, -, hne, -⟩ := h.jump i
  have hs := abs_pos.2 hne
  have hinv : Tendsto (fun n => 2 / ((X n).1.1 : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).comp h.root.size
  have hpos : Φ.positive z [i] = decide (0 < S07.sideJump (Φ.path z []) j.2 j.1) := by
    change decide (S07.positiveJump (Φ.path z []) (bySize (Φ.path z []) i)) = _
    refine decide_eq_decide.2 ⟨fun ⟨j', h1, h2⟩ => ?_, fun h1 => ⟨j, hj, h1⟩⟩
    obtain rfl := Option.some.inj (hj.symm.trans h1)
    exact h2
  have hright : Φ.rightward z [i] = decide (0 < S07.sideJump (Φ.path z []) j.2 j.1 ∧ j.2 = S07.Side.right) := by
    change (match S07.jumpEnumeration (Φ.path z []) (bySize (Φ.path z []) i) with
      | none => false
      | some (j : ℝ≥0 × S07.Side) => decide (0 < S07.sideJump (Φ.path z []) j.2 j.1 ∧ j.2 = S07.Side.right)) = _
    rw [hj]
  rw [hpos, hright]
  filter_upwards [h.root.step i _ (half_pos hs), hinv.eventually_lt_const (half_pos hs)] with n h1 h2 J ev J' φ hP
  have hk' : (0 : ℝ) < (X n).1.1 := by have := hP.per; exact_mod_cast (by omega : 0 < (X n).1.1)
  obtain ⟨j', hj', s0, c0, d1, -, d3, -, -, d4, -⟩ := h1.2.2.2.2
  obtain rfl := Option.some.inj (hj.symm.trans hj')
  rw [rich_eq hP.cap] at d1
  have hstep : s0 = ev.step := by
    have h5 : (callerSteps (seeded J (X n).2) (startCaller J (X n).2 (w n)))[pick (rich (w n) (X n)).1 i]? = some ev.step := by
      unfold callerSteps
      rw [List.getElem?_map, hP.step]; rfl
    rw [rich_eq hP.cap] at h5
    exact Option.some.inj (d1.symm.trans h5)
  subst hstep
  rw [abs_lt] at d4
  cases hst : ev.step with
  | bridge s l =>
    rw [hst] at d4
    have h3 : ((F14.Step.bridge s l).increment : ℝ) / (X n).1.1 ≤ 0 := by
      refine div_nonpos_of_nonpos_of_nonneg ?_ hk'.le
      change ((-(l : ℤ) - 2 : ℤ) : ℝ) ≤ 0
      push_cast
      have : (0 : ℝ) ≤ l := Nat.cast_nonneg _
      linarith
    have h4 : ¬ 0 < S07.sideJump (Φ.path z []) j.2 j.1 := fun h0 => by
      rw [abs_of_pos h0] at d4; linarith [d4.1]
    have h5 : (detachedCaller (seeded J (X n).2) (startCaller J (X n).2 (w n)) ev).positive = false := by
      unfold detachedCaller
      rw [hst]
      dsimp only
      split_ifs <;> rfl
    rw [callerDirection, h5]
    simp [h4]
  | face s runs =>
    rw [hst] at d3 d4
    have h3 : -(2 / ((X n).1.1 : ℝ)) ≤ ((F14.Step.face s runs).increment : ℝ) / (X n).1.1 := by
      rw [← neg_div, div_le_div_iff_of_pos_right hk']
      change (-2 : ℝ) ≤ (((runs.length : ℤ) - 2 : ℤ) : ℝ)
      push_cast
      have : (0 : ℝ) ≤ runs.length := Nat.cast_nonneg _
      linarith
    have h4 : 0 < S07.sideJump (Φ.path z []) j.2 j.1 := by
      by_contra h0
      have h6 : S07.sideJump (Φ.path z []) j.2 j.1 < 0 := lt_of_le_of_ne (not_lt.1 h0) hne
      rw [abs_of_neg h6] at d4 h2
      linarith [d4.2]
    have hdet : detachedCaller (seeded J (X n).2) (startCaller J (X n).2 (w n)) ev = freshCaller (seeded J (X n).2) ev.child true := by
      unfold detachedCaller
      rw [hst]
    obtain ⟨y, hy, hev⟩ := P659.caller_event_located (x := seeded J (X n).2) (c := startCaller J (X n).2 (w n))
      (by rw [start_disk]; exact P659.cap_located (joined_exact hP.cap)) (List.mem_of_getElem? hP.step)
    have hdir := P659.event_face_direction hy hev hst hP.pos
    rw [callerDirection, hdet]
    refine ⟨by simp [freshCaller, h4], ?_⟩
    change (true && physicalDirection _ ev.child.outerFlag) = _
    rw [Bool.true_and]
    change continuumSide s = j.2 at d3
    have h7 : decide (0 < S07.sideJump (Φ.path z []) j.2 j.1 ∧ j.2 = S07.Side.right) = decide (j.2 = S07.Side.right) :=
      decide_eq_decide.2 ⟨fun h0 => h0.2, fun h0 => ⟨h4, h0⟩⟩
    rw [h7, ← d3, hdir]
    cases physicalDirection (seeded J (X n).2) ev.child.outerFlag <;> rfl

end CriticalFK.P1232
#print axioms CriticalFK.P1232.Setup.sign
