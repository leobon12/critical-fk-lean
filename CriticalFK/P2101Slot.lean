import CriticalFK.P2098Near

/-! P2101: slots of one polygon at labels near or far from a label of the base: exact numbers (`slot_label`); the state behind a jump (`after_jump`). -/
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped Classical BigOperators ENNReal NNReal
namespace CriticalFK.P2101
open I01 S08 S09 P579 P1491 P2012 P2013

/-- The finite side of a coordinate of the records. -/
def bs (i : Fin 2) : F14.Side := if i = 0 then .left else .right

theorem cont_bs (i : Fin 2) : continuumSide (bs i) = sideOf i := by
  unfold bs sideOf; split_ifs <;> rfl

theorem near_abs {a b : ℤ} (h1 : a - b ≤ 2) (h2 : b - a ≤ 2) : |a| ≤ |b| + 2 := by
  have := abs_sub_abs_le_abs_sub a b
  have h3 : |a - b| ≤ 2 := abs_le.2 ⟨by omega, h1⟩
  omega

theorem near_neg {a b : ℤ} (h1 : a + b ≤ 2) (h2 : -(a + b) ≤ 2) : |a| ≤ |b| + 2 := by
  rw [← abs_neg b]; exact near_abs (by omega) (by omega)

/-- The height of a slot on the side of the label differs from the height at the base by the distance of the labels, up to 2; a slot of the other side is far. -/
theorem slot_label {n : ℕ+} {M : ST1.Decorated n} (G : DrawnTrace M) {x u b k : ℕ} {c c' : SideLengths} (i : Fin 2)
    (h1 : (c.left : ℤ) = lft G.trace x u) (h2 : (c'.left : ℤ) = lft G.trace x b) (h3 : (c'.right : ℤ) = rgt G.trace x b) (h0 : 1 ≤ k)
    {L : ℤ} (hL : L = G.trace.height u - k ∨ L = G.trace.height u - k + 1) :
    ((occOf c k).side = bs i ∧ |L - G.trace.label b i| ≤ |((occOf c k).height : ℤ) - c'.get (bs i)| + 2 ∧
      |((occOf c k).height : ℤ) - c'.get (bs i)| ≤ |L - G.trace.label b i| + 2) ∨
    ((occOf c k).side ≠ bs i ∧ (c'.get (bs i) : ℤ) + (occOf c k).height ≤ |L - G.trace.label b i|) := by
  unfold lft at h1 h2
  unfold rgt at h3
  change L = G.trace.path u 0 - k ∨ L = G.trace.path u 0 - k + 1 at hL
  have e0 : G.trace.label b 0 = G.trace.path b 0 := rfl
  have e1 : G.trace.label b 1 = -G.trace.path b 1 - ((G.trace.perimeter : ℤ) - 1) := rfl
  unfold occOf
  rw [ite_eq_right (by omega : ¬ k = 0)]
  rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl <;> split_ifs with h4
  · left
    refine ⟨rfl, ?_⟩
    rw [e0]; simp only [bs, ite_true, SideLengths.get]; rw [Nat.cast_sub h4]; push_cast
    constructor <;> refine near_abs ?_ ?_ <;> omega
  · right
    refine ⟨by simp [bs], ?_⟩
    rw [e0]; simp only [bs, ite_true, SideLengths.get]; rw [Nat.cast_sub (by omega)]; push_cast
    refine le_trans ?_ (neg_le_abs _)
    omega
  · right
    refine ⟨by simp [bs], ?_⟩
    rw [e1]; simp only [bs, one_ne_zero, ite_false, SideLengths.get]; rw [Nat.cast_sub h4]; push_cast
    refine le_trans ?_ (le_abs_self _)
    omega
  · left
    refine ⟨by simp [bs], ?_⟩
    rw [e1]; simp only [bs, one_ne_zero, ite_false, SideLengths.get]; rw [Nat.cast_sub (by omega)]; push_cast
    constructor <;> refine near_neg ?_ ?_ <;> omega

section Jump
variable {N : ℕ → ℕ+} {M : ∀ n, ST1.Decorated (N n)} {U : Ultrafilter ℕ} {ρ : ℕ → ℝ} {G : ∀ n, DrawnTrace (M n)} {x : ℕ → ℕ}
  {h : ∀ n, ST1.FlagSphere (M n).1.val → ST1.Sphere} {s : ℝ} {X : S48.StepData} {view : ℂ → ST1.Sphere} {σ : ℕ → ℕ → ℕ} {l : ℕ → ℝ≥0 ≃o ℝ≥0}

/-- Behind the step of a jump the side of the jump has the height after the jump. -/
theorem after_len (F : Flow U ρ G x h s X view σ l) {j : ℕ} {c : S05.PinchDisk S05.D} {b : F14.Side} (hc : Pc X j c (continuumSide b)) :
    Tendsto (fun n => len G x n b (σ j n + 1)) U (𝓝 (S07.sidePath X.path (continuumSide b) c.time)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [F.ultra (F.tr.jump j c hc.1 (ε/2) (by linarith))] with n hn
  obtain ⟨-, ⟨a, ha, st, c0, h1, h2, h3, -, -, h4, -, h5, -⟩, -⟩ := hn
  obtain rfl : a = continuumSide b := P2013.toBool_inj (ha.trans hc.2.side.symm)
  have hb : st.side = b := by
    revert h3; cases st.side <;> cases b <;> simp [continuumSide]
  have e1 := P187.ht_eq h2 b
  have e2 : sequenceMove (S48.asSequence (wordOf (G n).trace)) (σ j n) = (b, st.increment) := by
    have : S48.asSequence (wordOf (G n).trace) (σ j n) = some st := h1
    simp only [sequenceMove, this]
    rw [← hb]; cases st <;> rfl
  have e3 : len G x n b (σ j n + 1) = (c0.get b : ℝ) / (G n).trace.perimeter + (st.increment : ℝ) / (G n).trace.perimeter := by
    unfold len P187.sd P187.ht
    rw [P165.disp_succ, e2]
    unfold P187.ht at e1
    rw [← add_div]
    congr 1
    simp only [ite_true]
    rw [← add_assoc]
    push_cast
    have : ((splitAt (G n).trace (x n)).get b : ℝ) + (P165.disp (S48.asSequence (wordOf (G n).trace)) b (σ j n) : ℝ) = (c0.get b : ℝ) := by
      exact_mod_cast e1.symm
    rw [this]
  rw [hb] at h5
  rw [Real.dist_eq, e3]
  unfold S07.sideJump at h4
  rw [abs_lt] at h4 h5 ⊢
  constructor <;> linarith [h4.1, h4.2, h5.1, h5.2]

/-- The state behind the step of a jump tends to the copy after the jump. -/
theorem after_jump (F : Flow U ρ G x h s X view σ l) {j : ℕ} {c : S05.PinchDisk S05.D} {b : F14.Side} (hc : Pc X j c (continuumSide b)) :
    Mid U G X.path l (fun n => σ j n + 1) c.time true := by
  have ht : Tendsto (fun n => ((σ j n + 1 : ℕ) : ℝ) / F05.peelingTime ((G n).trace.perimeter)) U (𝓝 (c.time : ℝ)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [F.ultra (F.tr.jump j c hc.1 ε hε)] with n hn
    obtain ⟨-, ⟨a, -, st, d, -, -, -, -, h1, -⟩, -⟩ := hn
    rw [Real.dist_eq]; push_cast; exact h1
  have hl : (c.time : ℝ≥0∞) < X.path.1 := hc.2.jump.2.1
  rcases F.mid_or_late (fun n => σ j n + 1) with ⟨t, p, hm⟩ | hL
  · obtain rfl : t = c.time := NNReal.coe_injective (tendsto_nhds_unique (F.mid_time hm) ht)
    cases p with
    | true => exact hm
    | false =>
      have h1 := tendsto_nhds_unique (F.mid_side hm b) (after_len F hc)
      refine absurd ?_ hc.2.jump.2.2
      change S07.sidePath X.path _ _ - S07.sideLeft X.path _ _ = 0
      rw [← h1]; simp [stateHeight]
  · exact (F.not_late (Eventually.of_forall fun n => le_rfl) ht hl hL).elim
end Jump

end CriticalFK.P2101
