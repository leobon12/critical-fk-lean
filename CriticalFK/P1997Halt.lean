import CriticalFK.P1997Tidy
import CriticalFK.P1997Placed
import CriticalFK.P1694
import CriticalFK.P1587Limit
import CriticalFK.P1693Rank

/-! P1997: the entry of a terminal is the stopped caller (`Stopped`): the formulas of P1694 for root, labels and children, read with the facts of `Sane`. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1997
open I01 P1153 P1374 P2036 P1771 P1694 P1696
open P598 (sideOf BornAt offset remains nodeAt kid)
open P594 (perimOf)
open P560 (Present Inherits labelAt LabelFine Run TermIndex)

theorem subtree_below (a : S12.Address) (T : S12.PrimaryInput) : P1163.subtree a T = P598.treeBelow a T := P1587.tree_below a T

theorem below_one (T : S12.PrimaryInput) (r : ℕ) (e : S12.Address) (hT : ∀ l v, T l = .inr v → v.1 = Encodable.encode l) :
    T (r :: e) = P1163.rekey (Encodable.encode (r :: e)) (P1163.subtree [r] T e) := by
  have h : P1163.below [r] e = r :: e := by simp [P1163.below]
  unfold P1163.subtree
  rw [h]
  cases he : T (r :: e) with
  | inl u => rfl
  | inr v => exact congrArg Sum.inr (Prod.ext (hT _ v he) rfl)

section
variable {v : SurfaceInput} {c : FiniteChartCode} {P : ℕ → ℝ} {x : ℕ → PalmSample} {m : ℕ → MosaicMarks} {C : ChartCut c}
  {i : ℕ} {e a : S12.Address} {s : MosaicTime} {b : Option (Fin c.blocks)} {ι : ℕ} {θ : ℝ≥0}

theorem life_iff (S : Sane v) (a : S12.Address) (θ : ℝ≥0) : (θ : ℝ≥0∞) < life (nd v a) ↔ (θ : ℝ) < (life (nd v a)).toReal := by
  rw [← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_lt_iff_lt_toReal θ.2 (S.facts.tree.top a)

theorem early (S : Sane v) (K : Site c P x m v.1 C i e s a (nd v a) b ι θ) : (θ : ℝ≥0∞) < life (nd v a) := (life_iff S a θ).2 K.early

/-- The later children are those which are born after the stop. -/
theorem after_iff_late (_ : Sane v) (K : Site c P x m v.1 C i e s a (nd v a) b ι θ) {k : ℕ} {τ : ℝ≥0} (h0 : G (path (nd v a)) τ ≠ 0)
    (h1 : perimOf (v.1 (P873.child a k)) = |G (path (nd v a)) τ|) : After c P x m e s a k ↔ θ < τ := by
  obtain ⟨w, hw, -⟩ := K.root
  refine ⟨fun h => after_late K hw h h0 h1, fun h => ?_⟩
  by_contra hc
  exact absurd h (not_lt.2 ((after_time K.ctx K.time h0 h1).2 hc))

theorem keeps_iff (S : Sane v) (K : Site c P x m v.1 C i e s a (nd v a) b ι θ) (j : ℕ) : Keeps v.1 a (After c P x m e s a) j ↔ (remains (nd v a) θ j).isSome := by
  rw [S.stays_iff (early S K)]
  refine and_congr_right fun _ => ⟨fun h k τ h1 h2 h3 h4 => (after_iff_late S K h3 h4).1 (h k h1 h2), fun h k h1 h2 => ?_⟩
  obtain ⟨τ, h3, h4⟩ := S.facts.tree.kid a k
  exact (after_iff_late S K h3 h4).2 (h k τ h1 h2 h3 h4)

/-- The place of a label, counted from the target, in the words of P1694. -/
theorem gap_eq (S : Sane v) (a : S12.Address) {j : ℕ} (hj : Present v.1 a j) (hl : 0 < life (nd v a)) : gap v.1 a (nd v a) j * tot (path (nd v a)) 0 = spotOf v a j := by
  have hL := S.facts.tree.labels
  have hz := S.aim_zero hl
  obtain ⟨h1, h2, h3, h4⟩ := aim_spec hL a
  have hsum : path (nd v a) 0 0 + path (nd v a) 0 1 = perimOf (v.1 a) := by rw [S.facts.tree.node a]; rfl
  have ht : tot (path (nd v a)) 0 = perimOf (v.1 a) := hsum
  have a0 := (S.proper.alive a _ (S.facts.tree.node a) 0 (by exact_mod_cast hl) 0).1
  have a1 := (S.proper.alive a _ (S.facts.tree.node a) 0 (by exact_mod_cast hl) 1).1
  have hP : 0 < perimOf (v.1 a) := by rw [← hsum]; exact add_pos a0 a1
  have key : LeftOf v.1 a (nd v a) j ↔ spotOf v a j < 0 := by
    constructor
    · rintro ⟨k, τ, k1, k2, k3, k4, k5⟩
      obtain ⟨τ', q1, q2, -, -, -, -, q3⟩ := S.cut_at k1.2 k2
      obtain rfl := S.facts.tree.ties a τ τ' k3 (k4.symm.trans q2)
      exact q3.2 k5
    · intro hlt
      have hne : j ≠ aim v.1 a := by rintro rfl; exact absurd hz hlt.ne
      obtain ⟨k, ⟨k1, k2⟩, -⟩ := h4 j hne hj
      obtain ⟨τ, q1, q2, -, -, -, -, q3⟩ := S.cut_at k1.2 k2
      exact ⟨k, τ, k1, k2, q1, q2, q3.1 hlt⟩
  rw [ht]
  unfold gap
  set y := labelAt v.1 a j - P560.sourceOf (v.1 a) with hy
  set y₀ := labelAt v.1 a (aim v.1 a) - P560.sourceOf (v.1 a) with hy₀
  have e1 : spotOf v a j = (Int.fract y - Int.fract y₀) * perimOf (v.1 a) := by
    unfold spotOf at hz ⊢; linarith
  have f1 := Int.fract_nonneg y
  have f2 := Int.fract_lt_one y
  have f3 := Int.fract_nonneg y₀
  have f4 := Int.fract_lt_one y₀
  rw [e1]
  congr 1
  split_ifs with h
  · have h5 : Int.fract y < Int.fract y₀ := by
      have := key.1 h; rw [e1] at this
      by_contra hc
      exact absurd this (not_lt.2 (mul_nonneg (sub_nonneg.2 (not_lt.1 hc)) hP.le))
    have e2 : labelAt v.1 a (aim v.1 a) - labelAt v.1 a j = (Int.fract y₀ - Int.fract y) + ((⌊y₀⌋ - ⌊y⌋ : ℤ) : ℝ) := by
      push_cast; linarith [Int.self_sub_floor y, Int.self_sub_floor y₀]
    rw [e2, Int.fract_add_intCast, Int.fract_eq_self.2 ⟨by linarith, by linarith⟩]; ring
  · have h5 : Int.fract y₀ ≤ Int.fract y := by
      by_contra hc
      exact h (key.2 (by rw [e1]; exact mul_neg_of_neg_of_pos (sub_neg.2 (not_le.1 hc)) hP))
    have e2 : labelAt v.1 a j - labelAt v.1 a (aim v.1 a) = (Int.fract y - Int.fract y₀) + ((⌊y⌋ - ⌊y₀⌋ : ℤ) : ℝ) := by
      push_cast; linarith [Int.self_sub_floor y, Int.self_sub_floor y₀]
    rw [e2, Int.fract_add_intCast, Int.fract_eq_self.2 ⟨by linarith, by linarith⟩]

theorem remains_seat {p : S12.PrimaryNode} {s : ℝ≥0} {j : ℕ} (h : ¬ (remains p s j).isSome) : seat p s j = 1 := by
  unfold seat; rw [Option.not_isSome_iff_eq_none.1 h]

/-- **The labels of the entry.** -/
theorem labels_seat (S : Sane v) (K : Site c P x m v.1 C i e s a (nd v a) b ι θ) {w} (hw : C.2.2 b ι [] = .inr w) :
    w.2.2.2.2.2.2.2 = ordered (seat (nd v a) θ) := by
  have hl := early S K
  have hpath : path w 0 = path (nd v a) θ := by rw [route K hw 0, add_zero]
  have hpos := fun i => (S.proper.alive a _ (S.facts.tree.node a) θ hl i).1
  obtain ⟨l1, l2⟩ := K.labels hw (by rw [hpath]; exact add_pos (hpos 0) (hpos 1))
  have hk := keeps_iff S K
  have hseat : ∀ j, Keeps v.1 a (After c P x m e s a) j → place v.1 a (nd v a) (path w 0) j = seat (nd v a) θ j := fun j hj => by
    have h1 := (hk j).1 hj
    unfold place seat
    rw [S.remains_eq h1, gap_eq S a hj.1 (zero_le.trans_lt hl), hpath]
    rfl
  have h1 : ∀ j, (if Keeps v.1 a (After c P x m e s a) j then place v.1 a (nd v a) (path w 0) j else 1) = seat (nd v a) θ j := fun j => by
    split_ifs with h
    · exact hseat j h
    · exact (remains_seat fun h' => h ((hk j).2 h')).symm
  unfold ordered
  refine Prod.ext (funext fun j => by rw [l1, h1]) (funext fun q => ?_)
  rw [l2]
  dsimp only
  congr 1
  have hlt : ∀ j, Keeps v.1 a (After c P x m e s a) j → seat (nd v a) θ j < 1 := fun j hj => by
    have h2 := (hk j).1 hj
    obtain ⟨-, h3⟩ := S.remains_iff'.1 h2
    unfold seat
    rw [S.remains_eq h2]
    change (path (nd v a) θ 0 + spotOf v a j) / (path (nd v a) θ 0 + path (nd v a) θ 1) < 1
    rw [div_lt_one (add_pos (hpos 0) (hpos 1))]
    linarith [(h3 θ le_rfl).2]
  by_cases k2 : Keeps v.1 a (After c P x m e s a) q.unpair.2
  · by_cases k1 : Keeps v.1 a (After c P x m e s a) q.unpair.1
    · rw [hseat _ k1, hseat _ k2]
      by_cases h : seat (nd v a) θ q.unpair.2 < seat (nd v a) θ q.unpair.1
      · rw [ite_eq_left ⟨k2, fun _ => h⟩, ite_eq_right (not_le.2 h)]
      · rw [ite_eq_right fun h' => h (h'.2 k1), ite_eq_left (not_lt.1 h)]
    · have := remains_seat fun h' => k1 ((hk _).2 h')
      rw [ite_eq_left ⟨k2, fun h => absurd h k1⟩, this, ite_eq_right (not_le.2 (hlt _ k2))]
  · have := remains_seat fun h' => k2 ((hk _).2 h')
    have h3 : seat (nd v a) θ q.unpair.1 ≤ 1 := by
      by_cases k1 : Keeps v.1 a (After c P x m e s a) q.unpair.1
      · exact (hlt _ k1).le
      · exact (remains_seat fun h' => k1 ((hk _).2 h')).le
    rw [ite_eq_right fun h => k2 h.1, this, ite_eq_left h3]

/-- **An entry which is a stopped caller.** -/
theorem stopped_site (S : Sane v) (K : Site c P x m v.1 C i e s a (nd v a) b ι θ) {u : ℝ≥0} (hs : ¬ (θ = 0 ∧ P560.sourceOf (v.1 a) ≠ 0))
    (hg : ∀ (x : PalmSample) (P : ℝ) (m : MosaicMarks), cutSign c x P m b ι = terminalSign x (piece c x P m i (.terminal e s))) :
    Stopped v (a,θ,u) (C.2.1 b ι) (C.2.2 b ι) := by
  obtain ⟨w, hw, -⟩ := K.root
  have hlab := labels_seat S K hw
  obtain ⟨a1, a2, a3, a4, -⟩ := K.head hw
  refine ⟨nd v a, S.facts.node_at a, .inr ⟨fun h => hs ⟨h.1, by rw [← source_eq a S.facts]; exact h.2⟩, by rw [K.mode hg hw, hlab]; rfl, ?_, fun r => ?_⟩⟩
  · rw [hw]
    change (Sum.inr (w.1,w.2.1,w.2.2.1,w.2.2.2.1,0,0,stepWordPath 0 [],w.2.2.2.2.2.2.2) : Unit ⊕ S12.PrimaryNode) = _
    rw [a1, a2, a3, a4, hlab]
  · refine ⟨kid a (Nat.nth (After c P x m e s a) r), ?_, fun e' => ?_⟩
    · have h := S.rank_nth (a := a) (after_infinite K) r
      convert h using 1
      ext d
      constructor
      · rintro ⟨k, σ, τ, rfl, h1, h2⟩
        obtain ⟨h3, h4⟩ := S.facts.jump_of h1
        exact ⟨k, (after_iff_late S K h3 h4).2 h2, rfl⟩
      · rintro ⟨k, h1, rfl⟩
        obtain ⟨σ, τ, h2⟩ := S.born a k
        obtain ⟨h3, h4⟩ := S.facts.jump_of h2
        exact ⟨k, σ, τ, rfl, h2, (after_iff_late S K h3 h4).1 h1⟩
    · rw [below_one _ r e' (entry_births K.ctx.run b ι)]
      have h1 : P1163.subtree [r] (C.2.2 b ι) = P1163.subtree (P873.child a (Nat.nth (After c P x m e s a) r)) v.1 := kids K r
      rw [h1, subtree_below, P2066.kid_child]
end

end CriticalFK.P1997
