import CriticalFK.P652Build
import CriticalFK.P909Data

/-! P1227: the questions below the child `i` of a recursion `P652.fan` are the questions of the recursion with the start window of the child, read in
the world of the child (its disk, its numbers, its uniforms). Deterministic. -/
noncomputable section
open Set
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1227
open S48 P908 P909 P652

/-- Coordinates of a rim below the child `i` (`c`) and of the same rim seen from this child (`c'`). `c0`: the rim of the child. -/
def Rel (i : ℕ) (c0 c c' : Coord) : Prop :=
  (c.1 = i :: c'.1 ∧ (c'.1 = [] → c0.1 ≠ []) ∧ c.2 = c'.2) ∨
  (c0.1 = [] ∧ c.1 = [] ∧ c'.1 = [] ∧ c'.2.1 = ownC c0 c.2.1 ∧ c'.2.2.1 = ownC c0 c.2.2.1 ∧ c'.2.2.2.1 = ownC c0 c.2.2.2.1 ∧
    c.2.2.2.2 = c0.2.2.2.2 * c'.2.2.2.2 ∧ c0.2.1 ≤ c.2.1 ∧ c.2.1 < c.2.2.1 ∧ c.2.2.1 ≤ c0.2.2.1)

theorem ownC_lt {c0 : Coord} (h : 0 < c0.2.2.2.2) {p q : ℝ} : ownC c0 p < ownC c0 q ↔ p < q := by
  unfold ownC; rw [mul_lt_mul_iff_left₀ h]; simp

theorem ownC_max {c0 : Coord} (h : 0 < c0.2.2.2.2) (p q : ℝ) : ownC c0 (max p q) = max (ownC c0 p) (ownC c0 q) := by
  unfold ownC; rw [← max_sub_sub_right, max_mul_of_nonneg _ _ h.le]

theorem ownC_min {c0 : Coord} (h : 0 < c0.2.2.2.2) (p q : ℝ) : ownC c0 (min p q) = min (ownC c0 p) (ownC c0 q) := by
  unfold ownC; rw [← min_sub_sub_right, min_mul_of_nonneg _ _ h.le]

theorem ownC_back {c0 : Coord} (h : 0 < c0.2.2.2.2) (x r o : ℝ) : ownC c0 (x / (c0.2.2.2.2 * r) + o) = x / r + ownC c0 o := by
  unfold ownC
  have := h.ne'
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · field_simp; ring

theorem rel_whole (i : ℕ) (c0 : Coord) {b : List ℕ} (hb : b ≠ []) : Rel i c0 (i :: b, 0, 1, 0, 1) (b, 0, 1, 0, 1) :=
  Or.inl ⟨rfl, fun h => absurd h hb, rfl⟩

theorem rel_pass {i : ℕ} {c0 c c' : Coord} (h0 : c0.1 = [] → 0 < c0.2.2.2.2) (h : Rel i c0 c c') {b : List ℕ} (hb : b ≠ []) (x : ℝ × ℝ × ℝ) (t : ℝ) :
    Rel i c0 (passM (i :: b) c x t) (passM b c' x t) := by
  rcases h with ⟨h1, h2, h3⟩ | ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, g9⟩
  · unfold passM
    rw [h3]
    split_ifs
    · exact Or.inl ⟨h1, h2, rfl⟩
    · exact rel_whole i c0 hb
  · have hr := h0 g0
    have e1 : ownC c0 (max c.2.1 (x.1 / c.2.2.2.2 + c.2.2.2.1)) = max c'.2.1 (x.1 / c'.2.2.2.2 + c'.2.2.2.1) := by
      rw [ownC_max hr, g6, ownC_back hr, g3, g5]
    have e2 : ownC c0 (min c.2.2.1 (x.2.1 / c.2.2.2.2 + c.2.2.2.1)) = min c'.2.2.1 (x.2.1 / c'.2.2.2.2 + c'.2.2.2.1) := by
      rw [ownC_min hr, g6, ownC_back hr, g4, g5]
    have e3 : ownC c0 (x.2.2 / c.2.2.2.2 + c.2.2.2.1) = x.2.2 / c'.2.2.2.2 + c'.2.2.2.1 := by
      rw [g6, ownC_back hr, g5]
    unfold passM
    rw [← e1, ← e2, ← e3]
    by_cases hlt : max c.2.1 (x.1 / c.2.2.2.2 + c.2.2.2.1) < min c.2.2.1 (x.2.1 / c.2.2.2.2 + c.2.2.2.1)
    · rw [ite_eq_left hlt, ite_eq_left ((ownC_lt hr).2 hlt)]
      exact Or.inr ⟨g0, g1, g2, rfl, rfl, rfl, by change c.2.2.2.2 / |t| = _ * (c'.2.2.2.2 / |t|); rw [g6, mul_div_assoc], g7.trans (le_max_left _ _), hlt,
        (min_le_left _ _).trans g9⟩
    · rw [ite_eq_right hlt, ite_eq_right fun h => hlt ((ownC_lt hr).1 h)]
      exact rel_whole i c0 hb

theorem rel_child {i : ℕ} {c0 c c' : Coord} (h0 : c0.1 = [] → 0 < c0.2.2.2.2) (h : Rel i c0 c c') {b : List ℕ} (hb : b ≠ []) (n : ℕ)
    (v : S07.CornerPath) : Rel i c0 (childM (i :: b) n c v) (childM b n c' v) := by
  unfold childM
  split_ifs
  · exact rel_whole i c0 hb
  · exact rel_pass h0 h hb _ _
  · exact rel_whole i c0 hb

/-- The numbers `m'` of the child `i` whose rim is `c0`, from the numbers `m`. -/
structure Reads (i : ℕ) (c0 : Coord) (m m' : P660.Marks) : Prop where
  below : ∀ b ≠ [], ∀ k, m (i :: b) k = m' b k
  fresh : c0.1 ≠ [] → ∀ k, m [i] k = m' [] k
  kept : c0.1 = [] → ∀ lo hi, c0.2.1 ≤ lo → lo < hi → hi ≤ c0.2.2.1 → ∀ q q' : ℝ × ℝ,
    aim ([], ownC c0 lo, ownC c0 hi, q') m' = ownC c0 (aim ([], lo, hi, q) m)

theorem aim_rel {i : ℕ} {c0 c c' : Coord} {m m' : P660.Marks} (hm : Reads i c0 m m') (h : Rel i c0 c c') :
    ownC c (aim c m) = ownC c' (aim c' m') := by
  rcases h with ⟨h1, h2, h3⟩ | ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, g9⟩
  · have e : ∀ k, m c.1 (k + 1) = m' c'.1 (k + 1) := fun k => by
      rw [h1]
      by_cases hb : c'.1 = []
      · rw [hb]; exact hm.fresh (h2 hb) _
      · exact hm.below _ hb _
    have e2 : P652.Elig c m = P652.Elig c' m' := funext fun j => propext (by unfold P652.Elig; rw [e, h3])
    let F : (ℕ → Prop) → ℕ := fun p => (if h : ∃ j, p j then some (Nat.find h) else none : Option ℕ).getD 0
    have e3 : aim c m = aim c' m' := by
      change m c.1 (F (P652.Elig c m) + 1) = m' c'.1 (F (P652.Elig c' m') + 1)
      rw [e, e2]
    rw [e3]; unfold ownC; rw [h3]
  · obtain ⟨b, lo, hi, q⟩ := c
    obtain ⟨b', lo', hi', q'⟩ := c'
    dsimp only at g1 g2 g3 g4 g5 g6 g7 g8 g9
    subst g1 g2 g3 g4
    rw [hm.kept g0 lo hi g7 g8 g9 q q']
    generalize aim ([], lo, hi, q) m = p
    unfold ownC at g5 ⊢
    dsimp only
    rw [g5, g6]; ring

variable {Ω : Type} [MeasurableSpace Ω] (T : TreeSpace Ω) (f : (LoopDisk × ℝ) → unitInterval → Ω) (w : Option (ℝ × ℝ))

/-- The rim of the child `i` of the root. -/
theorem quest_kid (z : World) (i : ℕ) : (quest T f w [i] z).1 = kid w ((fan T f w).path z []) i := rfl

theorem start_rel (v : S07.CornerPath) (i : ℕ) (h0 : (kid w v i).1 = [] → (kid w v i).2.1 < (kid w v i).2.2.1)
    (h1 : (kid w v i).1 ≠ [] → kid w v i = ([i], 0, 1, 0, 1)) :
    Rel i (kid w v i) (kid w v i) (toCoord (startRim (toStart (kidStart w v i)))) := by
  by_cases h : (kid w v i).1 = []
  · have e : toStart (kidStart w v i) = some (ownC (kid w v i) (kid w v i).2.1, ownC (kid w v i) (kid w v i).2.2.1) := by
      unfold toStart kidStart
      rw [ite_eq_left (decide_eq_true (p := Inherits w v i) h)]; rfl
    rw [e]
    refine Or.inr ⟨h, h, rfl, rfl, rfl, ?_, (mul_one _).symm, le_rfl, h0 h, le_rfl⟩
    change (0 : ℝ) = ownC _ _
    unfold ownC; ring
  · have e : toStart (kidStart w v i) = none := by
      unfold toStart kidStart
      rw [ite_eq_right fun h' => h (of_decide_eq_true (p := Inherits w v i) h')]
    rw [e]
    refine Or.inl ⟨?_, fun _ => h, ?_⟩ <;> rw [h1 h] <;> rfl

/-- **The questions below a child.** -/
theorem quest_below {z ξ : World} {i : ℕ} (hr : (kid w ((fan T f w).path z []) i).1 = [] → 0 < (kid w ((fan T f w).path z []) i).2.2.2.2)
    (h0 : (kid w ((fan T f w).path z []) i).1 = [] → (kid w ((fan T f w).path z []) i).2.1 < (kid w ((fan T f w).path z []) i).2.2.1)
    (h1 : (kid w ((fan T f w).path z []) i).1 ≠ [] → kid w ((fan T f w).path z []) i = ([i], 0, 1, 0, 1))
    (hy : ξ.1.1 = (quest T f w [i] z).2.1) (hU : ∀ b, ξ.2 b = z.2 (i :: b)) (hm : Reads i (kid w ((fan T f w).path z []) i) z.1.2 ξ.1.2) :
    ∀ r : List ℕ, Rel i (kid w ((fan T f w).path z []) i) (quest T f w (r ++ [i]) z).1
        (quest T f (toStart (kidStart w ((fan T f w).path z []) i)) r ξ).1 ∧
      (quest T f w (r ++ [i]) z).2 = (quest T f (toStart (kidStart w ((fan T f w).path z []) i)) r ξ).2
  | [] => by
    have h := start_rel w ((fan T f w).path z []) i h0 h1
    exact ⟨h, Prod.ext hy.symm (aim_rel hm h)⟩
  | j :: r => by
    obtain ⟨h2, h3⟩ := quest_below hr h0 h1 hy hU hm r
    have e : (r ++ [i]).reverse = i :: r.reverse := by simp
    have hb : r.reverse ++ [j] ≠ [] := by simp
    simp only [List.cons_append, quest, e]
    rw [← h3, hU]
    generalize f (quest T f w (r ++ [i]) z).2 (z.2 (i :: r.reverse)) = ω
    have h4 := rel_child hr h2 hb (rankM (T.path ω) j) (T.path ω)
    refine ⟨h4, Prod.ext ?_ (aim_rel hm h4)⟩
    have h5 : (childM (i :: (r.reverse ++ [j])) (rankM (T.path ω) j) (quest T f w (r ++ [i]) z).1 (T.path ω)).1 = i :: (r.reverse ++ [j]) ↔
        (childM (r.reverse ++ [j]) (rankM (T.path ω) j) (quest T f (toStart (kidStart w ((fan T f w).path z []) i)) r ξ).1 (T.path ω)).1 =
          r.reverse ++ [j] := by
      rcases h4 with h4 | h4
      · rw [h4.1]; simp
      · rw [h4.2.1, h4.2.2.1]; simp
    simp only [ahead, h5, hm.below _ hb]

/-- **The nodes below a child.** -/
theorem node_below {z ξ : World} {i : ℕ} (hr : (kid w ((fan T f w).path z []) i).1 = [] → 0 < (kid w ((fan T f w).path z []) i).2.2.2.2)
    (h0 : (kid w ((fan T f w).path z []) i).1 = [] → (kid w ((fan T f w).path z []) i).2.1 < (kid w ((fan T f w).path z []) i).2.2.1)
    (h1 : (kid w ((fan T f w).path z []) i).1 ≠ [] → kid w ((fan T f w).path z []) i = ([i], 0, 1, 0, 1))
    (hy : ξ.1.1 = (quest T f w [i] z).2.1) (hU : ∀ b, ξ.2 b = z.2 (i :: b)) (hm : Reads i (kid w ((fan T f w).path z []) i) z.1.2 ξ.1.2) (b : List ℕ) :
    (fan T f w).node z (i :: b) = (fan T f (toStart (kidStart w ((fan T f w).path z []) i))).node ξ b := by
  change f (quest T f w (i :: b).reverse z).2 (z.2 (i :: b)) = f (quest T f _ b.reverse ξ).2 (ξ.2 b)
  rw [hU, List.reverse_cons, (quest_below T f w hr h0 h1 hy hU hm b.reverse).2]

end CriticalFK.P1227
#print axioms CriticalFK.P1227.node_below
