import CriticalFK.P2196Tree
import CriticalFK.P2024Defs

/-! P2196: what is needed of one node of an entry (`Facts`), and what follows from it for a route through this node: the text of `P2024.LabelOrder`. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2196
open S08 I01 P1153 P1159 P1163 P560 P1696 P1694 P1624 P1294 P1771 P2024

/-- Height of the label r over the target, on the left side of the rim. -/
def high (w : S12.PrimaryNode) (r : ℝ) : ℝ := path w 0 0 - past w r * tot (path w) 0

/-- One node w at the address a of T. `cut`: a child which keeps a label of the left side is cut off by the jump over its height. `many`: there are children
with labels of small height. -/
structure Facts (T : S12.PrimaryInput) (a : S12.Address) (w : S12.PrimaryNode) : Prop where
  total : 0 < tot (path w) 0
  first : ∃ j r, FirstLabel (labels w) j r ∧ past w r * tot (path w) 0 = path w 0 0
  alive : ∀ u, G (path w) u ≠ 0 → 0 < path w u 0
  cut : ∀ k j r u, Kept (T (a ++ [k])) j → labels w j = .inr r → G (path w) u ≠ 0 → |G (path w) u| = nodePerimeter (T (a ++ [k])) → 0 < high w r →
    Crossed (path w) 0 (high w r) u
  many : ∀ ε : ℝ, 0 < ε → ∃ k j r, Kept (T (a ++ [k])) j ∧ labels w j = .inr r ∧ 0 < high w r ∧ high w r < ε

/-- The jumps of a route. -/
theorem route_jump {D : ℝ} {pos : ℕ → Prop} {p : ℕ → ℝ} {ζ : ℝ≥0} {X : S12.SidePath} {τ : ℕ → ℝ≥0} {σ : ℕ → Fin 2} (h : IsRoute D univ pos p ζ X τ σ) (k : ℕ) :
    0 < p k ∧ G X (τ k) = signed (pos k) (p k) ∧ ∀ i, J X i (τ k) = if i = σ k then signed (pos k) (p k) else 0 := by
  have ht := (h.inside k (mem_univ _)).1
  have : (𝓝[<] (τ k)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
  have e := tendsto_nhds_unique (left_tendsto X (τ k)) (h.jump k (mem_univ _))
  have e2 : ∀ i, J X i (τ k) = if i = σ k then signed (pos k) (p k) else 0 := fun i => by
    unfold J MoT.Lev.jump
    rw [left_coord X ht, e, PiLp.sub_apply, PiLp.single_apply]; ring
  refine ⟨h.size k (mem_univ _), ?_, e2⟩
  rw [G_split, e2, e2]
  generalize σ k = s
  fin_cases s <;> simp

/-- **The order of the children.** -/
theorem order_of {T : S12.PrimaryInput} {a : S12.Address} {w : S12.PrimaryNode} (F : Facts T a w) {D : ℝ} {ζ : ℝ≥0} {τ : ℕ → ℝ≥0} {σ : ℕ → Fin 2}
    (h : IsRoute D univ (fun k => nodePositive (T (a ++ [k]))) (fun k => nodePerimeter (T (a ++ [k]))) ζ (path w) τ σ) :
    (∃ j₀ r₀, FirstLabel (labels w) j₀ r₀) ∧ ∀ j₀ r₀, FirstLabel (labels w) j₀ r₀ →
      (∃ k l g h, k ≠ l ∧ KeptLeft T a w (past w r₀) k g ∧ KeptLeft T a w (past w r₀) l h ∧ g < h) ∧
      ∀ k l g h, k ≠ l → KeptLeft T a w (past w r₀) k g → KeptLeft T a w (past w r₀) l h → g < h →
        ¬ nodePositive (T (a ++ [k])) ∧ ¬ nodePositive (T (a ++ [l])) ∧ σ k = 0 ∧ σ l = 0 ∧ τ k < τ l ∧ ∀ r < τ k, path w (τ k) 0 < path w r 0 := by
  obtain ⟨j₁, r₁, f1, f2⟩ := F.first
  refine ⟨⟨j₁, r₁, f1⟩, fun j₀ r₀ h0 => ?_⟩
  obtain rfl := h0.unique f1
  obtain rfl : r₀ = r₁ := Sum.inr.inj (h0.1.symm.trans f1.1)
  have hT := F.total
  -- heights and fractions
  have hh : ∀ r, 0 < high w r ↔ past w r < past w r₀ := fun r => by
    unfold high; rw [← f2, sub_pos]; exact mul_lt_mul_iff_left₀ hT
  have hlt : ∀ r r', past w r < past w r' ↔ high w r' < high w r := fun r r' => by
    unfold high; rw [sub_lt_sub_iff_left]; exact (mul_lt_mul_iff_left₀ hT).symm
  have jp := route_jump h
  have hG : ∀ k, G (path w) (τ k) ≠ 0 ∧ |G (path w) (τ k)| = nodePerimeter (T (a ++ [k])) := fun k => by
    obtain ⟨p1, p2, -⟩ := jp k
    have : |G (path w) (τ k)| = nodePerimeter (T (a ++ [k])) := by
      rw [p2]; unfold signed; split_ifs
      · exact abs_of_pos p1
      · rw [abs_neg]; exact abs_of_pos p1
    exact ⟨abs_pos.1 (this ▸ p1), this⟩
  have cr : ∀ {k j r}, Kept (T (a ++ [k])) j → labels w j = .inr r → 0 < high w r → Crossed (path w) 0 (high w r) (τ k) := fun {k j r} h1 h2 h3 =>
    F.cut k j r _ h1 h2 (hG k).1 (hG k).2 h3
  have shape : ∀ {k j r}, Kept (T (a ++ [k])) j → labels w j = .inr r → 0 < high w r → ¬ nodePositive (T (a ++ [k])) ∧ σ k = 0 := fun {k j r} h1 h2 h3 => by
    have c := cr h1 h2 h3
    obtain ⟨p1, p2, p3⟩ := jp k
    constructor
    · intro hc
      have := c.neg
      rw [p2] at this; unfold signed at this
      rw [ite_eq_left hc] at this; linarith
    · by_contra hc
      have := c.side
      rw [p3 0, ite_eq_right fun h => hc h.symm] at this
      exact this rfl
  constructor
  · obtain ⟨k, j, r, k1, k2, k3, -⟩ := F.many 1 one_pos
    have c := cr k1 k2 k3
    obtain ⟨l, i, s, l1, l2, l3, l4⟩ := F.many _ (F.alive _ (hG k).1)
    have c' := cr l1 l2 l3
    refine ⟨k, l, past w r, past w s, fun e => ?_, ⟨j, r, k1, k2, rfl, (hh r).1 k3⟩, ⟨i, s, l1, l2, rfl, (hh s).1 l3⟩, (hlt _ _).2 (l4.trans c.below)⟩
    subst e
    exact absurd c'.below (not_lt.2 l4.le)
  · rintro k l _ _ hkl ⟨j, r, k1, k2, rfl, k3⟩ ⟨i, s, l1, l2, rfl, l3⟩ hgh
    have k3 := (hh r).2 k3
    have l3 := (hh s).2 l3
    have c := cr k1 k2 k3
    have c' := cr l1 l2 l3
    have hd := (hlt _ _).1 hgh
    obtain ⟨s1, s2⟩ := shape k1 k2 k3
    obtain ⟨s3, s4⟩ := shape l1 l2 l3
    refine ⟨s1, s3, s2, s4, lt_of_le_of_ne (not_lt.1 fun hc => ?_) fun e => hkl ?_, fun u hu => c.below.trans (c.above u hu)⟩
    · exact absurd (c.above _ hc) (not_lt.2 (c'.below.trans hd).le)
    · exact h.distinct (mem_univ _) (mem_univ _) (by rw [← (hG k).2, ← (hG l).2, e])

end CriticalFK.P2196
