import CriticalFK.P1624Plan
import CriticalFK.P1786Rules

/-! P1771: the function G of the names of a node: the place of the first label on the rim, counted from the source, splits the perimeter.
It does not see the renumbering of the labels in `normalTree`. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1771
open I01 P1624 P1294 P1786 P701

/-- Left and right part of a rim of length 1, when the target lies d after the source. -/
def frameVec (d : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Int.fract d, 1 - Int.fract d]

/-- **The function of the names.** -/
def split (v : S12.PrimaryNode) : EuclideanSpace ℝ (Fin 2) :=
  if h : ∃ r k, FirstLabel v.2.2.2.2.2.2.2.1 k r then frameVec (h.choose - v.2.2.2.1) else 0

theorem split_eq {v : S12.PrimaryNode} {k r} (h : FirstLabel v.2.2.2.2.2.2.2.1 k r) : split v = frameVec (r - v.2.2.2.1) := by
  have h' : ∃ r k, FirstLabel v.2.2.2.2.2.2.2.1 k r := ⟨r, k, h⟩
  unfold split
  rw [dite_eq_left h']
  obtain ⟨k', hk'⟩ := h'.choose_spec
  obtain rfl := h.unique hk'
  rw [Sum.inr.inj (h.1.symm.trans hk'.1)]

/-- What has to be known of the tree T of an entry with the mode e, before the labels are numbered inside of the entry. -/
structure EntryOK (e : EntryMode) (T : S12.PrimaryInput) : Prop where
  route : ∀ a v, T a = .inr v → ∃ ζ τ σ, v.2.2.2.2.1 = (ζ : ℝ≥0) ∧
    IsRoute 1 univ (fun k => nodePositive (T (a ++ [k]))) (fun k => nodePerimeter (T (a ++ [k]))) ζ (nodePath (.inr v)) τ σ
  first : ∀ a v, T a = .inr v → ∃ k r, FirstLabel v.2.2.2.2.2.2.2.1 k r ∧
    nodePath (.inr v) 0 = nodePerimeter (.inr v) • frameVec (r - v.2.2.2.1)
  keep : e.1 = false → ∀ a v, T a = .inr v → (∀ i ≤ a.length, nodeSource (T (a.take i)) = 0) →
    ∀ j r, v.2.2.2.2.2.2.2.1 j = .inr r → 0 < r → r < 1 → onRim (e.2.2.1 j) = true

theorem normal_positive (e : EntryMode) (T : S12.PrimaryInput) (a) : nodePositive (normalTree e T a) = nodePositive (T a) := by
  unfold normalTree
  cases T a with
  | inl u => rfl
  | inr v => dsimp only; split_ifs <;> rfl

theorem normal_perimeter (e : EntryMode) (T : S12.PrimaryInput) (a) : nodePerimeter (normalTree e T a) = nodePerimeter (T a) := by
  unfold normalTree
  cases T a with
  | inl u => rfl
  | inr v => dsimp only; split_ifs <;> rfl

/-- **All nodes of the numbered tree.** -/
theorem EntryOK.normal {e T} (h : EntryOK e T) {a v} (hv : normalTree e T a = .inr v) : ∃ ζ τ σ, v.2.2.2.2.1 = (ζ : ℝ≥0) ∧
    IsRoute 1 univ (fun k => nodePositive (normalTree e T (a ++ [k]))) (fun k => nodePerimeter (normalTree e T (a ++ [k]))) ζ (nodePath (.inr v)) τ σ ∧
    nodePath (.inr v) 0 = nodePerimeter (.inr v) • split (nodeNames v) := by
  simp only [normal_positive, normal_perimeter]
  cases hT : T a with
  | inl u => unfold normalTree at hv; rw [hT] at hv; cases hv
  | inr w =>
    obtain ⟨ζ, τ, σ, h1, h2⟩ := h.route a w hT
    obtain ⟨k, r, h3, h4⟩ := h.first a w hT
    unfold normalTree at hv
    rw [hT] at hv
    dsimp only at hv
    split_ifs at hv with hc
    · obtain rfl := Sum.inr.inj hv
      refine ⟨ζ, τ, σ, h1, h2, h4.trans ?_⟩
      have hs : Covers (transmitted e.2.2.1) w.2.2.2.2.2.2.2.1 := fun j ρ hj h0 h1 =>
        ⟨_, (P599.transmitted_eq_some e.2.2.1 _ j).2 ⟨h.keep hc.1 a w hT hc.2 j ρ hj h0 h1, rfl⟩⟩
      obtain ⟨k', hk'⟩ := hs k r h3.1 h3.2.1 h3.2.2.1
      have h5 : FirstLabel (nodeNames (relabelNode (transmitted e.2.2.1) w)).2.2.2.2.2.2.2.1 k' r :=
        (firstLabel_relabel (transmitted_increasing _) hs).2 ⟨k, hk', h3⟩
      rw [split_eq h5]; rfl
    · obtain rfl := Sum.inr.inj hv
      refine ⟨ζ, τ, σ, h1, h2, h4.trans ?_⟩
      have h5 : FirstLabel (nodeNames w).2.2.2.2.2.2.2.1 k r := h3
      rw [split_eq h5]; rfl

end CriticalFK.P1771
