import CriticalFK.P1997Cutoff
import CriticalFK.P1997Form
import CriticalFK.P1997Node
import CriticalFK.P1771
import CriticalFK.P2066Side

/-! P1997: which labels leave a caller at a birth. `Sane` collects known facts about the tree of one input; `cut_at`: a child which goes on with the list of its parent holds exactly labels which are cut off at
its birth. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1997
open I01 P1153 P1374 P2036 P1771
open P598 (sideOf BornAt offset remains nodeAt kid)
open P594 (perimOf)
open P560 (Present Inherits labelAt LabelFine)

/-- Known facts about the tree of an input. -/
structure Sane (v : SurfaceInput) : Prop where
  facts : P2066.Facts v
  proper : P1694.Proper v.1
  known : ∀ a n, Present v.1 a n → (∀ i < n, ¬ Present v.1 a i) → ∃ z : ℤ, labelAt v.1 a n * perimOf (v.1 a) - (P560.sourceOf (v.1 a) * perimOf (v.1 a) + P560.leftOf (v.1 a)) = z * perimOf (v.1 a)
  level : ∀ a, Level (seen (v.1 a))
  cut : ∀ a k, Cutoff (seen (v.1 a), seen (v.1 (P873.child a k)))
  stop : ∀ a (s : ℝ≥0), life (nd v a) ≤ s → path (nd v a) s = 0
  form : ∀ a, (nd v a).2.2.2.2.2.2.2 = ordered (labelAt v.1 a)
  apart : ∀ a b, a ≠ b → perimOf (v.1 a) = perimOf (v.1 b) → (a = [] ∧ b = [0]) ∨ (a = [0] ∧ b = [])
  le_one : ∀ a j, labelAt v.1 a j ≤ 1
  full : ∀ a, P560.sourceOf (v.1 a) ≠ 0 → ∀ j, Present v.1 a j

variable {v : SurfaceInput}

theorem label_eq (a : S12.Address) (j : ℕ) (F : P2066.Facts v) : labelOf (nd v a) j = labelAt v.1 a j := by
  unfold P560.labelAt; rw [F.tree.node a]; rfl

theorem source_eq (a : S12.Address) (F : P2066.Facts v) : P598.sourceOf (nd v a) = P560.sourceOf (v.1 a) := by rw [F.tree.node a]; rfl

/-- Place of a label counted from the target. -/
def spotOf (v : SurfaceInput) (a : S12.Address) (j : ℕ) : ℝ := Int.fract (labelAt v.1 a j - P560.sourceOf (v.1 a)) * perimOf (v.1 a) - path (nd v a) 0 0

theorem left_same (X : S12.SidePath) (σ : Fin 2) {τ : ℝ≥0} (h : 0 < τ) : Function.leftLim (fun s => X s) τ σ = Function.leftLim (P1311.cd X σ) τ := by
  have : (𝓝[<] τ).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, h⟩
  exact tendsto_nhds_unique (coord_left X σ τ) (P1311.cd_left X σ τ)

namespace Sane
variable (S : Sane v)
include S

theorem offset_some {a : S12.Address} {j : ℕ} (h : Present v.1 a j) : offset (nd v a) j = some (spotOf v a j) := by
  unfold offset
  have h1 : (nd v a).2.2.2.2.2.2.2.1 j = .inr (labelAt v.1 a j) := by rw [S.form a]; rfl
  rw [h1]
  dsimp only
  rw [ite_eq_left (show labelAt v.1 a j < 1 from h), source_eq a S.facts, S.facts.perim]
  rfl

theorem offset_none {a : S12.Address} {j : ℕ} (h : ¬ Present v.1 a j) : offset (nd v a) j = none := by
  unfold offset
  have h1 : (nd v a).2.2.2.2.2.2.2.1 j = .inr (labelAt v.1 a j) := by rw [S.form a]; rfl
  rw [h1]
  dsimp only
  rw [ite_eq_right (show ¬ labelAt v.1 a j < 1 from h)]

theorem remains_iff' {a : S12.Address} {j : ℕ} {s : ℝ≥0} : (remains (nd v a) s j).isSome ↔ Present v.1 a j ∧ ∀ u ≤ s, - path (nd v a) u 0 < spotOf v a j ∧ spotOf v a j < path (nd v a) u 1 := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨h1, h2⟩ := remains_iff.1 hz
    have hp : Present v.1 a j := by by_contra hc; rw [S.offset_none hc] at h1; cases h1
    rw [S.offset_some hp] at h1; cases h1
    exact ⟨hp, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨_, remains_iff.2 ⟨S.offset_some h1, h2⟩⟩

theorem remains_eq {a : S12.Address} {j : ℕ} {s : ℝ≥0} (h : (remains (nd v a) s j).isSome) : remains (nd v a) s j = some (spotOf v a j) := by
  obtain ⟨h1, h2⟩ := S.remains_iff'.1 h
  exact remains_iff.2 ⟨S.offset_some h1, h2⟩

theorem side_nonneg (a : S12.Address) (s : ℝ≥0) (i : Fin 2) : 0 ≤ path (nd v a) s i := by
  rcases lt_or_ge (s : ℝ≥0∞) (life (nd v a)) with h | h
  · exact (S.proper.alive a _ (S.facts.tree.node a) s h i).1.le
  · rw [S.stop a s h]; exact le_rfl

theorem perim_pos (a : S12.Address) (k : ℕ) : 0 < perimOf (v.1 (P873.child a k)) := by
  obtain ⟨τ, h1, h2⟩ := S.facts.tree.kid a k
  rw [h2]; exact abs_pos.2 h1

/-- **Labels of a child.** -/
theorem cut_at {a : S12.Address} {k j : ℕ} (hs : P560.sourceOf (v.1 (P873.child a k)) = 0) (hj : Present v.1 (P873.child a k) j) :
    ∃ τ : ℝ≥0, G (path (nd v a)) τ ≠ 0 ∧ perimOf (v.1 (P873.child a k)) = |G (path (nd v a)) τ| ∧ Present v.1 a j ∧
      (∀ s < τ, - path (nd v a) s 0 < spotOf v a j ∧ spotOf v a j < path (nd v a) s 1) ∧ ¬ (- path (nd v a) τ 0 < spotOf v a j ∧ spotOf v a j < path (nd v a) τ 1) ∧
      spotOf v a j ≠ 0 ∧ (spotOf v a j < 0 ↔ path (nd v a) τ 0 ≠ Function.leftLim (fun s => path (nd v a) s) τ 0) := by
  have F := S.facts
  set X := path (nd v a) with hX
  have hp := S.perim_pos a k
  have hpa : Present v.1 a j := F.tree.labels.up a k j (show Inherits v.1 (P873.child a k) from ⟨by rw [F.tree.node]; rfl, hs⟩) hj
  -- the general part
  have key : ∀ σ σ' : Fin 2, (σ = 0 ∧ σ' = 1 ∨ σ = 1 ∧ σ' = 0) → ∀ D : ℝ, 0 ≤ D → Drop σ D (perimOf (v.1 (P873.child a k))) X → ∃ τ : ℝ≥0, 0 < τ ∧ X τ σ < D ∧ (∀ s < τ, D < X s σ) ∧
      G X τ ≠ 0 ∧ perimOf (v.1 (P873.child a k)) = |G X τ| ∧ X τ σ ≠ Function.leftLim (fun s => X s) τ σ ∧ X τ σ' = Function.leftLim (fun s => X s) τ σ' := by
    intro σ σ' hσ D hD hd
    obtain ⟨τ, h1, h2, h3, h4⟩ := hd.at hD (T := (life (nd v a)).toNNReal) fun s hs => by
      rw [hX, S.stop a s (by rw [← ENNReal.coe_toNNReal (F.tree.top a)]; exact_mod_cast hs)]; rfl
    have : (𝓝[<] τ).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, h1⟩
    have l' : 0 ≤ Function.leftLim (fun s => X s) τ σ' := ge_of_tendsto (coord_left X σ' τ) (.of_forall fun s => S.side_nonneg a s σ')
    have hG : G X τ = (X τ σ - Function.leftLim (fun s => X s) τ σ) + (X τ σ' - Function.leftLim (fun s => X s) τ σ') := by
      rw [P2066.G_sum X h1]
      unfold jmp
      rw [← left_same X 0 h1, ← left_same X 1 h1]
      rcases hσ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact add_comm _ _
    have hlife : (τ : ℝ≥0∞) < life (nd v a) := by
      by_contra hc
      have h0 := S.stop a τ (not_lt.1 hc)
      refine hc (F.tree.last a τ fun h => ?_)
      have e : X τ σ' = 0 := by rw [hX, h0]; rfl
      rw [hG, e] at h
      linarith
    have hj' : X τ σ' = Function.leftLim (fun s => X s) τ σ' := by
      have hne : X τ σ - Function.leftLim (fun s => X s) τ σ ≠ 0 := by linarith
      have h5 := F.one a τ hlife
      unfold jmp at h5
      rw [← left_same (path (nd v a)) 0 h1, ← left_same (path (nd v a)) 1 h1] at h5
      rcases hσ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h5 with h5 | h5
      · exact absurd h5 hne
      · exact sub_eq_zero.1 h5
      · exact sub_eq_zero.1 h5
      · exact absurd h5 hne
    rw [hj', sub_self, add_zero] at hG
    exact ⟨τ, h1, h2, h3, by rw [hG]; linarith, by rw [hG, abs_of_nonpos (by linarith)]; linarith, by linarith, hj'⟩
  have hsum : X 0 0 + X 0 1 = perimOf (v.1 a) := by rw [F.tree.node a]; rfl
  have e1 : ∀ b i, (seen (v.1 b)).1.2.2.2.2 i = labelAt v.1 b i := fun b i => by rw [← label_eq b i F, F.tree.node b]; rfl
  have e2 : ∀ b, (seen (v.1 b)).1.2.1 = P560.sourceOf (v.1 b) := fun b => by rw [F.tree.node b]; rfl
  have e3 : (seen (v.1 a)).2 = X := by rw [F.tree.node a]; rfl
  have e4 : (seen (v.1 (P873.child a k))).1.2.2.2.1 = perimOf (v.1 (P873.child a k)) := by rw [F.tree.node (P873.child a k)]; rfl
  have hc := S.cut a k (by rw [F.tree.node (P873.child a k)]; rfl) ((e2 _).trans hs) j (by rw [e1]; exact hj)
  dsimp only at hc
  rw [e1, e2, e3, e4, hsum] at hc
  rcases hc with ⟨c1, c2⟩ | ⟨c1, c2⟩
  · have hz : spotOf v a j < 0 := sub_neg.2 c1
    have e : X 0 0 - Int.fract (labelAt v.1 a j - P560.sourceOf (v.1 a)) * perimOf (v.1 a) = - spotOf v a j := by unfold spotOf; ring
    rw [e] at c2
    obtain ⟨τ, q0, q1, q2, q3, q4, q5, q6⟩ := key 0 1 (.inl ⟨rfl, rfl⟩) _ (by linarith) c2
    exact ⟨τ, q3, q4, hpa, fun s hs => ⟨by linarith [q2 s hs], hz.trans_le (S.side_nonneg a s 1)⟩, fun h => by linarith [h.1], hz.ne, fun _ => q5, fun _ => hz⟩
  · have hz : 0 < spotOf v a j := sub_pos.2 c1
    change Drop 1 (spotOf v a j) _ _ at c2
    obtain ⟨τ, q0, q1, q2, q3, q4, q5, q6⟩ := key 1 0 (.inr ⟨rfl, rfl⟩) _ hz.le c2
    exact ⟨τ, q3, q4, hpa, fun s hs => ⟨by linarith [S.side_nonneg a s 0], q2 s hs⟩, fun h => by linarith [h.2], hz.ne', fun h => absurd h (not_lt.2 hz.le), fun h => absurd q6 h⟩

/-- The target lies at 0. -/
theorem aim_zero {a : S12.Address} (hl : 0 < life (nd v a)) : spotOf v a (P1694.aim v.1 a) = 0 := by
  obtain ⟨h1, h2, -⟩ := P1694.aim_spec S.facts.tree.labels a
  obtain ⟨z, hz⟩ := S.known a _ h1 h2
  have hsum : path (nd v a) 0 0 + path (nd v a) 0 1 = perimOf (v.1 a) := by rw [S.facts.tree.node a]; rfl
  have hleft : P560.leftOf (v.1 a) = path (nd v a) 0 0 := by rw [S.facts.tree.node a]; rfl
  have a0 := (S.proper.alive a _ (S.facts.tree.node a) 0 (by exact_mod_cast hl) 0).1
  have a1 := (S.proper.alive a _ (S.facts.tree.node a) 0 (by exact_mod_cast hl) 1).1
  have hP : 0 < perimOf (v.1 a) := by rw [← hsum]; exact add_pos a0 a1
  have e : labelAt v.1 a (P1694.aim v.1 a) - P560.sourceOf (v.1 a) = path (nd v a) 0 0 / perimOf (v.1 a) + z := by
    rw [hleft] at hz; field_simp; linarith
  unfold spotOf
  rw [e, Int.fract_add_intCast, Int.fract_eq_self.2 ⟨by positivity, (div_lt_one hP).2 (by linarith)⟩, div_mul_cancel₀ _ hP.ne', sub_self]

theorem aim_stays {a : S12.Address} {s : ℝ≥0} (hs : (s : ℝ≥0∞) < life (nd v a)) : (remains (nd v a) s (P1694.aim v.1 a)).isSome := by
  refine S.remains_iff'.2 ⟨(P1694.aim_spec S.facts.tree.labels a).1, fun u hu => ?_⟩
  have h := fun i => (S.proper.alive a _ (S.facts.tree.node a) u (lt_of_le_of_lt (by exact_mod_cast hu) hs) i).1
  rw [S.aim_zero (zero_le.trans_lt hs)]
  exact ⟨neg_lt_zero.2 (h 0), h 1⟩

/-- **A label is on the rim at time s** if its child is still to come. -/
theorem stays_iff {a : S12.Address} {s : ℝ≥0} (hs : (s : ℝ≥0∞) < life (nd v a)) (j : ℕ) : (remains (nd v a) s j).isSome ↔
    Present v.1 a j ∧ ∀ k τ, Inherits v.1 (P873.child a k) → Present v.1 (P873.child a k) j → G (path (nd v a)) τ ≠ 0 → perimOf (v.1 (P873.child a k)) = |G (path (nd v a)) τ| → s < τ := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := S.remains_iff'.1 h
    refine ⟨h1, fun k τ k1 k2 k3 k4 => ?_⟩
    obtain ⟨τ', q1, q2, -, -, q3, -⟩ := S.cut_at k1.2 k2
    obtain rfl := S.facts.tree.ties a τ τ' k3 (k4.symm.trans q2)
    by_contra hc
    exact q3 (h2 _ (not_lt.1 hc))
  · rintro ⟨h1, h2⟩
    rcases eq_or_ne j (P1694.aim v.1 a) with rfl | hne
    · exact S.aim_stays hs
    obtain ⟨k, ⟨k1, k2⟩, -⟩ := (P1694.aim_spec S.facts.tree.labels a).2.2.2 j hne h1
    obtain ⟨τ, q1, q2, -, q3, -⟩ := S.cut_at k1.2 k2
    exact S.remains_iff'.2 ⟨h1, fun u hu => q3 u (hu.trans_lt (h2 k τ k1 k2 q1 q2))⟩

end Sane
end CriticalFK.P1997
