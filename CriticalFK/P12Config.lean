import CriticalFK.P12Pointed
import CriticalFK.P12Bottleneck

noncomputable section
set_option autoImplicit false
open Set Filter Topology

namespace CriticalFK.P12
variable {α : Type*} [MetricSpace α]

abbrev Pos (W : Weight α) := {a : α // 0 < W.w a}

structure Config (W : Weight α) where
  mult : Pos W → ℕ
  finite : ∀ ε : ℝ, 0 < ε → {a | ε < W.w a.val ∧ mult a ≠ 0}.Finite

namespace Config
variable {W : Weight α}

@[ext] lemma ext {m n : Config W} (h : m.mult = n.mult) : m = n := by
  cases m
  cases n
  congr

instance : MetricSpace (Config W) where
  dist m n := bdist (fun a : Pos W => W.w a.val) m.mult n.mult
  dist_self m := bdist_self _ _
  dist_comm m n := bdist_comm _ _ _
  dist_triangle m n p := bdist_triangle (fun a b => W.lip a.val b.val) _ _ _
    (div_nonneg W.bound_nonneg (by norm_num)) (fun a => div_le_div_of_nonneg_right
      (W.le_bound a.val) (by norm_num))
  eq_of_dist_eq_zero {m n} h := ext (bdist_separates (fun a => a.property)
    (fun a b => W.lip a.val b.val) m.finite n.finite
    (div_nonneg W.bound_nonneg (by norm_num)) (fun a => div_le_div_of_nonneg_right
      (W.le_bound a.val) (by norm_num)) h)

instance : Inhabited (Config W) := ⟨⟨fun _ => 0, fun _ _ => by simp⟩⟩

instance occurrenceCountable (m : Config W) : Countable (Occ m.mult) := by
  let S : Set (Pos W) := {a | m.mult a ≠ 0}
  have hs : S.Countable := by
    apply (Set.countable_iUnion (fun n : ℕ =>
      (m.finite (1 / ((n : ℝ) + 1)) (by positivity)).countable)).mono
    intro a ha
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt a.property
    exact Set.mem_iUnion.mpr ⟨n, hn, ha⟩
  letI : Countable S := hs.to_subtype
  let f : Occ m.mult → S × ℕ := fun i =>
    (⟨i.val.1, Nat.ne_zero_of_lt i.property⟩, i.val.2)
  apply Function.Injective.countable (f := f)
  intro i j h
  exact Subtype.ext (Prod.ext (congrArg (fun p : S × ℕ => p.1.val) h) (congrArg (fun p : S × ℕ => p.2) h))

lemma finite_occurrences (m : Config W) (ε : ℝ) (hε : 0 < ε) :
    {i : Occ m.mult | ε < W.w i.val.1.val}.Finite := by
  let S : Set (Pos W) := {a | ε < W.w a.val ∧ m.mult a ≠ 0}
  let T : Set (Occ m.mult) := {i | ε < W.w i.val.1.val}
  letI : Finite S := (m.finite ε hε).to_subtype
  let f : T → (a : S) × Fin (m.mult a.val) := fun i =>
    ⟨⟨i.val.val.1, i.property, Nat.ne_zero_of_lt i.val.property⟩, ⟨i.val.val.2, i.val.property⟩⟩
  apply Set.finite_coe_iff.mp
  apply Finite.of_injective f
  intro i j h
  exact Subtype.ext (Subtype.ext (Prod.ext
    (congrArg (fun a => a.1.val) h) (congrArg (fun a => a.2.val) h)))

lemma dist_le {m n : Config W} {ε : ℝ} (hε : 0 ≤ ε)
    (h : Matches (fun a : Pos W => W.w a.val) ε m.mult n.mult) : dist m n ≤ ε :=
  bdist_le hε h

lemma match_of_dist_lt {m n : Config W} {ε : ℝ} (h : dist m n < ε) :
    Matches (fun a : Pos W => W.w a.val) ε m.mult n.mult := by
  obtain ⟨δ, _, hδε, hδ⟩ := bdist_exists_lt
    (div_nonneg W.bound_nonneg (by norm_num))
    (fun a : Pos W => div_le_div_of_nonneg_right (W.le_bound a.val) (by norm_num)) h
  exact matches_mono hδ hδε.le

end Config
end CriticalFK.P12
