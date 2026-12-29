import CriticalFK.P1997Sane

/-! P1997: a tree is tidy (`TidyAe`): the facts of `Sane` give the clauses of `Tidy`, and they hold at almost every sample. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1997
open I01 P1153 P1374 P2036 P1771
open P598 (sideOf BornAt offset remains nodeAt kid)
open P594 (perimOf)
open P560 (Present Inherits labelAt LabelFine)

variable {v : SurfaceInput}

namespace Sane
variable (S : Sane v)
include S

theorem node_eq {a : S12.Address} {p : S12.PrimaryNode} (h : nodeAt v a = some p) : p = nd v a := Option.some.inj (h.symm.trans (S.facts.node_at a))

theorem label_nonneg (a : S12.Address) (j : ℕ) : 0 ≤ labelAt v.1 a j := by
  by_cases h : Present v.1 a j
  · exact (S.facts.tree.labels.pos a j h).le
  · exact zero_le_one.trans (not_lt.1 h)

theorem perim_anti (a : S12.Address) : StrictAnti fun k => perimOf (v.1 (P873.child a k)) := strictAnti_nat_of_succ_lt (S.facts.tree.anti a)

theorem kid_inj {a a' : S12.Address} {k k' : ℕ} (h : perimOf (v.1 (P873.child a k)) = perimOf (v.1 (P873.child a' k'))) : P873.child a k = P873.child a' k' := by
  by_contra hne
  have h2 : ∀ a k, P873.child a k ≠ [] := fun a k h => by unfold P873.child at h; split_ifs at h; simp at h
  rcases S.apart _ _ hne h with ⟨h3, -⟩ | ⟨-, h3⟩
  exacts [h2 _ _ h3, h2 _ _ h3]

/-- Child i is born at some time. -/
theorem born (a : S12.Address) (i : ℕ) : ∃ k τ, BornAt v a i k τ := by
  obtain ⟨τ, h1, h2⟩ := S.facts.tree.kid a i
  obtain ⟨k, hk⟩ := S.facts.born_of h1 h2
  exact ⟨k, τ, hk⟩

theorem born_life {a : S12.Address} {i : ℕ} {k : Fin 2} {τ : ℝ≥0} (h : BornAt v a i k τ) : (τ : ℝ≥0∞) < life (nd v a) := by
  obtain ⟨p, _, h1, _, _, _, h2, _⟩ := h
  rw [S.node_eq h1] at h2; exact h2

/-- Later children: the time of the birth decides. -/
theorem born_time {a : S12.Address} {i : ℕ} {k : Fin 2} {τ σ : ℝ≥0} (h : BornAt v a i k τ) (h1 : G (path (nd v a)) σ ≠ 0) (h2 : perimOf (v.1 (P873.child a i)) = |G (path (nd v a)) σ|) : σ = τ :=
  S.facts.tree.ties a σ τ h1 (h2.symm.trans (S.facts.jump_of h).2)

/-- **Ranks of children in an ordered family of children.** -/
theorem rank_nth {a : S12.Address} {A : ℕ → Prop} (hA : {k | A k}.Infinite) (r : ℕ) : P1996.HasRank v {d | ∃ k, A k ∧ d = kid a k} (kid a (Nat.nth A r)) r := by
  refine ⟨⟨_, Nat.nth_mem_of_infinite hA r, rfl⟩, _, S.facts.node_at _, ?_⟩
  have e : {π : ℝ | ∃ d' ∈ {d | ∃ k, A k ∧ d = kid a k}, ∃ q, nodeAt v d' = some q ∧ P598.perimOf q = π ∧ P598.perimOf (nd v (kid a (Nat.nth A r))) < π} =
      (fun i => perimOf (v.1 (P873.child a (Nat.nth A i)))) '' (Finset.range r : Set ℕ) := by
    ext π
    simp only [mem_ofPred_eq, mem_image, Finset.coe_range, mem_Iio]
    constructor
    · rintro ⟨_, ⟨k, hk, rfl⟩, q, h1, rfl, h2⟩
      rw [S.node_eq h1, S.facts.perim, S.facts.perim, P2066.kid_child, P2066.kid_child] at h2
      have h3 : k < Nat.nth A r := (S.perim_anti a).lt_iff_gt.1 h2
      refine ⟨Nat.count A k, ?_, by rw [Nat.nth_count hk, S.node_eq h1, S.facts.perim, P2066.kid_child]⟩
      rw [← Nat.nth_count hk] at h3
      exact (Nat.nth_strictMono hA).lt_iff_lt.1 h3
    · rintro ⟨i, hi, rfl⟩
      refine ⟨_, ⟨_, Nat.nth_mem_of_infinite hA i, rfl⟩, _, S.facts.node_at _, by rw [S.facts.perim, P2066.kid_child], ?_⟩
      rw [S.facts.perim, P2066.kid_child]
      exact S.perim_anti a (Nat.nth_strictMono hA hi)
  rw [e, InjOn.encard_image, Set.encard_coe_eq_coe_finsetCard, Finset.card_range]
  exact ((S.perim_anti a).injective.comp (Nat.nth_injective hA)).injOn

theorem tidy : Tidy v where
  form a p h := by
    obtain rfl := S.node_eq h
    have e : labelOf (nd v a) = labelAt v.1 a := funext fun j => label_eq a j S.facts
    rw [e]
    exact ⟨S.form a, fun j => ⟨S.label_nonneg a j, S.le_one a j⟩⟩
  born a i c _ := S.born a i
  apart a a' i i' c c' h h' hp := by
    obtain rfl := S.node_eq h
    obtain rfl := S.node_eq h'
    rw [S.facts.perim, S.facts.perim, P2066.kid_child, P2066.kid_child] at hp
    rw [P2066.kid_child, P2066.kid_child]
    exact S.kid_inj hp
  ranked a p _ r u := by
    have h := S.rank_nth (a := a) (A := fun _ => True) (by simpa using infinite_univ) r
    rw [Nat.nth_true] at h
    convert h using 1
    ext d
    constructor
    · rintro ⟨i, k, τ, rfl, -, -⟩; exact ⟨i, trivial, rfl⟩
    · rintro ⟨i, -, rfl⟩
      obtain ⟨k, τ, hk⟩ := S.born a i
      exact ⟨i, k, τ, rfl, hk, by obtain ⟨_, _, _, _, _, h, _⟩ := hk; exact h⟩
  own a p h hs j := by
    obtain rfl := S.node_eq h
    rw [source_eq a S.facts] at hs
    have hl : 0 < life (nd v a) := by
      obtain ⟨k, τ, hk⟩ := S.born a 0
      exact zero_le.trans_lt (S.born_life hk)
    refine (S.stays_iff (by exact_mod_cast hl) j).2 ⟨S.full a hs j, fun k τ _ _ h1 _ => pos_iff_ne_zero.2 fun e => h1 (by rw [e, G_zero])⟩
  passes a i k τ p c hp hc hb h0 j := by
    obtain rfl := S.node_eq hp
    obtain rfl := S.node_eq hc
    rw [label_eq _ j S.facts, P2066.kid_child]
    rw [source_eq _ S.facts, P2066.kid_child] at h0
    have hl := S.born_life hb
    obtain ⟨g1, g2⟩ := S.facts.jump_of hb
    constructor
    · intro hj
      obtain ⟨τ', q1, q2, q3, q4, q5, -⟩ := S.cut_at h0 hj
      obtain rfl := S.born_time hb q1 q2
      exact ⟨fun u hu => S.remains_iff'.2 ⟨q3, fun w hw => q4 w (hw.trans_lt hu)⟩, fun h => q5 ((S.remains_iff'.1 h).2 _ le_rfl)⟩
    · rintro ⟨h1, h2⟩
      have hτ : 0 < τ := by obtain ⟨_, _, _, _, _, h, _⟩ := hb; exact h
      have hpr := (S.remains_iff'.1 (h1 0 hτ)).1
      have hne : j ≠ P1694.aim v.1 a := by rintro rfl; exact h2 (S.aim_stays hl)
      obtain ⟨k', ⟨k1, k2⟩, -⟩ := (P1694.aim_spec S.facts.tree.labels a).2.2.2 j hne hpr
      obtain ⟨τ', q1, q2, -, q4, q5, -⟩ := S.cut_at k1.2 k2
      have e : τ' = τ := by
        rcases lt_trichotomy τ' τ with h | h | h
        · exact absurd ((S.remains_iff'.1 (h1 τ' h)).2 _ le_rfl) q5
        · exact h
        · exact absurd (S.remains_iff'.2 ⟨hpr, fun u hu => q4 u (hu.trans_lt h)⟩) h2
      subst e
      have : k' = i := (S.perim_anti a).injective (q2.trans g2.symm)
      rw [← this]; exact k2

end Sane

/-- **The facts hold at almost every sample.** -/
theorem sane_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) {κ : SurfaceKind} {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} (hx : IsSurface κ x) :
    ∀ᵐ ω ∂x.primary.law, Sane (surfaceInput x ω) := by
  have hp := P599.marked_of_surface κ x hx
  filter_upwards [P1860.fit_ae h1 h3 hx, known_ae h1 h3 hp, cutoff_ae h1 h3 hp] with ω a1 a2 a3
  have T : P1697.Typ x.primary ω := a1.1.sam.typ
  have F := P2066.facts_of a1.1
  exact ⟨F, a2.1.proper, a2.1.aim, a2.2, a3, fun a => a1.1.sam.tree.stop a _ (F.tree.node a), fun a => form_of T F.tree.labels (F.tree.node a), a1.1.apart, label_le T, P1694.full_of T⟩

end CriticalFK.P1997
