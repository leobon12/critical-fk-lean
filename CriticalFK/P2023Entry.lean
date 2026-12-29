import CriticalFK.P966Actual
import CriticalFK.P2023Late
import CriticalFK.P2023Side

/-! P2023: the trees of all entries of a cut along a run are lawful: labels tie each node to its children, and the unit areas are even below the root. -/
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2023
open S08 I01 P1153 P1159 P1163 P560 P1696 P1694 P1624 P1294 P1771
open P1691 (Slim slim side)

def sl (T : S12.PrimaryInput) (a : S12.Address) : Slim := slim (T a)

structure Lawful (T : S12.PrimaryInput) : Prop where
  ties : ∀ a v, T a = .inr v → Ties (sl T a) fun k => sl T (a ++ [k])
  kid : ∀ a v, T a = .inr v → ∃ k, goes (sl T (a ++ [k])) ∧ ∃ j, here (sl T (a ++ [k])) j
  even : ∀ a v, a ≠ [] → T a = .inr v → Even cdfA (sl T a) fun k => sl T (a ++ [k])
  area : ∀ a, a ≠ [] → goes (sl T a) → 0 < (ar (sl T a)).toReal

/-! ### Nodes of the limit tree -/

section
variable {t : S12.PrimaryInput} {a : S12.Address}

theorem pl_eq (j : ℕ) : pl (slim (t a)) j = labelAt t a j := by unfold pl labelAt slim; cases t a <;> rfl
theorem here_iff (j : ℕ) : here (slim (t a)) j ↔ Present t a j := by unfold here Present; rw [pl_eq]
theorem goes_iff : goes (slim (t a)) ↔ Inherits t a := by
  unfold goes Inherits sourceOf slim
  cases t a <;> simp [P1691.noNode, P1691.slimNode]
theorem pr_eq (q : Unit ⊕ S12.PrimaryNode) : pr (slim q) = nodePerimeter q := by
  cases q with
  | inl u =>
    have h : ∀ i, stepWordPath 0 [] 0 i = 0 := fun i => by rw [P966.stepWordPath_nil]; fin_cases i <;> rfl
    change (0 : ℝ) = stepWordPath 0 [] 0 0 + stepWordPath 0 [] 0 1
    rw [h, h, add_zero]
  | inr v => rfl

theorem goes_right {q : Unit ⊕ S12.PrimaryNode} (h : goes (slim q)) : ∃ v, q = .inr v := by
  cases q with
  | inl u => exact absurd h.1 (by simp [slim, P1691.noNode])
  | inr v => exact ⟨v, rfl⟩

/-- What is known of a node and its children. -/
structure NodeLaw (A : Slim) (C : ℕ → Slim) : Prop where
  ties : Ties A C
  kid : ∃ k, goes (C k) ∧ ∃ j, here (C k) j
  even : Even cdfA A C
  area : 0 < (ar A).toReal

theorem lim_law (hL : LabelFine t) (hR : ∀ s, Rich (side t s)) (a : S12.Address) : NodeLaw (slim (t a)) fun k => slim (t (P873.child a k)) := by
  obtain ⟨s, b, rfl⟩ := P1691.exists_side a
  have R := hR s
  have e : ∀ k, slim (t (P873.child (S48.sideAddress s b) k)) = side t s (b ++ [k]) := fun k => by
    change slim (t (childAddress (S48.sideAddress s b) k)) = _
    rw [P1691.childAddress_side]; rfl
  have E := R.even b
  have up : ∀ k j, goes (side t s (b ++ [k])) → here (side t s (b ++ [k])) j → here (slim (t (S48.sideAddress s b))) j := fun k j h1 h2 => by
    rw [← e] at h1 h2
    have := hL.up (S48.sideAddress s b) k j
    change Inherits t (P873.child _ k) → Present t (P873.child _ k) j → _ at this
    exact (here_iff j).2 (this (goes_iff.1 h1) ((here_iff j).1 h2))
  simp only [e]
  refine ⟨⟨(R.pos b).1, fun k _ => (R.pos _).1, up, ⟨_, (R.pos b).1, R.rel b⟩, fun k _ h => R.many _ h, fun k _ i j hi he => ?_, ⟨0, le_rfl, fun j hj => ?_⟩,
    fun k j _ hj => ?_⟩, ?_, E, (R.pos b).2⟩
  · rw [← e] at hi he
    rw [pl_eq, pl_eq] at he
    exact hL.inj _ i j ((here_iff i).1 hi) he
  · rw [pl_eq, neg_zero]; exact (hL.pos _ j ((here_iff j).1 hj)).le
  · rw [← e] at hj ⊢
    rw [pl_eq]; exact (hL.pos _ j ((here_iff j).1 hj)).le
  · obtain ⟨N, hN⟩ := E
    obtain ⟨k, hk⟩ := (hN N le_rfl).1.nonempty
    exact ⟨k, hk.1, hk.2.1⟩

/-- Labels very near the target. -/
theorem lim_close (hL : LabelFine t) (hR : ∀ s, Rich (side t s)) (a : S12.Address) (n : ℕ) :
    ∃ j, j ≠ aim t a ∧ Present t a j ∧ Int.fract (labelAt t a j - labelAt t a (aim t a)) < 1 / ((n : ℝ) + 1) := by
  obtain ⟨s, b, rfl⟩ := P1691.exists_side a
  obtain ⟨i, j, h1, h2, h3, h4⟩ := (hR s).close b n
  obtain ⟨a1, a2, -⟩ := aim_spec hL (S48.sideAddress s b)
  have h5 : first (slim (t (S48.sideAddress s b))) (aim t (S48.sideAddress s b)) := ⟨(here_iff _).2 a1, fun j hj h => a2 j hj ((here_iff _).1 h)⟩
  obtain rfl := first.unique h1 h5
  rw [← P1691.lab_eq, ← P1691.lab_eq] at h3 h4
  refine ⟨j, fun he => ?_, (here_iff j).1 h2, h4⟩
  rw [he, sub_self, Int.fract_zero] at h3
  exact lt_irrefl _ h3

end

theorem slim_rekey (n : ℕ) (q : Unit ⊕ S12.PrimaryNode) : slim (rekey n q) = slim q := by cases q <;> rfl

theorem sl_sub (l a : S12.Address) (t : S12.PrimaryInput) : sl (subtree l t) a = slim (t (below l a)) := slim_rekey _ _

theorem sub_law {t : S12.PrimaryInput} (hL : LabelFine t) (hR : ∀ s, Rich (side t s)) (l : S12.Address) : Lawful (subtree l t) := by
  have key : ∀ a, NodeLaw (sl (subtree l t) a) fun k => sl (subtree l t) (a ++ [k]) := fun a => by
    simp only [sl_sub, below_kid]; exact lim_law hL hR _
  exact ⟨fun a _ _ => (key a).ties, fun a _ _ => (key a).kid, fun a _ _ _ => (key a).even, fun a _ _ => (key a).area⟩

theorem empty_law : Lawful S12.emptyPrimary :=
  ⟨fun _ _ h => (Sum.inl_ne_inr h).elim, fun _ _ h => (Sum.inl_ne_inr h).elim, fun _ _ _ h => (Sum.inl_ne_inr h).elim, fun _ _ h => by
    obtain ⟨v, hv⟩ := goes_right h; exact (Sum.inl_ne_inr hv).elim⟩

/-! ### The entry of a stopped caller -/

section
variable {c : FiniteChartCode} {P : ℕ → ℝ} {x : ℕ → PalmSample} {m : ℕ → MosaicMarks} {t : S12.PrimaryInput} {C : ChartCut c}
  {i : ℕ} {e a : S12.Address} {s : MosaicTime} {v : S12.PrimaryNode} {b : Option (Fin c.blocks)} {ι : ℕ} {θ : ℝ≥0}

theorem site_law (S : P1694.Site c P x m t C i e s a v b ι θ) (K : Known t) (hv : Level (seen (t a))) (hR : ∀ s, Rich (side t s)) : Lawful (C.2.2 b ι) := by
  have hL := S.ctx.run.fine.extra.labels
  obtain ⟨w, hw, -⟩ := S.root
  have hu0 := sides_pos S K hw 0
  have hu1 := sides_pos S K hw 1
  have hu := add_pos hu0 hu1
  obtain ⟨l1, -⟩ := S.labels hw hu
  set A := After c P x m e s a
  have hA : ∀ r, A (Nat.nth A r) := fun r => Nat.nth_mem_of_infinite (after_infinite S) r
  have hsub : ∀ r l, sl (C.2.2 b ι) (r :: l) = slim (t (below (P873.child a (Nat.nth A r)) l)) := fun r l => by
    have := congrFun (kids S r) l
    have h2 : sl (subtree [r] (C.2.2 b ι)) l = sl (subtree (P873.child a (Nat.nth A r)) t) l := congrArg slim this
    rwa [sl_sub, sl_sub, show below [r] l = r :: l by simp [below]] at h2
  have low : ∀ r l, NodeLaw (sl (C.2.2 b ι) (r :: l)) fun k => sl (C.2.2 b ι) ((r :: l) ++ [k]) := fun r l => by
    simp only [List.cons_append, hsub, below_kid]; exact lim_law hL hR _
  have N := lim_law hL hR a
  have hC : ∀ k, sl (C.2.2 b ι) ([] ++ [k]) = slim (t (P873.child a (Nat.nth A k))) := fun k => by
    rw [List.nil_append, hsub, P1697.below_nil]
  -- a label of a later child
  have keep : ∀ k j, Inherits t (P873.child a (Nat.nth A k)) → Present t (P873.child a (Nat.nth A k)) j → Keeps t a A j ∧ j ≠ aim t a := fun k j h8 h7 => by
    obtain ⟨a1, a2, a3, a4⟩ := aim_spec hL a
    have hne : j ≠ aim t a := fun h => a3 _ h8 (h ▸ h7)
    have up := hL.up a (Nat.nth A k) j
    change Inherits t (P873.child a (Nat.nth A k)) → Present t (P873.child a (Nat.nth A k)) j → _ at up
    refine ⟨⟨up h8 h7, fun k' k1 k2 => ?_⟩, hne⟩
    obtain ⟨k₀, -, h9⟩ := a4 j hne (up h8 h7)
    rw [h9 k' ⟨k1, k2⟩, ← h9 _ ⟨h8, h7⟩]
    exact hA k
  have hroot : sl (C.2.2 b ι) [] = P1691.slimNode w := by unfold sl; rw [hw]; rfl
  have hpr : pr (sl (C.2.2 b ι) []) = path w 0 0 + path w 0 1 := by rw [hroot]; rfl
  have hpl : ∀ j, pl (sl (C.2.2 b ι) []) j = if Keeps t a A j then place t a v (path w 0) j else 1 := fun j => by
    rw [hroot]
    change P1691.place (w.2.2.2.2.2.2.2.1 j) = _
    rw [l1]; rfl
  have hT : 0 < tot (path v) 0 := by
    have hal := fun q => (K.proper.alive a v S.ctx.node 0 (by rw [ENNReal.coe_zero]; exact (P1771.node_good S.ctx.run S.ctx.node).life_pos) q).1
    exact add_pos (hal 0) (hal 1)
  have hgap : ∀ j, ∃ n : ℤ, gap t a v j = labelAt t a j - labelAt t a (aim t a) + n := fun j => by
    unfold gap
    split_ifs
    · refine ⟨⌊labelAt t a (aim t a) - labelAt t a j⌋, ?_⟩
      linarith [Int.floor_add_fract (labelAt t a (aim t a) - labelAt t a j)]
    · refine ⟨-⌊labelAt t a j - labelAt t a (aim t a)⌋, ?_⟩
      push_cast
      linarith [Int.floor_add_fract (labelAt t a j - labelAt t a (aim t a))]
  have hprA : pr (slim (t a)) = tot (path v) 0 := by rw [S.ctx.node]; rfl
  have rootTies : Ties (sl (C.2.2 b ι) []) fun k => sl (C.2.2 b ι) ([] ++ [k]) := by
    simp only [hC]
    refine ⟨by rw [hpr]; exact hu, fun k h => N.ties.kid _ h, fun k j h1 h2 => ?_, ?_, fun k h => N.ties.many _ h, fun k h => N.ties.inj _ h, ?_,
      fun k j h => N.ties.nonneg' _ j h⟩
    · obtain ⟨g1, g2⟩ := keep k j (goes_iff.1 h1) ((here_iff j).1 h2)
      unfold here
      rw [hpl, ite_eq_left g1]
      exact place_lt S K hv hw g1 g2
    · -- the modulus is the perimeter of the whole caller
      refine ⟨tot (path v) 0, hT, fun k h i j hi hj => ?_⟩
      obtain ⟨s', b', hs'⟩ := P1691.exists_side a
      have r1 : ∃ n : ℤ, (pl (slim (t (P873.child a (Nat.nth A k)))) i - pl (slim (t (P873.child a (Nat.nth A k)))) j) * pr (slim (t (P873.child a (Nat.nth A k)))) -
          (pl (slim (t a)) i - pl (slim (t a)) j) * pr (slim (t a)) = n * pr (slim (t a)) := by
        have r := (hR s').rel b' (Nat.nth A k)
        have e1 : side t s' (b' ++ [Nat.nth A k]) = slim (t (P873.child a (Nat.nth A k))) := by
          change _ = slim (t (childAddress a _))
          rw [← hs', P1691.childAddress_side]; rfl
        have e2 : side t s' b' = slim (t a) := by rw [← hs']; rfl
        unfold P1691.Goes P1691.Here P1691.lab P1691.per at r
        rw [e1, e2] at r
        exact r h i j hi hj
      obtain ⟨n, hn⟩ := r1
      obtain ⟨g1, -⟩ := keep k i (goes_iff.1 h) ((here_iff i).1 hi)
      obtain ⟨g2, -⟩ := keep k j (goes_iff.1 h) ((here_iff j).1 hj)
      obtain ⟨n1, h1⟩ := hgap i
      obtain ⟨n2, h2⟩ := hgap j
      refine ⟨n - n1 + n2, ?_⟩
      rw [hpl, hpl, ite_eq_left g1, ite_eq_left g2, hpr]
      rw [hprA, pl_eq (a := a), pl_eq (a := a)] at hn
      have h3 : (place t a v (path w 0) i - place t a v (path w 0) j) * (path w 0 0 + path w 0 1) = (gap t a v i - gap t a v j) * tot (path v) 0 := by
        unfold place; field_simp; ring
      rw [h3, h1, h2]
      push_cast
      linear_combination hn
    · refine ⟨tot (path v) 0 / (path w 0 0 + path w 0 1), by positivity, fun j hj => ?_⟩
      have hj' := hj
      unfold here at hj
      rw [hpl] at hj ⊢
      split_ifs at hj ⊢ with hk
      · have h1 : -1 ≤ gap t a v j := by
          unfold gap
          split_ifs
          · linarith [Int.fract_lt_one (labelAt t a (aim t a) - labelAt t a j)]
          · linarith [Int.fract_nonneg (labelAt t a j - labelAt t a (aim t a))]
        unfold place
        rw [← neg_div]
        refine div_le_div_of_nonneg_right ?_ hu.le
        nlinarith
      · exact absurd hj (lt_irrefl _)
  refine ⟨fun l u _ => ?_, fun l u _ => ?_, fun l u h _ => ?_, fun l h hl => ?_⟩
  · cases l with
    | nil => exact rootTies
    | cons r l => exact (low r l).ties
  · cases l with
    | nil =>
      obtain ⟨k, k1, k2, j, k3⟩ := late_child S K (lim_close hL hR a)
      refine ⟨Nat.count A k, ?_⟩
      rw [hC, Nat.nth_count k1]
      exact ⟨goes_iff.2 k2, j, (here_iff j).2 k3⟩
    | cons r l => exact (low r l).kid
  · cases l with
    | nil => exact absurd rfl h
    | cons r l => exact (low r l).even
  · cases l with
    | nil => exact absurd rfl h
    | cons r l => exact (low r l).area

end
end CriticalFK.P2023
