import CriticalFK.P72Leaf
import CriticalFK.P72Relabel
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Weighted sums over labelled maps with a set of marked nonroot leaves. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P72
open ST1

section
variable {n : ℕ+}

def leaves (σ : Rotation n) : Finset (Dart n) :=
  Finset.univ.filter (fun a => a.1 ≠ (root n).1 ∧ σ a = a)
theorem mem_leaves (σ : Rotation n) (a : Dart n) :
    a ∈ leaves σ ↔ a.1 ≠ (root n).1 ∧ σ a = a := by simp [leaves]

def wt (x : Decorated n) : ℚ := (weight x.1.val x.2 : ℚ)

/-- Sum over labelled maps with `j` marked nonroot leaves. -/
def U (n : ℕ+) (j : ℕ) : ℚ := ∑ x : Decorated n, wt x * ((leaves x.1.val).card.choose j : ℚ)

theorem wt_act (p : G n) (x : Decorated n) : wt (act p x) = wt x := by
  unfold wt weight; rw [ell_act]

theorem G_root_edge (p : G n) (a : Dart n) : (p.1 a).1 = (root n).1 ↔ a.1 = (root n).1 := by
  constructor
  · intro h
    have h1 := G_edge p⁻¹ (p.1 a) (root n) h
    have h2 : (p⁻¹).1 (p.1 a) = a := inv_p p.1 a
    rwa [h2, (p⁻¹).2.1] at h1
  · intro h; rw [G_edge p a (root n) h, p.2.1]

theorem leaves_act (p : G n) (x : Decorated n) :
    (leaves (act p x).1.val) = (leaves x.1.val).map p.1.toEmbedding := by
  ext a
  obtain ⟨b, rfl⟩ := p.1.surjective a
  rw [mem_leaves, act_rot, p.1.injective.eq_iff]
  simp only [ne_eq, G_root_edge]
  rw [Finset.mem_map]
  constructor
  · intro h; exact ⟨b, (mem_leaves _ _).2 h, rfl⟩
  · rintro ⟨c, hc, hcb⟩
    have : c = b := p.1.injective hcb
    subst this; exact (mem_leaves _ _).1 hc

theorem leaves_act_card (p : G n) (x : Decorated n) :
    (leaves (act p x).1.val).card = (leaves x.1.val).card := by
  rw [leaves_act, Finset.card_map]

/-- Any nonroot dart can be moved to the last leaf position. -/
theorem exists_move (a : Dart (up n)) (ha : a.1 ≠ (root (up n)).1) :
    ∃ p : G (up n), p.1 a = (new n, true) := by
  have h0 : (new n : Edge (up n)) ≠ (root (up n)).1 := by
    intro h; have := congrArg Fin.val h
    have hp : 0 < (n : ℕ) := n.pos
    change (n : ℕ) = 0 at this; omega
  refine ⟨⟨lab (Equiv.swap a.1 (new n)) (fun i => if i = a.1 then !a.2 else false),
    lab_mem _ _ (Equiv.swap_apply_of_ne_of_ne ha.symm h0.symm) (ite_eq_right ha.symm)⟩,
    (lab_apply (Equiv.swap a.1 (new n)) (fun i => if i = a.1 then !a.2 else false) a).trans ?_⟩
  cases a.2 <;> simp

def pointed (j : ℕ) (a : Dart n) : ℚ :=
  ∑ x : Decorated n, if x.1.val a = a then
    wt x * (((leaves x.1.val).card - 1).choose j : ℚ) else 0

theorem act_bijective (p : G n) : Function.Bijective (act p) :=
  Finite.injective_iff_bijective.1 (act_injective p)

theorem pointed_move (j : ℕ) (p : G n) (a : Dart n) : pointed j (p.1 a) = pointed j a := by
  unfold pointed
  rw [← Function.Bijective.sum_comp (act_bijective p)]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [act_rot, p.1.injective.eq_iff, wt_act, leaves_act_card]

theorem mark_one (n : ℕ+) (j : ℕ) :
    ((j : ℚ) + 1) * U n (j+1) =
      ∑ a ∈ Finset.univ.filter (fun a : Dart n => a.1 ≠ (root n).1), pointed j a := by
  unfold U pointed
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_filter, Finset.filter_filter, Finset.sum_const, nsmul_eq_mul]
  change _ = ((leaves x.1.val).card : ℚ) * _
  have h : ((leaves x.1.val).card : ℚ) * (((leaves x.1.val).card - 1).choose j : ℚ) =
      ((leaves x.1.val).card.choose (j+1) : ℚ) * (j+1) := by
    cases hL : (leaves x.1.val).card with
    | zero => simp
    | succ L => exact_mod_cast Nat.add_one_mul_choose_eq L j
  linear_combination -(wt x) * h

theorem card_nonroot (n : ℕ+) :
    ((Finset.univ.filter (fun a : Dart (up n) => a.1 ≠ (root (up n)).1)).card) = 2 * (n : ℕ) := by
  have : (Finset.univ.filter (fun a : Dart (up n) => a.1 ≠ (root (up n)).1)) =
      ((Finset.univ.erase (root (up n)).1) ×ˢ (Finset.univ : Finset Bool)) := by
    ext a; simp
  rw [this, Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _)]
  simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_bool]
  change ((n : ℕ) + 1 - 1) * 2 = _; omega

theorem mark_last (n : ℕ+) (j : ℕ) :
    ((j : ℚ) + 1) * U (up n) (j+1) = 2 * (n : ℕ) * pointed j (new n, true) := by
  rw [mark_one, Finset.sum_congr rfl (g := fun _ => pointed j (new n, true))]
  · rw [Finset.sum_const, card_nonroot, nsmul_eq_mul]; push_cast; ring
  · intro a ha
    obtain ⟨p, hp⟩ := exists_move a (Finset.mem_filter.1 ha).2
    rw [← hp, pointed_move]

/-! Resolution of the last leaf. -/
def addEdge (A : Finset (Edge n)) (b : Bool) : Finset (Edge (up n)) :=
  Finset.univ.filter (fun i => (∃ j ∈ A, old j = i) ∨ (b = true ∧ i = new n))
@[simp] theorem old_mem_addEdge (A : Finset (Edge n)) (b : Bool) (i : Edge n) :
    old i ∈ addEdge A b ↔ i ∈ A := by
  simp [addEdge, old_inj, old_ne_new]
@[simp] theorem new_mem_addEdge (A : Finset (Edge n)) (b : Bool) :
    new n ∈ addEdge A b ↔ b = true := by
  simp [addEdge, old_ne_new]
theorem edge_cases (i : Edge (up n)) : (∃ j, i = old j) ∨ i = new n :=
  Fin.lastCases (Or.inr rfl) (fun j => Or.inl ⟨j, rfl⟩) i
theorem edges_ext {A B : Finset (Edge (up n))} (h : ∀ i, old i ∈ A ↔ old i ∈ B)
    (h' : new n ∈ A ↔ new n ∈ B) : A = B := by
  ext i; rcases edge_cases i with ⟨j, rfl⟩ | rfl
  · exact h j
  · exact h'
theorem restr_addEdge (A : Finset (Edge n)) (b : Bool) : restr (addEdge A b) = A := by
  ext i; simp

def grow (z : Decorated n × Dart n × Bool) : Decorated (up n) :=
  (⟨ins z.1.1.val z.2.1, (planar_ins _ _).2 z.1.1.property⟩, addEdge z.1.2 z.2.2)

theorem grow_injective : Function.Injective (grow (n := n)) := by
  rintro ⟨⟨⟨σ, h⟩, A⟩, d, b⟩ ⟨⟨⟨σ', h'⟩, A'⟩, d', b'⟩ hh
  have h1 : ins σ d = ins σ' d' := congrArg (fun x : Decorated (up n) => x.1.val) hh
  have h2 : addEdge A b = addEdge A' b' := congrArg Prod.snd hh
  obtain ⟨rfl, rfl⟩ := ins_injective h1
  have h3 : A = A' := by rw [← restr_addEdge A b, h2, restr_addEdge]
  have h4 : b = b' := by
    have := new_mem_addEdge A b; rw [h2, new_mem_addEdge] at this
    exact Bool.eq_iff_iff.2 this.symm
  subst h3; subst h4; rfl

theorem grow_surjective (x : Decorated (up n)) (h : x.1.val (new n, true) = (new n, true)) :
    ∃ z, grow z = x := by
  obtain ⟨σ, d, hσ⟩ := ins_surjective x.1.val x.1.property h
  have hp : Planar σ := (planar_ins σ d).1 (hσ ▸ x.1.property)
  refine ⟨((⟨σ, hp⟩, restr x.2), d, decide (new n ∈ x.2)), ?_⟩
  refine Prod.ext (Subtype.ext hσ.symm) (edges_ext ?_ ?_)
  · intro i; exact (old_mem_addEdge _ _ i).trans (mem_restr _ i)
  · exact (new_mem_addEdge _ _).trans (by simp)

theorem root_up : (root (up n)).1 = old (root n).1 := rfl

theorem leaves_ins (σ : Rotation n) (d : Dart n) :
    (leaves (ins σ d)).card = ((leaves σ).erase d).card + 1 := by
  let g : Dart n ↪ Dart (up n) :=
    ⟨fun a => (old a.1, a.2), fun a b h => by
      simp only [Prod.mk.injEq, old_inj] at h; exact Prod.ext h.1 h.2⟩
  have h : leaves (ins σ d) =
      Finset.cons (new n, true) (((leaves σ).erase d).map g) (by
        simp only [Finset.mem_map, not_exists, not_and]
        intro a _ ha; exact old_ne_new _ (congrArg Prod.fst ha)) := by
    ext a
    rw [Finset.mem_cons, Finset.mem_map, mem_leaves, root_up]
    obtain ⟨x, rfl⟩ := cut.symm.surjective a
    rcases x with x | b
    · rw [cut_symm_inl, ins_fixed_old]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact Or.inr ⟨x, Finset.mem_erase.2 ⟨h2, (mem_leaves _ _).2
          ⟨fun h => h1 (by rw [h]), h3⟩⟩, rfl⟩
      · rintro (h | ⟨y, hy, hyx⟩)
        · exact absurd (congrArg Prod.fst h) (old_ne_new _)
        · obtain rfl : y = x := g.injective hyx
          have h1 := Finset.mem_erase.1 hy
          have h2 := (mem_leaves _ _).1 h1.2
          exact ⟨fun h => h2.1 (old_inj.1 h), h1.1, h2.2⟩
    · rw [cut_symm_inr]
      constructor
      · rintro ⟨_, h2⟩
        cases b
        · exact absurd h2 (ins_low σ d)
        · exact Or.inl rfl
      · rintro (h | ⟨y, _, hyx⟩)
        · rw [h]; exact ⟨(old_ne_new _).symm, ins_leaf σ d⟩
        · exact absurd (congrArg Prod.fst hyx) (old_ne_new _)
  rw [h, Finset.card_cons, Finset.card_map]

theorem wt_grow (y : Decorated n) (d : Dart n) (b : Bool) :
    wt (grow (y, d, b)) = (if b then 1 else 2) * wt y := by
  unfold wt weight
  cases b
  · change ((2 ^ ell (ins y.1.val d) (addEdge y.2 false) : ℕ) : ℚ) = _
    rw [ell_ins_vac _ _ _ (by simp), restr_addEdge, pow_succ]
    simp only [Bool.false_eq_true, ite_false]; push_cast; ring
  · change ((2 ^ ell (ins y.1.val d) (addEdge y.2 true) : ℕ) : ℚ) = _
    rw [ell_ins_occ _ _ _ (by simp), restr_addEdge]; simp

theorem sum_erase_choose {α : Type} [Fintype α] [DecidableEq α] (L : Finset α) (j : ℕ) :
    ∑ d : α, ((L.erase d).card.choose j : ℚ) =
      ((Fintype.card α : ℚ) - j) * (L.card.choose j : ℚ) := by
  have h1 : ∀ d, ((L.erase d).card.choose j : ℚ) = (L.card.choose j : ℚ) +
      if d ∈ L then ((L.card - 1).choose j : ℚ) - (L.card.choose j : ℚ) else 0 := by
    intro d
    by_cases h : d ∈ L
    · rw [Finset.card_erase_of_mem h, ite_eq_left h]; ring
    · rw [Finset.erase_eq_of_notMem h, ite_eq_right h]; ring
  simp only [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  have h2 : (L.card : ℚ) * ((L.card - 1).choose j : ℚ) =
      ((L.card : ℚ) - j) * (L.card.choose j : ℚ) := by
    cases hL : L.card with
    | zero => cases j <;> simp
    | succ l =>
      by_cases hj : j ≤ l + 1
      · have := Nat.add_one_mul_choose_eq l j
        have h3 := Nat.choose_succ_right_eq (l+1) j
        have h4 : ((l + 1 : ℕ) : ℚ) * (l.choose j : ℚ) =
            ((l+1).choose (j+1) : ℚ) * (j+1) := by exact_mod_cast this
        have h5 : ((l+1).choose (j+1) : ℚ) * (j+1) = ((l+1).choose j : ℚ) * ((l+1 : ℕ) - (j:ℚ)) := by
          rw [← Nat.cast_sub hj]; exact_mod_cast h3
        rw [Nat.add_sub_cancel, h4, h5]; ring
      · rw [Nat.choose_eq_zero_of_lt (by omega : l + 1 - 1 < j),
          Nat.choose_eq_zero_of_lt (by omega : l + 1 < j)]; simp
  linear_combination h2

theorem pointed_last (n : ℕ+) (j : ℕ) :
    pointed j ((new n, true) : Dart (up n)) = 3 * (2 * (n : ℕ) - j) * U n j := by
  unfold pointed
  rw [← Finset.sum_filter]
  rw [← Finset.sum_nbij (s := Finset.univ) (grow (n := n))
    (f := fun z => (if z.2.2 then 1 else 2) * wt z.1 *
      (((leaves z.1.1.val).erase z.2.1).card.choose j : ℚ))]
  · rw [Fintype.sum_prod_type]
    unfold U
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
    have h := sum_erase_choose (leaves y.1.val) j
    have hc : (Fintype.card (Dart n) : ℚ) = 2 * (n : ℕ) := by
      simp [Dart, mul_comm]
    rw [hc] at h
    rw [Finset.sum_congr rfl (g := fun d => 3 * wt y *
      (((leaves y.1.val).erase d).card.choose j : ℚ)) (fun d _ => by ring), ← Finset.mul_sum, h]
    ring
  · intro z _
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ins_leaf _ _⟩
  · exact grow_injective.injOn
  · intro x hx
    obtain ⟨z, hz⟩ := grow_surjective x (Finset.mem_filter.1 hx).2
    exact ⟨z, Finset.mem_coe.2 (Finset.mem_univ _), hz⟩
  · rintro ⟨y, d, b⟩ _
    rw [wt_grow]
    change _ = _ * (((leaves (ins y.1.val d)).card - 1).choose j : ℚ)
    rw [leaves_ins, Nat.add_sub_cancel]

theorem U_step (n : ℕ+) (j : ℕ) :
    ((j : ℚ) + 1) * U (up n) (j+1) = 6 * (n : ℕ) * (2 * (n : ℕ) - j) * U n j := by
  rw [mark_last, pointed_last]; ring

/-- The sum over rooted classes. -/
def u (n : ℕ+) (j : ℕ) : ℚ := U n j / Fintype.card (G n)

theorem u_step (n : ℕ+) (j : ℕ) :
    ((j : ℚ) + 1) * u (up n) (j+1) = 3 * (2 * (n : ℕ) - j) * u n j := by
  have h := U_step n j
  have hc : (Fintype.card (G (up n)) : ℚ) = 2 * (n : ℕ) * Fintype.card (G n) := by
    exact_mod_cast card_G_up n (up n) rfl
  have h1 : (Fintype.card (G n) : ℚ) ≠ 0 := by exact_mod_cast (card_G_pos n).ne'
  have h2 : ((n : ℕ) : ℚ) ≠ 0 := by exact_mod_cast n.ne_zero
  unfold u
  rw [hc, ← mul_div_assoc, h]; field_simp; ring

theorem U_large (n : ℕ+) (j : ℕ) (h : (n : ℕ) ≤ j) : U n j = 0 := by
  induction j generalizing n with
  | zero => exact absurd n.pos (by omega)
  | succ j ih =>
    by_cases hn : (n : ℕ) = 1
    · obtain rfl : n = 1 := PNat.eq hn
      refine Finset.sum_eq_zero fun x _ => ?_
      have : leaves x.1.val = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun a ha => ((mem_leaves _ _).1 ha).1 ?_
        exact Subsingleton.elim (α := Fin 1) _ _
      rw [this]; simp
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ+, n = up m :=
        ⟨⟨(n : ℕ) - 1, by have := n.pos; omega⟩, PNat.eq (by
          change (n : ℕ) = (n : ℕ) - 1 + 1; have := n.pos; omega)⟩
      have h1 := U_step m j
      rw [ih m (by change (m : ℕ) + 1 ≤ j + 1 at h; omega), mul_zero] at h1
      exact (mul_eq_zero.1 h1).resolve_left (by positivity)

theorem u_large (n : ℕ+) (j : ℕ) (h : (n : ℕ) ≤ j) : u n j = 0 := by
  rw [u, U_large n j h, zero_div]

/-- Closed form: choose the corners of the marked leaves with repetition. -/
theorem u_closed (n : ℕ+) (j : ℕ) : ∀ N : ℕ+, (N : ℕ) = n + j →
    u N j = 3 ^ j * ((2 * (n : ℕ) + j - 1).choose j : ℚ) * u n 0 := by
  induction j with
  | zero => intro N hN; obtain rfl : N = n := PNat.eq (by simpa using hN); simp
  | succ j ih =>
    intro N hN
    let m : ℕ+ := ⟨(n : ℕ) + j, by have := n.pos; omega⟩
    have hN' : N = up m := PNat.eq hN
    rw [hN']
    have h := u_step m j
    rw [ih m rfl] at h
    have hm : ((m : ℕ) : ℚ) = (n : ℕ) + j := by
      rw [show (m : ℕ) = n + j from rfl, Nat.cast_add]
    rw [hm] at h
    have hc : ((2 * (n : ℕ) + j).choose (j+1) : ℚ) * (j+1) =
        (2 * (n : ℕ) + j) * ((2 * (n : ℕ) + j - 1).choose j : ℚ) := by
      have h1 := Nat.add_one_mul_choose_eq (2 * (n : ℕ) + j - 1) j
      have hp := n.pos
      rw [show 2 * (n : ℕ) + j - 1 + 1 = 2 * (n : ℕ) + j by omega] at h1
      exact_mod_cast h1.symm
    have hj : (j : ℚ) + 1 ≠ 0 := by positivity
    apply mul_left_cancel₀ hj
    rw [h, show 2 * (n : ℕ) + (j+1) - 1 = 2 * (n : ℕ) + j by omega]
    linear_combination (-3 ^ (j+1) * u n 0) * hc
end
end CriticalFK.P72
