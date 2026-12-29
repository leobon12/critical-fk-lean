import CriticalFK.P182Raw

/-! The wedge of two rooted maps at their root corners: one transposition of the
disjoint union. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P182
open P73 Equiv Function

/-- The transposition with one fixed choice of decidability. -/
def tr {α : Type} (a b : α) : Perm α := Equiv.swap a b
theorem tr_left {α : Type} (a b : α) : tr a b a = b := swap_apply_left _ _
theorem tr_right {α : Type} (a b : α) : tr a b b = a := swap_apply_right _ _
theorem tr_ne {α : Type} {a b x : α} (h : x ≠ a) (h' : x ≠ b) : tr a b x = x :=
  swap_apply_of_ne_of_ne h h'
theorem map_tr {α β : Type} (ψ : α ≃ β) (a b x : α) : ψ (tr a b x) = tr (ψ a) (ψ b) (ψ x) := by
  by_cases ha : x = a
  · rw [ha, tr_left, tr_left]
  by_cases hb : x = b
  · rw [hb, tr_right, tr_right]
  rw [tr_ne ha hb, tr_ne (ψ.injective.ne ha) (ψ.injective.ne hb)]

theorem tr_invariant {α β : Type} (c : α → β) (a b x : α) (h : c a = c b) :
    c (tr a b x) = c x := by
  by_cases ha : x = a
  · rw [ha, tr_left, h]
  by_cases hb : x = b
  · rw [hb, tr_right, h]
  rw [tr_ne ha hb]

section join
variable {α : Type} [Finite α] (g : Perm α) {a b : α}

theorem join_iter (hab : ¬ g.SameCycle a b) :
    ∀ k < minimalPeriod g a, (swap a b * g)^[k] a = g^[k] a := by
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply', ih (by omega), Perm.mul_apply, ← iterate_succ_apply' (f := (g : α → α))]
    apply swap_apply_of_ne_of_ne
    · exact iterate_ne_at_period g a hk (period_pos g a) (by omega)
    · intro hb; exact hab (hb ▸ sameCycle_iterate g a (k + 1))

theorem join_turn (hab : ¬ g.SameCycle a b) : (swap a b * g)^[minimalPeriod g a] a = b := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (period_pos g a).ne'
  rw [hn, iterate_succ_apply', join_iter g hab n (by omega), Perm.mul_apply,
    ← iterate_succ_apply' (f := (g : α → α)), ← hn, iterate_minimalPeriod, swap_apply_left]

theorem join_iter_add (hab : ¬ g.SameCycle a b) (k : ℕ) (hk : k < minimalPeriod g b) :
    (swap a b * g)^[minimalPeriod g a + k] a = g^[k] b := by
  have hba : ¬ g.SameCycle b a := fun h => hab h.symm
  rw [add_comm, iterate_add_apply, join_turn g hab, swap_comm, join_iter g hba k hk]

theorem join_period (hab : ¬ g.SameCycle a b) :
    minimalPeriod (swap a b * g) a = minimalPeriod g a + minimalPeriod g b := by
  have hba : ¬ g.SameCycle b a := fun h => hab h.symm
  have hp : (swap a b * g)^[minimalPeriod g a + minimalPeriod g b] a = a := by
    rw [add_comm, iterate_add_apply, join_turn g hab, swap_comm, join_turn g hba]
  apply le_antisymm
  · exact IsPeriodicPt.minimalPeriod_le (by have := period_pos g a; omega) hp
  · by_contra hlt
    have h0 := period_pos (swap a b * g) a
    have h1 : (swap a b * g)^[minimalPeriod (swap a b * g) a] a = a := iterate_minimalPeriod
    generalize minimalPeriod (swap a b * g) a = n at *
    by_cases hn : n < minimalPeriod g a
    · rw [join_iter g hab n hn] at h1
      exact iterate_ne_at_period g a hn (period_pos g a) h0.ne' h1
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hn)
      rw [join_iter_add g hab k (by omega)] at h1
      exact hba (h1 ▸ sameCycle_iterate g b k)
end join

section sums
variable {α β : Type} (f : Perm α) (g : Perm β)

/-- Disjoint union of two permutations. -/
def sumP : Perm (α ⊕ β) := Equiv.sumCongr f g

theorem sum_iter_inl (n : ℕ) (a : α) :
    (sumP f g)^[n] (.inl a) = .inl (f^[n] a) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', iterate_succ_apply', ih]; rfl
theorem sum_iter_inr (n : ℕ) (a : β) :
    (sumP f g)^[n] (.inr a) = .inr (g^[n] a) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', iterate_succ_apply', ih]; rfl

theorem sum_period_inl (a : α) :
    minimalPeriod (sumP f g) (.inl a) = minimalPeriod f a := by
  apply minimalPeriod_eq_minimalPeriod_iff.mpr
  intro n
  change (sumP f g)^[n] _ = _ ↔ f^[n] a = a
  rw [sum_iter_inl, Sum.inl.injEq]
theorem sum_period_inr (a : β) :
    minimalPeriod (sumP f g) (.inr a) = minimalPeriod g a := by
  apply minimalPeriod_eq_minimalPeriod_iff.mpr
  intro n
  change (sumP f g)^[n] _ = _ ↔ g^[n] a = a
  rw [sum_iter_inr, Sum.inr.injEq]

variable [Finite α] [Finite β]

theorem sum_same_ll (a b : α) :
    (sumP f g).SameCycle (.inl a) (.inl b) ↔ f.SameCycle a b := by
  rw [sameCycle_iff_iterate, sameCycle_iff_iterate, sum_period_inl]
  simp only [sum_iter_inl, Sum.inl.injEq]
theorem sum_same_rr (a b : β) :
    (sumP f g).SameCycle (.inr a) (.inr b) ↔ g.SameCycle a b := by
  rw [sameCycle_iff_iterate, sameCycle_iff_iterate, sum_period_inr]
  simp only [sum_iter_inr, Sum.inr.injEq]
theorem sum_same_lr (a : α) (b : β) :
    ¬ (sumP f g).SameCycle (.inl a) (.inr b) := by
  rw [sameCycle_iff_iterate]
  simp [sum_iter_inl]
theorem sum_same_rl (a : α) (b : β) :
    ¬ (sumP f g).SameCycle (.inr b) (.inl a) :=
  fun h => sum_same_lr f g a b h.symm

theorem cycleCount_sum :
    cycleCount (sumP f g) = cycleCount f + cycleCount g := by
  let F : CycleClass f ⊕ CycleClass g → CycleClass (sumP f g) :=
    Sum.elim
      (Quot.lift (fun a => cycleClass _ (.inl a)) fun a b h =>
        (cycleClass_eq_iff _ _ _).mpr ((sum_same_ll f g a b).mpr
          ((permGraph_reachable_iff _ _ _).mp h)))
      (Quot.lift (fun a => cycleClass _ (.inr a)) fun a b h =>
        (cycleClass_eq_iff _ _ _).mpr ((sum_same_rr f g a b).mpr
          ((permGraph_reachable_iff _ _ _).mp h)))
  have hF : Bijective F := by
    constructor
    · rintro (a | a) (b | b) <;> induction a using Quot.ind <;> induction b using Quot.ind <;>
        intro h <;> have h' := (cycleClass_eq_iff _ _ _).mp h
      · exact congrArg Sum.inl ((cycleClass_eq_iff _ _ _).mpr ((sum_same_ll f g _ _).mp h'))
      · exact absurd h' (sum_same_lr f g _ _)
      · exact absurd h' (sum_same_rl f g _ _)
      · exact congrArg Sum.inr ((cycleClass_eq_iff _ _ _).mpr ((sum_same_rr f g _ _).mp h'))
    · intro c
      induction c using Quot.ind with
      | mk x =>
        rcases x with a | b
        · exact ⟨.inl (cycleClass f a), rfl⟩
        · exact ⟨.inr (cycleClass g b), rfl⟩
  unfold cycleCount
  rw [← Nat.card_congr (Equiv.ofBijective F hF), Nat.card_sum]

variable (r : α) (s : β)
/-- Transposition of the disjoint union. -/
def joinPerm : Perm (α ⊕ β) := tr (Sum.inl r) (Sum.inr s) * sumP f g

theorem join_ll (a b : α) : (joinPerm f g r s).SameCycle (.inl a) (.inl b) ↔ f.SameCycle a b := by
  unfold joinPerm tr
  rw [swap_sameCycle_iff _ _ _ _ _ (sum_same_lr f g r s), sum_same_ll]
  simp [sum_same_rl]
theorem join_rr (a b : β) : (joinPerm f g r s).SameCycle (.inr a) (.inr b) ↔ g.SameCycle a b := by
  unfold joinPerm tr
  rw [swap_sameCycle_iff _ _ _ _ _ (sum_same_lr f g r s), sum_same_rr]
  simp [sum_same_lr]
theorem join_lr (a : α) (b : β) :
    (joinPerm f g r s).SameCycle (.inl a) (.inr b) ↔ f.SameCycle r a ∧ g.SameCycle s b := by
  unfold joinPerm tr
  rw [swap_sameCycle_iff _ _ _ _ _ (sum_same_lr f g r s), sum_same_ll, sum_same_rr]
  simp [sum_same_lr, sum_same_rl]
theorem cycleCount_join : cycleCount (joinPerm f g r s) + 1 = cycleCount f + cycleCount g := by
  rw [← cycleCount_sum]; exact cycleCount_swap_join _ _ _ (sum_same_lr f g r s)
end sums

namespace Raw
variable {D₁ D₂ D₃ D₄ : Type}

def glue (M : Raw D₁) (N : Raw D₂) : Raw (D₁ ⊕ D₂) where
  f := joinPerm M.f N.f M.r N.r
  e := sumP M.e N.e
  A := Sum.elim M.A N.A
  r := .inl M.r
  ee := by rintro (a | a) <;> simp [sumP, M.ee, N.ee]
  ne := by rintro (a | a) <;> simp [sumP, M.ne, N.ne]
  Ae := by rintro (a | a) <;> simp [sumP, M.Ae, N.Ae]

variable (M : Raw D₁) (N : Raw D₂)

theorem glue_v : (M.glue N).v = joinPerm M.v N.v M.r N.r := by
  change tr _ _ * _ * _ = tr _ _ * _
  rw [mul_assoc]; congr 1
  ext (a | a) <;> rfl

theorem glue_f_inl (a : D₁) (h : M.f a ≠ M.r) : (M.glue N).f (.inl a) = .inl (M.f a) :=
  tr_ne (fun hh => h (Sum.inl.inj hh)) (fun hh => nomatch hh)
theorem glue_f_inr (a : D₂) (h : N.f a ≠ N.r) : (M.glue N).f (.inr a) = .inr (N.f a) :=
  tr_ne (fun hh => nomatch hh) (fun hh => h (Sum.inr.inj hh))

variable [Finite D₁] [Finite D₂]

theorem glue_iter_l {d : ℕ} (h : M.IsDisk d) (k : ℕ) (hk : k < d) :
    (M.glue N).f^[k] (M.glue N).r = .inl (M.f^[k] M.r) := by
  have := join_iter (sumP M.f N.f) (sum_same_lr M.f N.f M.r N.r) k
    (by rw [sum_period_inl, h.per]; exact hk)
  exact this.trans (sum_iter_inl _ _ _ _)
theorem glue_iter_r {d q : ℕ} (h : M.IsDisk d) (h' : N.IsDisk q) (k : ℕ) (hk : k < q) :
    (M.glue N).f^[d + k] (M.glue N).r = .inr (N.f^[k] N.r) := by
  have := join_iter_add (sumP M.f N.f) (sum_same_lr M.f N.f M.r N.r) k
    (by rw [sum_period_inr, h'.per]; exact hk)
  rw [sum_period_inl, h.per] at this
  exact this.trans (sum_iter_inr _ _ _ _)

omit [Finite D₁] in
theorem IsDisk.pos [Finite D₁] {d : ℕ} {M : Raw D₁} (h : M.IsDisk d) : 0 < d := h.per ▸ period_pos _ _

theorem glue_beq_l {d : ℕ} (h : M.IsDisk d) {s t : ℕ} (hs : s < d) (ht : t < d) :
    (M.glue N).beq s t ↔ M.beq s t := by
  unfold beq
  rw [glue_iter_l M N h s hs, glue_iter_l M N h t ht, glue_v, join_ll]
theorem glue_beq_r {d q : ℕ} (h : M.IsDisk d) (h' : N.IsDisk q) {s t : ℕ} (hs : s < q) (ht : t < q) :
    (M.glue N).beq (d + s) (d + t) ↔ N.beq s t := by
  unfold beq
  rw [glue_iter_r M N h h' s hs, glue_iter_r M N h h' t ht, glue_v, join_rr]
theorem glue_beq_lr {d q : ℕ} (h : M.IsDisk d) (h' : N.IsDisk q) {s t : ℕ} (hs : s < d) (ht : t < q) :
    (M.glue N).beq s (d + t) ↔ M.beq 0 s ∧ N.beq 0 t := by
  unfold beq
  rw [glue_iter_l M N h s hs, glue_iter_r M N h h' t ht, glue_v, join_lr]; rfl

theorem glue_tri_l (a : D₁) (h : ¬ M.f.SameCycle M.r a) (ht : Tri M.f M.A a) :
    Tri (M.glue N).f (M.glue N).A (.inl a) := by
  have h0 : ∀ k, M.f^[k + 1] a ≠ M.r := fun k hk => h (hk ▸ (sameCycle_iterate M.f a (k + 1)).symm)
  have h1 := glue_f_inl M N a (h0 0)
  have h2 := glue_f_inl M N (M.f a) (h0 1)
  have h3 := glue_f_inl M N (M.f (M.f a)) (h0 2)
  unfold Tri at ht ⊢
  rw [h1, h2, h3, ht.1]
  exact ⟨rfl, ht.2⟩
theorem glue_tri_r (a : D₂) (h : ¬ N.f.SameCycle N.r a) (ht : Tri N.f N.A a) :
    Tri (M.glue N).f (M.glue N).A (.inr a) := by
  have h0 : ∀ k, N.f^[k + 1] a ≠ N.r := fun k hk => h (hk ▸ (sameCycle_iterate N.f a (k + 1)).symm)
  have h1 := glue_f_inr M N a (h0 0)
  have h2 := glue_f_inr M N (N.f a) (h0 1)
  have h3 := glue_f_inr M N (N.f (N.f a)) (h0 2)
  unfold Tri at ht ⊢
  rw [h1, h2, h3, ht.1]
  exact ⟨rfl, ht.2⟩

theorem glue_isDisk {d q : ℕ} (h : M.IsDisk d) (h' : N.IsDisk q) : (M.glue N).IsDisk (d + q) where
  conn := by
    intro S hr hf he
    have hb : S (.inr N.r) := by
      have := closed_sameCycle (M.glue N).f S hf (sameCycle_iterate (M.glue N).f (M.glue N).r (d + 0)) hr
      rwa [glue_iter_r M N h h' 0 h'.pos] at this
    rintro (a | a)
    · refine h.conn (fun a => S (.inl a)) hr (fun a ha => ?_) (fun a ha => he _ ha) a
      by_cases hx : M.f a = M.r
      · change S (.inl (M.f a)); rw [hx]; exact hr
      · change S (.inl (M.f a)); rw [← glue_f_inl M N a hx]; exact hf _ ha
    · refine h'.conn (fun a => S (.inr a)) hb (fun a ha => ?_) (fun a ha => he _ ha) a
      by_cases hx : N.f a = N.r
      · change S (.inr (N.f a)); rw [hx]; exact hb
      · change S (.inr (N.f a)); rw [← glue_f_inr M N a hx]; exact hf _ ha
  euler := by
    have h1 := cycleCount_join M.f N.f M.r N.r
    have h2 := cycleCount_join M.v N.v M.r N.r
    have h3 := h.euler
    have h4 := h'.euler
    rw [glue_v, Nat.card_sum]
    change 2 * (cycleCount (joinPerm M.f N.f M.r N.r) + _) = _
    omega
  per := by
    have := join_period (sumP M.f N.f) (sum_same_lr M.f N.f M.r N.r)
    rw [sum_period_inl, sum_period_inr, h.per, h'.per] at this
    exact this
  bd := by
    rintro (a | a) ha
    · exact h.bd a ((join_ll _ _ _ _ _ _).mp ha)
    · exact h'.bd a ((join_lr _ _ _ _ _ _).mp ha).2
  tri := by
    rintro (a | a) ha
    · have ha' : ¬ M.f.SameCycle M.r a := fun hh => ha ((join_ll _ _ _ _ _ _).mpr hh)
      exact glue_tri_l M N a ha' (h.tri a ha')
    · have ha' : ¬ N.f.SameCycle N.r a := fun hh => ha ((join_lr _ _ _ _ _ _).mpr ⟨.rfl, hh⟩)
      exact glue_tri_r M N a ha' (h'.tri a ha')
  col := by
    obtain ⟨c, h1, h2, h3⟩ := h.col
    obtain ⟨c', h1', h2', h3'⟩ := h'.col
    refine ⟨Sum.elim c c', ?_, ?_, h3⟩
    · have hs : ∀ x, Sum.elim c c' (tr (Sum.inl M.r) (Sum.inr N.r) x) = Sum.elim c c' x := fun x =>
        tr_invariant _ _ _ x (h3.trans h3'.symm)
      intro x
      rw [glue_v]
      refine (hs _).trans ?_
      rcases x with a | a
      · exact h1 a
      · exact h1' a
    · rintro (a | a)
      · exact h2 a
      · exact h2' a

theorem cycleCount_pos {α : Type} [Finite α] (f : Perm α) (a : α) : 0 < cycleCount f := by
  have : Nonempty (CycleClass f) := ⟨cycleClass f a⟩
  exact Nat.card_pos

theorem glue_vol : (M.glue N).vol = M.vol + N.vol := by
  have h1 := cycleCount_join M.f N.f M.r N.r
  have h2 := cycleCount_pos M.f M.r
  have h3 := cycleCount_pos N.f N.r
  unfold vol
  change cycleCount (joinPerm M.f N.f M.r N.r) - 1 = _
  omega

theorem glue_loops {d q : ℕ} (h : M.IsDisk d) (_ : N.IsDisk q) :
    (M.glue N).loops = M.loops + N.loops := by
  let F : {x // (M.glue N).A x} → Quot M.loopRel ⊕ Quot N.loopRel := fun x =>
    match x with
    | ⟨.inl a, ha⟩ => .inl (Quot.mk _ ⟨a, ha⟩)
    | ⟨.inr a, ha⟩ => .inr (Quot.mk _ ⟨a, ha⟩)
  have hF : ∀ x y, (M.glue N).loopRel x y → F x = F y := by
    rintro ⟨a | a, ha⟩ ⟨b | b, hb⟩ (hab | hab)
    · exact congrArg Sum.inl (Quot.sound (Or.inl ((join_ll _ _ _ _ _ _).mp hab)))
    · exact congrArg Sum.inl (Quot.sound (Or.inr (Sum.inl.inj hab)))
    · exact absurd ha (h.bd a ((join_lr _ _ _ _ _ _).mp hab).1)
    · cases hab
    · exact absurd hb (h.bd b ((join_lr _ _ _ _ _ _).mp hab.symm).1)
    · cases hab
    · exact congrArg Sum.inr (Quot.sound (Or.inl ((join_rr _ _ _ _ _ _).mp hab)))
    · exact congrArg Sum.inr (Quot.sound (Or.inr (Sum.inr.inj hab)))
  let G : Quot M.loopRel ⊕ Quot N.loopRel → Quot (M.glue N).loopRel :=
    Sum.elim
      (Quot.lift (fun a => Quot.mk _ ⟨.inl a.val, a.property⟩) fun a b hab => Quot.sound
        (hab.imp (fun h => (join_ll _ _ _ _ _ _).mpr h) (fun h => congrArg Sum.inl h)))
      (Quot.lift (fun a => Quot.mk _ ⟨.inr a.val, a.property⟩) fun a b hab => Quot.sound
        (hab.imp (fun h => (join_rr _ _ _ _ _ _).mpr h) (fun h => congrArg Sum.inr h)))
  let E : Quot (M.glue N).loopRel ≃ Quot M.loopRel ⊕ Quot N.loopRel :=
    { toFun := Quot.lift F hF
      invFun := G
      left_inv := by
        intro x
        induction x using Quot.ind with
        | mk x => rcases x with ⟨a | a, ha⟩ <;> rfl
      right_inv := by
        rintro (x | x) <;> induction x using Quot.ind <;> rfl }
  unfold loops
  rw [Nat.card_congr E, Nat.card_sum]

omit [Finite D₁] [Finite D₂] in
/-- The wedge respects isomorphisms. -/
def Iso.glue {M : Raw D₁} {N : Raw D₂} {M' : Raw D₃} {N' : Raw D₄}
    (i : M.Iso M') (j : N.Iso N') : (M.glue N).Iso (M'.glue N') where
  ψ := Equiv.sumCongr i.ψ j.ψ
  f := by
    intro x
    change Equiv.sumCongr i.ψ j.ψ (tr _ _ _) = tr _ _ _
    rw [map_tr]
    congr 1
    · congr 1
      · exact congrArg Sum.inl i.r
      · exact congrArg Sum.inr j.r
    · rcases x with a | a
      · exact congrArg Sum.inl (i.f a)
      · exact congrArg Sum.inr (j.f a)
  e := by
    rintro (a | a)
    · exact congrArg Sum.inl (i.e a)
    · exact congrArg Sum.inr (j.e a)
  A := by
    rintro (a | a)
    · exact i.A a
    · exact j.A a
  r := congrArg Sum.inl i.r

theorem split_sum {A B A' B' : Type} (ψ : A ⊕ B ≃ A' ⊕ B') (h1 : ∀ a, ∃ b, ψ (.inl a) = .inl b)
    (h2 : ∀ a, ∃ b, ψ (.inr a) = .inr b) :
    ∃ (ψ₁ : A ≃ A') (ψ₂ : B ≃ B'), (∀ a, ψ (.inl a) = .inl (ψ₁ a)) ∧ ∀ a, ψ (.inr a) = .inr (ψ₂ a) := by
  choose u hu using h1
  choose w hw using h2
  refine ⟨Equiv.ofBijective u ⟨fun a b h => ?_, fun b => ?_⟩,
    Equiv.ofBijective w ⟨fun a b h => ?_, fun b => ?_⟩, hu, hw⟩
  · exact Sum.inl.inj (ψ.injective (by rw [hu, hu, h]))
  · obtain ⟨x | x, hx⟩ := ψ.surjective (.inl b)
    · exact ⟨x, Sum.inl.inj ((hu x).symm.trans hx)⟩
    · rw [hw] at hx; cases hx
  · exact Sum.inr.inj (ψ.injective (by rw [hw, hw, h]))
  · obtain ⟨x | x, hx⟩ := ψ.surjective (.inr b)
    · rw [hu] at hx; cases hx
    · exact ⟨x, Sum.inr.inj ((hw x).symm.trans hx)⟩

/-- An isomorphism of two wedges with the same first perimeter is a pair of isomorphisms. -/
theorem glue_iso_split [Finite D₃] [Finite D₄] {M : Raw D₁} {N : Raw D₂} {M' : Raw D₃} {N' : Raw D₄}
    {d q q' : ℕ} (hM : M.IsDisk d) (hN : N.IsDisk q) (hM' : M'.IsDisk d) (hN' : N'.IsDisk q')
    (i : (M.glue N).Iso (M'.glue N')) : Nonempty (M.Iso M') ∧ Nonempty (N.Iso N') := by
  have hr : i.ψ (.inl M.r) = .inl M'.r := i.r
  have hs : i.ψ (.inr N.r) = .inr N'.r := by
    have := i.iter (d + 0)
    rwa [glue_iter_r M N hM hN 0 hN.pos, glue_iter_r M' N' hM' hN' 0 hN'.pos] at this
  have hf : ∀ x, i.ψ (sumP M.f N.f x) = sumP M'.f N'.f (i.ψ x) := by
    intro x
    have h := i.f x
    change i.ψ (tr _ _ _) = tr _ _ _ at h
    rw [map_tr, hr, hs] at h
    exact (tr _ _).injective h
  have he : ∀ x, i.ψ (sumP M.e N.e x) = sumP M'.e N'.e (i.ψ x) := i.e
  obtain ⟨u, w, hu, hw⟩ := split_sum i.ψ
    (hM.conn (fun a => ∃ b, i.ψ (.inl a) = .inl b) ⟨_, hr⟩
      (fun a ⟨b, hb⟩ => ⟨M'.f b, by have := hf (.inl a); rw [hb] at this; exact this⟩)
      (fun a ⟨b, hb⟩ => ⟨M'.e b, by have := he (.inl a); rw [hb] at this; exact this⟩))
    (hN.conn (fun a => ∃ b, i.ψ (.inr a) = .inr b) ⟨_, hs⟩
      (fun a ⟨b, hb⟩ => ⟨N'.f b, by have := hf (.inr a); rw [hb] at this; exact this⟩)
      (fun a ⟨b, hb⟩ => ⟨N'.e b, by have := he (.inr a); rw [hb] at this; exact this⟩))
  refine ⟨⟨⟨u, fun a => ?_, fun a => ?_, fun a => ?_, ?_⟩⟩, ⟨⟨w, fun a => ?_, fun a => ?_, fun a => ?_, ?_⟩⟩⟩
  · have := hf (.inl a); rw [hu] at this; exact Sum.inl.inj ((hu _).symm.trans this)
  · have := he (.inl a); rw [hu] at this; exact Sum.inl.inj ((hu _).symm.trans this)
  · have := i.A (.inl a); rw [hu] at this; exact this
  · exact Sum.inl.inj ((hu _).symm.trans hr)
  · have := hf (.inr a); rw [hw] at this; exact Sum.inr.inj ((hw _).symm.trans this)
  · have := he (.inr a); rw [hw] at this; exact Sum.inr.inj ((hw _).symm.trans this)
  · have := i.A (.inr a); rw [hw] at this; exact this
  · exact Sum.inr.inj ((hw _).symm.trans hs)
end Raw
end CriticalFK.P182
