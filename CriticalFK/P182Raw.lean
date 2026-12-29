import CriticalFK.P73RibbonEuler
import CriticalFK.P71Invariance

/-! Rooted decorated disks on an arbitrary finite set of darts, given by the face
rotation `f` and the edge flip `e`; `f * e` is the inverse vertex rotation. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P182
open P73 Equiv Function

section perms
variable {α β : Type} [Finite α] [Finite β]

theorem sameCycle_congr (f : Perm α) (g : Perm β) (ψ : α ≃ β)
    (h : ∀ a, ψ (f a) = g (ψ a)) (a b : α) :
    g.SameCycle (ψ a) (ψ b) ↔ f.SameCycle a b := by
  rw [← permGraph_reachable_iff, ← permGraph_reachable_iff]
  exact SimpleGraph.Iso.reachable_iff (φ := P71.relIso (fun a b => f a = b) (fun a b => g a = b) ψ
    (fun a b => by rw [← h, ψ.injective.eq_iff]))

theorem cycleCount_congr (f : Perm α) (g : Perm β) (ψ : α ≃ β)
    (h : ∀ a, ψ (f a) = g (ψ a)) : cycleCount f = cycleCount g :=
  Nat.card_congr (P71.relIso (fun a b => f a = b) (fun a b => g a = b) ψ
    (fun a b => by rw [← h, ψ.injective.eq_iff])).connectedComponentEquiv

theorem iterate_congr (f : Perm α) (g : Perm β) (ψ : α ≃ β)
    (h : ∀ a, ψ (f a) = g (ψ a)) (n : ℕ) (a : α) : ψ (f^[n] a) = g^[n] (ψ a) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', iterate_succ_apply', h, ih]

theorem minimalPeriod_congr (f : Perm α) (g : Perm β) (ψ : α ≃ β)
    (h : ∀ a, ψ (f a) = g (ψ a)) (a : α) : minimalPeriod g (ψ a) = minimalPeriod f a := by
  apply minimalPeriod_eq_minimalPeriod_iff.mpr
  intro n
  change g^[n] (ψ a) = ψ a ↔ f^[n] a = a
  rw [← iterate_congr f g ψ h, ψ.injective.eq_iff]

theorem period_pos (f : Perm α) (a : α) : 0 < minimalPeriod f a :=
  minimalPeriod_pos_of_mem_periodicPts (f.injective.mem_periodicPts a)

/-- A cycle is the list of iterates below the period. -/
theorem sameCycle_iff_iterate (f : Perm α) (a b : α) :
    f.SameCycle a b ↔ ∃ k < minimalPeriod f a, f^[k] a = b := by
  constructor
  · intro h
    refine ⟨((permOrbitEquiv f a).symm ⟨b, h⟩).val, ((permOrbitEquiv f a).symm ⟨b, h⟩).isLt, ?_⟩
    exact congrArg Subtype.val ((permOrbitEquiv f a).apply_symm_apply ⟨b, h⟩)
  · rintro ⟨k, -, rfl⟩
    exact (permGraph_reachable_iff f _ _).mp (permGraph_iterate f a k)

theorem sameCycle_iterate (f : Perm α) (a : α) (k : ℕ) : f.SameCycle a (f^[k] a) :=
  (permGraph_reachable_iff f _ _).mp (permGraph_iterate f a k)

theorem closed_sameCycle (f : Perm α) (S : α → Prop) (h : ∀ a, S a → S (f a)) {a b : α}
    (hab : f.SameCycle a b) (ha : S a) : S b := by
  obtain ⟨k, -, rfl⟩ := (sameCycle_iff_iterate f a b).mp hab
  induction k with
  | zero => exact ha
  | succ k ih => rw [iterate_succ_apply']; exact h _ (ih (sameCycle_iterate f a k))

/-- The cycles after one transposition of separate cycles. -/
theorem swap_sameCycle_iff (g : Perm α) (a b x y : α) (hab : ¬ g.SameCycle a b) :
    (swap a b * g).SameCycle x y ↔ g.SameCycle x y ∨
      (g.SameCycle a x ∧ g.SameCycle b y) ∨ (g.SameCycle b x ∧ g.SameCycle a y) := by
  rw [← mergeClass_eq_iff g a b x y hab]
  have hne : ¬ cycleClass g a = cycleClass g b := fun h => hab ((cycleClass_eq_iff g a b).mp h)
  unfold mergeClass
  simp only [← cycleClass_eq_iff]
  split_ifs with hx hy hy
  · simp [hx, hy]
  · simp only [hx, hne, eq_comm, true_and, false_and, false_or]
    constructor
    · intro h; exact Or.inr h
    · rintro (h | h)
      · exact absurd h.symm (fun h' => hy (by rw [← h']))
      · exact h
  · simp only [hy, hx, eq_comm, false_or]
    constructor
    · intro h; exact Or.inl ⟨h, trivial⟩
    · rintro (h | h)
      · exact h.1
      · exact absurd h.1.symm hx
  · constructor
    · exact Or.inl
    · rintro (h | h | h)
      · exact h
      · exact absurd h.2.symm hy
      · exact absurd h.1.symm hx
end perms

structure Raw (D : Type) where
  f : Perm D
  e : Perm D
  A : D → Prop
  r : D
  ee : ∀ a, e (e a) = a
  ne : ∀ a, e a ≠ a
  Ae : ∀ a, A (e a) ↔ A a

variable {D D' D'' : Type}

/-- Three sides, exactly two of them crossed. -/
def Tri (f : Perm D) (A : D → Prop) (a : D) : Prop :=
  f (f (f a)) = a ∧ ((A a ∧ A (f a) ∧ ¬ A (f (f a))) ∨ (A a ∧ ¬ A (f a) ∧ A (f (f a))) ∨
    (¬ A a ∧ A (f a) ∧ A (f (f a))))

namespace Raw

def v (M : Raw D) : Perm D := M.f * M.e
theorem v_apply (M : Raw D) (a : D) : M.v a = M.f (M.e a) := rfl

def Conn (M : Raw D) : Prop :=
  ∀ S : D → Prop, S M.r → (∀ a, S a → S (M.f a)) → (∀ a, S a → S (M.e a)) → ∀ a, S a

def Col (M : Raw D) (c : D → Bool) : Prop :=
  (∀ a, c (M.v a) = c a) ∧ (∀ a, M.A a ↔ c a ≠ c (M.e a)) ∧ c M.r = true

structure IsDisk (M : Raw D) (p : ℕ) : Prop where
  conn : M.Conn
  euler : 2 * (cycleCount M.f + cycleCount M.v) = Nat.card D + 4
  per : minimalPeriod M.f M.r = p
  bd : ∀ a, M.f.SameCycle M.r a → ¬ M.A a
  tri : ∀ a, ¬ M.f.SameCycle M.r a → Tri M.f M.A a
  col : ∃ c : D → Bool, M.Col c

def vol (M : Raw D) : ℕ := cycleCount M.f - 1

def loopRel (M : Raw D) : {a // M.A a} → {a // M.A a} → Prop :=
  fun a b => M.f.SameCycle a.val b.val ∨ M.e a.val = b.val

def loops (M : Raw D) : ℕ := Nat.card (Quot M.loopRel)

/-- Equality of the vertices at two boundary occurrences. -/
def beq (M : Raw D) (s t : ℕ) : Prop := M.v.SameCycle (M.f^[s] M.r) (M.f^[t] M.r)

structure Iso (M : Raw D) (N : Raw D') where
  ψ : D ≃ D'
  f : ∀ a, ψ (M.f a) = N.f (ψ a)
  e : ∀ a, ψ (M.e a) = N.e (ψ a)
  A : ∀ a, M.A a ↔ N.A (ψ a)
  r : ψ M.r = N.r

namespace Iso
variable {M : Raw D} {N : Raw D'} {K : Raw D''}

def refl (M : Raw D) : M.Iso M := ⟨.refl _, fun _ => rfl, fun _ => rfl, fun _ => Iff.rfl, rfl⟩

def symm (i : M.Iso N) : N.Iso M where
  ψ := i.ψ.symm
  f a := by rw [Equiv.symm_apply_eq, i.f, Equiv.apply_symm_apply]
  e a := by rw [Equiv.symm_apply_eq, i.e, Equiv.apply_symm_apply]
  A a := by rw [i.A, Equiv.apply_symm_apply]
  r := by rw [Equiv.symm_apply_eq, i.r]

def trans (i : M.Iso N) (j : N.Iso K) : M.Iso K where
  ψ := i.ψ.trans j.ψ
  f a := by simp only [Equiv.trans_apply, i.f, j.f]
  e a := by simp only [Equiv.trans_apply, i.e, j.e]
  A a := by rw [i.A, j.A]; rfl
  r := by simp only [Equiv.trans_apply, i.r, j.r]

theorem v (i : M.Iso N) (a : D) : i.ψ (M.v a) = N.v (i.ψ a) := by
  rw [Raw.v_apply, Raw.v_apply, i.f, i.e]

theorem iter (i : M.Iso N) (n : ℕ) : i.ψ (M.f^[n] M.r) = N.f^[n] N.r := by
  induction n with
  | zero => exact i.r
  | succ n ih => rw [iterate_succ_apply', iterate_succ_apply', i.f, ih]

variable [Finite D] [Finite D']

theorem vol_eq (i : M.Iso N) : M.vol = N.vol := by
  unfold vol; rw [cycleCount_congr _ _ i.ψ i.f]

theorem loops_eq (i : M.Iso N) : M.loops = N.loops := by
  unfold loops
  refine Nat.card_congr (Quot.congr (i.ψ.subtypeEquiv i.A) fun a b => ?_)
  change _ ↔ (N.f.SameCycle (i.ψ a.val) (i.ψ b.val) ∨ N.e (i.ψ a.val) = i.ψ b.val)
  rw [sameCycle_congr _ _ i.ψ i.f, ← i.e, i.ψ.injective.eq_iff]; rfl

theorem beq_iff (i : M.Iso N) (s t : ℕ) : M.beq s t ↔ N.beq s t := by
  unfold beq
  rw [← i.iter, ← i.iter, sameCycle_congr _ _ i.ψ i.v]

theorem isDisk (i : M.Iso N) {p : ℕ} (h : M.IsDisk p) : N.IsDisk p where
  conn := by
    intro S hr hf he b
    obtain ⟨a, rfl⟩ := i.ψ.surjective b
    exact h.conn (fun a => S (i.ψ a)) (by rw [i.r]; exact hr) (fun a ha => by rw [i.f]; exact hf _ ha)
      (fun a ha => by rw [i.e]; exact he _ ha) a
  euler := by
    rw [← cycleCount_congr _ _ i.ψ i.f, ← cycleCount_congr _ _ i.ψ i.v, h.euler, Nat.card_congr i.ψ]
  per := by rw [← i.r, minimalPeriod_congr _ _ i.ψ i.f, h.per]
  bd := by
    intro b hb
    obtain ⟨a, rfl⟩ := i.ψ.surjective b
    rw [← i.r, sameCycle_congr _ _ i.ψ i.f] at hb
    rw [← i.A]; exact h.bd a hb
  tri := by
    intro b hb
    obtain ⟨a, rfl⟩ := i.ψ.surjective b
    rw [← i.r, sameCycle_congr _ _ i.ψ i.f] at hb
    have := h.tri a hb
    unfold Tri at this ⊢
    simpa only [← i.f, ← i.A, i.ψ.injective.eq_iff] using this
  col := by
    obtain ⟨c, h1, h2, h3⟩ := h.col
    refine ⟨fun b => c (i.ψ.symm b), ?_, ?_, ?_⟩
    · intro b
      obtain ⟨a, rfl⟩ := i.ψ.surjective b
      simp only [← i.v, Equiv.symm_apply_apply, h1]
    · intro b
      obtain ⟨a, rfl⟩ := i.ψ.surjective b
      simp only [← i.e, ← i.A, Equiv.symm_apply_apply, h2]
    · simp only [← i.r, Equiv.symm_apply_apply, h3]
end Iso

/-! Cyclic rerooting on the boundary. -/
def reroot (M : Raw D) (k : ℕ) : Raw D := { M with r := M.f^[k] M.r }

section
variable [Finite D] (M : Raw D)

theorem reroot_iter (k s : ℕ) : (M.reroot k).f^[s] (M.reroot k).r = M.f^[k + s] M.r := by
  change M.f^[s] (M.f^[k] M.r) = _
  rw [← iterate_add_apply, add_comm]

theorem reroot_beq (k s t : ℕ) : (M.reroot k).beq s t ↔ M.beq (k + s) (k + t) := by
  unfold beq
  rw [reroot_iter, reroot_iter]; rfl

theorem beq_mod {p : ℕ} (h : M.IsDisk p) (s t : ℕ) : M.beq s t ↔ M.beq (s % p) (t % p) := by
  unfold beq
  rw [← h.per, iterate_mod_minimalPeriod_eq, iterate_mod_minimalPeriod_eq]

theorem color_boundary {p : ℕ} (h : M.IsDisk p) {c : D → Bool} (hc : M.Col c) (k : ℕ) :
    c (M.f^[k] M.r) = true := by
  induction k with
  | zero => exact hc.2.2
  | succ k ih =>
    rw [iterate_succ_apply']
    have h1 := hc.1 (M.e (M.f^[k] M.r))
    rw [v_apply, M.ee] at h1
    have h2 := h.bd _ (sameCycle_iterate M.f M.r k)
    rw [hc.2.1, not_not] at h2
    rw [h1, ← h2, ih]

theorem reroot_isDisk {p : ℕ} (h : M.IsDisk p) (k : ℕ) : (M.reroot k).IsDisk p where
  conn := by
    intro S hr hf he
    exact h.conn S (closed_sameCycle M.f S hf (sameCycle_iterate M.f M.r k).symm hr) hf he
  euler := h.euler
  per := by
    rw [← h.per]
    exact (minimalPeriod_apply_iterate (M.f.injective.mem_periodicPts _) k)
  bd a ha := h.bd a ((sameCycle_iterate M.f M.r k).trans ha)
  tri a ha := h.tri a fun h' => ha ((sameCycle_iterate M.f M.r k).symm.trans h')
  col := by
    obtain ⟨c, hc⟩ := h.col
    exact ⟨c, hc.1, hc.2.1, M.color_boundary h hc k⟩

theorem reroot_full {p k : ℕ} (h : M.IsDisk p) (hk : k ≤ p) : (M.reroot (p - k)).reroot k = M := by
  have : M.f^[k] (M.f^[p - k] M.r) = M.r := by
    rw [← iterate_add_apply, Nat.add_sub_cancel' hk, ← h.per, iterate_minimalPeriod]
  unfold reroot
  simp only [this]
end

/-- An isomorphism of rerooted maps is one of the original maps. -/
def Iso.ofReroot {M : Raw D} {N : Raw D'} (k : ℕ) (i : (M.reroot k).Iso (N.reroot k)) : M.Iso N where
  ψ := i.ψ
  f := i.f
  e := i.e
  A := i.A
  r := by
    have h : ∀ n (a : D), i.ψ (M.f^[n] a) = N.f^[n] (i.ψ a) := by
      intro n a
      induction n with
      | zero => rfl
      | succ n ih => rw [iterate_succ_apply', iterate_succ_apply', ← ih]; exact i.f _
    have h1 : i.ψ (M.f^[k] M.r) = N.f^[k] N.r := i.r
    rw [h] at h1
    exact N.f.injective.iterate k h1

def Iso.reroot {M : Raw D} {N : Raw D'} (i : M.Iso N) (k : ℕ) : (M.reroot k).Iso (N.reroot k) where
  ψ := i.ψ
  f := i.f
  e := i.e
  A := i.A
  r := i.iter k
end Raw
end CriticalFK.P182
