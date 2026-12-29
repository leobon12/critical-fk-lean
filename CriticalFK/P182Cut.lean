import CriticalFK.P182Glue
import CriticalFK.P182Label

/-! Cutting a disk at two equal boundary occurrences: the same transposition splits
the vertex, the boundary face and, by Euler's inequality, the whole map. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P182
open P73 Equiv Function

namespace Raw
variable {D : Type}

/-- The part of a map on a union of components, with a new root. -/
def sub (M : Raw D) (P : D → Prop) (s : D) (hs : P s) (hf : ∀ x, P (M.f x) ↔ P x)
    (he : ∀ x, P (M.e x) ↔ P x) : Raw {x // P x} where
  f := M.f.subtypePerm hf
  e := M.e.subtypePerm he
  A := fun x => M.A x.val
  r := ⟨s, hs⟩
  ee := fun x => Subtype.ext (M.ee _)
  ne := fun x h => M.ne _ (congrArg Subtype.val h)
  Ae := fun x => M.Ae _

/-- Smallest set which contains `s` and is closed under the two permutations. -/
def Gen (M : Raw D) (s x : D) : Prop :=
  ∀ S : D → Prop, S s → (∀ a, S a → S (M.f a)) → (∀ a, S a → S (M.e a)) → S x

variable (M : Raw D)

theorem gen_self (s : D) : M.Gen s s := fun _ h _ _ => h
theorem gen_f {s x : D} (h : M.Gen s x) : M.Gen s (M.f x) := fun S h1 h2 h3 => h2 _ (h S h1 h2 h3)
theorem gen_e {s x : D} (h : M.Gen s x) : M.Gen s (M.e x) := fun S h1 h2 h3 => h3 _ (h S h1 h2 h3)
theorem gen_trans {s t x : D} (h : M.Gen s t) (h' : M.Gen t x) : M.Gen s x :=
  fun S h1 h2 h3 => h' S (h S h1 h2 h3) h2 h3
theorem gen_e_iff (s x : D) : M.Gen s (M.e x) ↔ M.Gen s x :=
  ⟨fun h => by have := M.gen_e h; rwa [M.ee] at this, M.gen_e⟩

variable [Finite D]
theorem gen_same {s x y : D} (h : M.Gen s x) (hxy : M.f.SameCycle x y) : M.Gen s y :=
  closed_sameCycle M.f (M.Gen s) (fun _ => M.gen_f) hxy h
theorem gen_f_iff (s x : D) : M.Gen s (M.f x) ↔ M.Gen s x :=
  ⟨fun h => M.gen_same h (sameCycle_iterate M.f x 1).symm, M.gen_f⟩

theorem sub_conn (P : D → Prop) (s : D) (hs : P s) (hf : ∀ x, P (M.f x) ↔ P x)
    (he : ∀ x, P (M.e x) ↔ P x) (hP : ∀ x, P x → M.Gen s x) : (M.sub P s hs hf he).Conn := by
  intro S h1 h2 h3 x
  obtain ⟨h, h'⟩ := hP x.val x.property (fun y => ∃ h : P y, S ⟨y, h⟩) ⟨hs, h1⟩
    (fun y ⟨h, h'⟩ => ⟨(hf y).mpr h, h2 _ h'⟩) (fun y ⟨h, h'⟩ => ⟨(he y).mpr h, h3 _ h'⟩)
  exact h'
end Raw

theorem tr_mul_tr {α : Type} (a b : α) (g : Perm α) : tr a b * (tr a b * g) = g := by
  unfold tr; rw [← mul_assoc, swap_mul_self, one_mul]

open Raw in
/-- Every disk with two equal boundary occurrences is a wedge of two disks. -/
theorem exists_cut {D : Type} [Finite D] (M : Raw D) {p d : ℕ} (h : M.IsDisk p)
    (hd : 0 < d) (hdp : d < p) (hb : M.beq 0 d) :
    ∃ (P : D → Prop) (M₁ : Raw {x // P x}) (M₂ : Raw {x // ¬ P x}),
      M₁.IsDisk d ∧ M₂.IsDisk (p - d) ∧ Nonempty ((M₁.glue M₂).Iso M) := by
  let a := M.r
  let b := M.f^[d] M.r
  let g := tr a b * M.f
  have hper := h.per
  have hne : a ≠ b := fun hh => iterate_ne_at_period M.f M.r (i := 0) (j := d)
    (by omega) (by omega) (by omega) hh
  have hvab : M.v.SameCycle a b := hb
  have hfab : M.f.SameCycle a b := sameCycle_iterate _ _ _
  have hgab : ¬ g.SameCycle a b := swap_splits_cycle M.f hne hfab
  have hf : tr a b * g = M.f := tr_mul_tr a b M.f
  have hfx : ∀ x, M.f x = tr a b (g x) := fun x => by rw [← hf]; rfl
  -- the periods
  have hpp : minimalPeriod g a + minimalPeriod g b = p := by
    have := join_period g hgab
    change minimalPeriod (tr a b * g) a = _ at this
    rw [hf] at this; rw [← this]; exact hper
  have hpa : minimalPeriod g a = d := by
    have h1 := join_turn g hgab
    change (tr a b * g)^[_] a = b at h1
    rw [hf] at h1
    have h2 := period_pos g b
    by_contra hnn
    exact iterate_ne_at_period M.f M.r (i := minimalPeriod g a) (j := d)
      (by omega) (by omega) hnn h1
  -- the cut map
  let N : Raw D := { M with f := g }
  have hw : N.v = tr a b * M.v := by change tr a b * M.f * M.e = _; rw [mul_assoc]; rfl
  have hwab : ¬ N.v.SameCycle a b := by rw [hw]; exact swap_splits_cycle M.v hne hvab
  have hcg : cycleCount g = cycleCount M.f + 1 := cycleCount_swap_split M.f a b hne hfab
  have hcw : cycleCount N.v = cycleCount M.v + 1 := by
    rw [hw]; exact cycleCount_swap_split M.v a b hne hvab
  have hcover : ∀ x, N.Gen a x ∨ N.Gen b x := by
    refine h.conn _ (Or.inl (N.gen_self a)) (fun x hx => ?_)
      (fun x hx => hx.imp N.gen_e N.gen_e)
    rw [hfx]
    by_cases h1 : g x = a
    · rw [h1, tr_left]; exact Or.inr (N.gen_self b)
    by_cases h2 : g x = b
    · rw [h2, tr_right]; exact Or.inl (N.gen_self a)
    rw [tr_ne h1 h2]; exact hx.imp N.gen_f N.gen_f
  have hPb : ¬ N.Gen a b := by
    intro hab
    have hN : N.Conn := fun S h1 h2 h3 x =>
      ((hcover x).elim id (N.gen_trans hab)) S h1 h2 h3
    have h1 := euler_le N hN
    have h2 := h.euler
    change 2 * (cycleCount g + _) ≤ _ at h1
    omega
  let P := N.Gen a
  have hnf : ∀ x, ¬ P (N.f x) ↔ ¬ P x := fun x => not_congr (N.gen_f_iff a x)
  have hne' : ∀ x, ¬ P (N.e x) ↔ ¬ P x := fun x => not_congr (N.gen_e_iff a x)
  let M₁ := N.sub P a (N.gen_self a) (N.gen_f_iff a) (N.gen_e_iff a)
  let M₂ := N.sub (fun x => ¬ P x) b hPb hnf hne'
  let ψ : {x // P x} ⊕ {x // ¬ P x} ≃ D := Equiv.sumCompl P
  have hψf : ∀ x, ψ (sumP M₁.f M₂.f x) = g (ψ x) := by rintro (x | x) <;> rfl
  have hψv : ∀ x, ψ (sumP M₁.v M₂.v x) = N.v (ψ x) := by rintro (x | x) <;> rfl
  have hc1 : M₁.Conn := N.sub_conn P a _ _ _ (fun _ hx => hx)
  have hc2 : M₂.Conn := N.sub_conn _ b _ _ _ (fun x hx => (hcover x).resolve_left hx)
  have hcard : Nat.card D = Nat.card {x // P x} + Nat.card {x // ¬ P x} := by
    rw [← Nat.card_congr ψ, Nat.card_sum]
  have hcf : cycleCount g = cycleCount M₁.f + cycleCount M₂.f := by
    rw [← cycleCount_sum, cycleCount_congr _ _ ψ hψf]
  have hcv : cycleCount N.v = cycleCount M₁.v + cycleCount M₂.v := by
    rw [← cycleCount_sum, cycleCount_congr _ _ ψ hψv]
  have he1 := euler_le M₁ hc1
  have he2 := euler_le M₂ hc2
  have he := h.euler
  have hs1 : ∀ x y, M₁.f.SameCycle x y ↔ g.SameCycle x.val y.val := fun x y => by
    rw [← sum_same_ll M₁.f M₂.f, ← sameCycle_congr _ _ ψ hψf]; rfl
  have hs2 : ∀ x y, M₂.f.SameCycle x y ↔ g.SameCycle x.val y.val := fun x y => by
    rw [← sum_same_rr M₁.f M₂.f, ← sameCycle_congr _ _ ψ hψf]; rfl
  have hfs : ∀ x y, M.f.SameCycle x y ↔ g.SameCycle x y ∨
      (g.SameCycle a x ∧ g.SameCycle b y) ∨ (g.SameCycle b x ∧ g.SameCycle a y) := by
    intro x y
    have := swap_sameCycle_iff g a b x y hgab
    change (tr a b * g).SameCycle x y ↔ _ at this
    rwa [hf] at this
  have hbdry : ∀ x, M.f.SameCycle a x ↔ g.SameCycle a x ∨ g.SameCycle b x := by
    intro x
    rw [hfs]
    constructor
    · rintro (h | h | h)
      · exact Or.inl h
      · exact Or.inr h.2
      · exact Or.inl h.2
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨.rfl, h⟩)
  have htri : ∀ x, ¬ M.f.SameCycle a x → Tri g M.A x := by
    intro x hx
    have hgf : ∀ y, ¬ M.f.SameCycle a y → g y = M.f y := by
      intro y hy
      have hy' : ¬ M.f.SameCycle a (M.f y) := fun h => hy (h.trans (sameCycle_iterate M.f y 1).symm)
      exact tr_ne (fun hh => hy' (hh ▸ .rfl)) (fun hh => hy' (hh ▸ hfab))
    have h1 : ¬ M.f.SameCycle a (M.f x) := fun h => hx (h.trans (sameCycle_iterate M.f x 1).symm)
    have h2 : ¬ M.f.SameCycle a (M.f (M.f x)) := fun h => hx (h.trans (sameCycle_iterate M.f x 2).symm)
    have := h.tri x hx
    unfold Tri at this ⊢
    rwa [hgf x hx, hgf _ h1, hgf _ h2]
  obtain ⟨c, hcol1, hcol2, hcol3⟩ := h.col
  have hcb : c b = true := (cycle_invariant M.v c hcol1 hvab).symm.trans hcol3
  have hcN : ∀ x, c (N.v x) = c x := fun x => by
    rw [hw]; exact (tr_invariant c a b _ (hcol3.trans hcb.symm)).trans (hcol1 x)
  refine ⟨P, M₁, M₂, ⟨hc1, by omega, ?_, ?_, ?_, ?_⟩, ⟨hc2, by omega, ?_, ?_, ?_, ?_⟩, ⟨?_⟩⟩
  · rw [← hpa, ← sum_period_inl M₁.f M₂.f, ← minimalPeriod_congr _ _ ψ hψf]; rfl
  · intro x hx
    exact h.bd x.val ((hbdry _).mpr (Or.inl ((hs1 _ _).mp hx)))
  · intro x hx
    have hx' : ¬ M.f.SameCycle a x.val := fun hh => ((hbdry _).mp hh).elim
      (fun h1 => hx ((hs1 _ _).mpr h1)) (fun h1 => hPb (N.gen_same x.property h1.symm))
    have := htri _ hx'
    exact ⟨Subtype.ext this.1, this.2⟩
  · exact ⟨fun x => c x.val, fun x => hcN x.val, fun x => hcol2 x.val, hcol3⟩
  · have : minimalPeriod g b = p - d := by omega
    rw [← this, ← sum_period_inr M₁.f M₂.f, ← minimalPeriod_congr _ _ ψ hψf]; rfl
  · intro x hx
    exact h.bd x.val ((hbdry _).mpr (Or.inr ((hs2 _ _).mp hx)))
  · intro x hx
    have hx' : ¬ M.f.SameCycle a x.val := fun hh => ((hbdry _).mp hh).elim
      (fun h1 => x.property (N.gen_same (N.gen_self a) h1)) (fun h1 => hx ((hs2 _ _).mpr h1))
    have := htri _ hx'
    exact ⟨Subtype.ext this.1, this.2⟩
  · exact ⟨fun x => c x.val, fun x => hcN x.val, fun x => hcol2 x.val, hcb⟩
  · refine ⟨ψ, fun x => ?_, ?_, ?_, rfl⟩
    · change ψ (tr _ _ (sumP M₁.f M₂.f x)) = _
      rw [map_tr, hψf, hfx]; rfl
    · rintro (x | x) <;> rfl
    · rintro (x | x) <;> rfl
end CriticalFK.P182
