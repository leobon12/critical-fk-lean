import CriticalFK.P1492Two

/-! P1492: the triangle behind every slot of the second walk: a copy, near, or far. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1492
open I01 S03 ST1 P490 P506 P1487

variable {n n' : ℕ+} {M : ST1.Decorated n} {M' : ST1.Decorated n'}
  {W W' : ℕ} {S C : ℕ → EmbeddedDisk M} {g : ℕ → F14.Step} {h f : ℕ → ℤ}
  {S' C' : ℕ → EmbeddedDisk M'} {g' : ℕ → F14.Step} {h' f' : ℕ → ℤ}
  {w : Walk M W S C g h f} {w' : Walk M' W' S' C' g' h' f'} {a a' n₁ c n₂ : ℕ} {l l' r r' β ζ : ℤ} {Win : ℤ → Prop} {δ : ℤ}
  {near far : Set (FlagSphere M.1.val)}

/-- Slots of the retained labels. -/
def LP (S : ℕ → EmbeddedDisk M) (h : ℕ → ℤ) (S' : ℕ → EmbeddedDisk M') (h' : ℕ → ℤ) (l l' r r' : ℤ) (u u' : ℕ) (L : ℤ)
    (s : TutteSide M) (s' : TutteSide M') : Prop :=
  ∃ i i' : ℕ, i < (S u).filling.1 ∧ i' < (S' u').filling.1 ∧ sd (S u) i = some s ∧ sd (S' u') i' = some s' ∧ L = h u - i ∧
    (l ≤ L ∧ h' u' - i' - l' = L - l ∨ L < r ∧ h' u' - i' - r' = L - r)

section
variable (S S' W' h' a a' n₁ c n₂ Win δ)
/-- The retained times. -/
def Ret (u u' : ℕ) : Prop := (∃ i < n₁, u = a + i ∧ u' = a' + i) ∨ ∃ i < n₂, u = a + n₁ + c + i ∧ u' = a' + n₁ + c + i

/-- The copy of a rim triangle over the window. -/
def CapRel (h : ℕ → ℤ) (u : Flag n) (u' : Flag n') : Prop :=
  .inl u ∉ range (S 0).dart ∧ .inl u' ∉ range (S' 0).dart ∧ Sim M M' u u' ∧
    ∃ L, Win L ∧ sd (S 0) (h 0 - L).toNat = some (bs M u) ∧ sd (S' 0) (h' 0 - (L+δ)).toNat = some (bs M' u')

def Rel (h : ℕ → ℤ) (R : ℕ → TutteSide M → TutteSide M' → Prop) (u : Flag n) (u' : Flag n') : Prop :=
  (∃ x x', Ret a a' n₁ c n₂ x x' ∧ R x (.inl u) (.inl u')) ∨ CapRel S S' h' Win δ h u u'

def GapF (t : Flag n') : Prop := ∃ x, a' + n₁ ≤ x ∧ x < a' + n₁ + c ∧ Own (S' x) (S' (x+1)) t

def OutF (t : Flag n') : Prop := (∃ x, (x < a' ∨ a' + n₁ + c + n₂ ≤ x ∧ x < W') ∧ Own (S' x) (S' (x+1)) t) ∨
  .inl t ∈ range (S' W').dart ∨ .inl t ∉ range (S' 0).dart ∧
    ∃ i < (S' 0).filling.1, sd (S' 0) i = some (bs M' t) ∧ ∀ L, Win L → h' 0 - i ≠ L + δ
end

/-- Triangles over two sides. -/
def TR (rel : Flag n → Flag n' → Prop) (s : TutteSide M) (s' : TutteSide M') : Prop := ∃ t t', rel t t' ∧ bs M t = s ∧ bs M' t' = s'

/-- The triangle over `s'` is omitted of the given kind, or it is the copy of one over a side in `A`. -/
def Cls (A : Set (FlagSphere M.1.val)) (rel : Flag n → Flag n' → Prop) (G : Flag n' → Prop) (s' : TutteSide M') : Prop :=
  (∃ t', bs M' t' = s' ∧ G t') ∨ ∃ s, TR rel s s' ∧ tutteSideTrace M s ⊆ A

/-- A slot with its partner. -/
def V (near far : Set (FlagSphere M.1.val)) (rel : Flag n → Flag n' → Prop) (G O : Flag n' → Prop) (s : TutteSide M) (s' : TutteSide M') : Prop :=
  TR rel s s' ∨ (tutteSideTrace M s ⊆ near ∧ Cls near rel G s') ∨ (tutteSideTrace M s ⊆ far ∧ Cls far rel O s')

theorem apart {near far : Set (FlagSphere M.1.val)} (hd : Disjoint near far) {s : TutteSide M} (h1 : tutteSideTrace M s ⊆ near) (h2 : tutteSideTrace M s ⊆ far) : False :=
  let ⟨_, hx⟩ := trace_nonempty s; disjoint_left.1 hd (h1 hx) (h2 hx)

theorem V.toNear {rel : Flag n → Flag n' → Prop} {G O : Flag n' → Prop} (hd : Disjoint near far) {s} {s' : TutteSide M'} (h : V near far rel G O s s')
    (h1 : tutteSideTrace M s ⊆ near) : Cls near rel G s' := by
  rcases h with h | h | h
  · exact .inr ⟨s, h, h1⟩
  · exact h.2
  · exact (apart hd h1 h.1).elim

theorem V.toFar {rel : Flag n → Flag n' → Prop} {G O : Flag n' → Prop} (hd : Disjoint near far) {s} {s' : TutteSide M'} (h : V near far rel G O s s')
    (h1 : tutteSideTrace M s ⊆ far) : Cls far rel O s' := by
  rcases h with h | h | h
  · exact .inr ⟨s, h, h1⟩
  · exact (apart hd h.1 h1).elim
  · exact h.2

/-- A slot of a later polygon which has a label in the middle does not leave the polygon. -/
theorem Walk.stays {W : ℕ} {S C : ℕ → EmbeddedDisk M} {g : ℕ → F14.Step} {h f : ℕ → ℤ} (w : Walk M W S C g h f) {x i : ℕ} {s} (hx : x < W)
    (hs : sd (S x) i = some s) (h0 : f x ≤ h x - i ∧ h x - i < h x) (h1 : f (x+1) ≤ h x - i ∧ h x - i < h (x+1)) : s ∈ range (S (x+1)).dart := by
  have := w.persist (u := x) (v := x+1) (by omega) hx (L := h x - i) fun y h2 h3 => by
    obtain rfl | rfl : y = x ∨ y = x+1 := by omega
    exacts [h0, h1]
  rw [show (h x - (h x - i)).toNat = i by omega, hs] at this
  exact sd_mem this

theorem Walk.blues {W : ℕ} {S C : ℕ → EmbeddedDisk M} {g : ℕ → F14.Step} {h f : ℕ → ℤ} (w : Walk M W S C g h f) (x : ℕ) :
    x ≤ W → (S x).blue = (S 0).blue := by
  induction x with
  | zero => intro _; rfl
  | succ x ih => exact fun hx => (step_blue (w.geo x (by omega)) (w.step x hx)).trans (ih (by omega))

variable (H : Two w w' a a' n₁ c n₂ l l' r r' β ζ Win δ near far)
include H

namespace Two

/-- The relation of the retained steps. -/
theorem par_exists : ∃ R : ℕ → TutteSide M → TutteSide M' → Prop, ∀ x x', Ret a a' n₁ c n₂ x x' →
    Par (S x) (S (x+1)) (S' x') (S' (x'+1)) (h x - l).toNat (r - f x).toNat (h (x+1) - l).toNat (r - f (x+1)).toNat (R x) := by
  have key : ∀ x, ∃ R : TutteSide M → TutteSide M' → Prop, ∀ x', Ret a a' n₁ c n₂ x x' →
      Par (S x) (S (x+1)) (S' x') (S' (x'+1)) (h x - l).toNat (r - f x).toNat (h (x+1) - l).toNat (r - f (x+1)).toNat R := by
    intro x
    by_cases hx : ∃ x', Ret a a' n₁ c n₂ x x'
    swap
    · exact ⟨fun _ _ => False, fun x' h => (hx ⟨x', h⟩).elim⟩
    obtain ⟨x', hx'⟩ := hx
    have uq : ∀ y, Ret a a' n₁ c n₂ x y → y = x' := by
      rintro y (⟨i, hi, e1, e2⟩ | ⟨i, hi, e1, e2⟩) <;> rcases hx' with ⟨j, hj, e3, e4⟩ | ⟨j, hj, e3, e4⟩ <;> omega
    have l1 := H.len
    have l2 := H.len'
    have l3 := H.sep
    have l4 := H.sep'
    obtain ⟨hW, hW', hg, hC, b1, b2⟩ : x < W ∧ x' < W' ∧ g' x' = g x ∧ (C x).filling = (C' x').filling ∧
        (h' x' - l' = h x - l ∧ f' x' - r' = f x - r ∧ l ≤ h x ∧ f x ≤ r) ∧ (l ≤ h (x+1) ∧ f (x+1) ≤ r) := by
      rcases hx' with ⟨i, hi, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩
      · exact ⟨by omega, by omega, (H.step₁ i hi).1, (H.step₁ i hi).2, H.lab₁ i hi.le, (H.lab₁ (i+1) hi).2.2⟩
      · exact ⟨by omega, by omega, (H.step₂ i hi).1, (H.step₂ i hi).2, H.lab₂ i hi.le, (H.lab₂ (i+1) hi).2.2⟩
    have p1 := w.per x hW.le
    have p2 := w'.per x' hW'.le
    have q1 := w.hs x hW
    have q2 := w.fs x hW
    obtain ⟨⟨R, hR⟩, -⟩ := step_par (l := (h x - l).toNat) (r := (r - f x).toNat) (l₁ := (h (x+1) - l).toNat) (r₁ := (r - f (x+1)).toNat)
      (w.geo x hW.le) (w'.geo x' hW'.le) (w.step x hW) (hg ▸ w'.step x' hW') hC
      ((w.blues x hW.le).trans (H.blue.trans (w'.blues x' hW'.le).symm)) (by omega) (by omega)
      (by change _ = _ + lft (g x); omega) (by omega)
    exact ⟨R, fun y hy => uq y hy ▸ hR⟩
  exact ⟨fun x => (key x).choose, fun x x' hx => (key x).choose_spec x' hx⟩

end Two

end CriticalFK.P1492
