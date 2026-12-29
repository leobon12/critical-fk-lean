import CriticalFK.P84Words
import CriticalFK.P84Shape

/-! Uniform data of a disk, including the point disk, and gluing two disks
into an abstract colored sphere. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P84
open Equiv ST1 S03 RingData

def dA {k : ℕ} (D : Disk k) : Perm (DiskDart D) :=
  match D with
  | .inl _ => Equiv.refl _
  | .inr T => edgeFlip T.1

def dP {k : ℕ} (D : Disk k) : Perm (DiskDart D) :=
  match D with
  | .inl _ => Equiv.refl _
  | .inr T => faceRotation (representative T.2.val).1.val

theorem dA_apply {k : ℕ} (D : Disk k) (x : DiskDart D) : dA D x = diskFlip D x := by
  cases D
  · exact Fin.elim0 x
  · rfl

theorem dP_apply {k : ℕ} (D : Disk k) (x : DiskDart D) : dP D x = diskNext D x := by
  cases D
  · exact Fin.elim0 x
  · rfl

instance {k : ℕ} (D : Disk k) : Fintype (DiskDart D) :=
  match D with
  | .inl _ => inferInstanceAs (Fintype (Fin 0))
  | .inr T => inferInstanceAs (Fintype (Dart T.1))

theorem disk_cases {k : ℕ} (D : Disk k) : (k = 0 ∧ IsEmpty (DiskDart D)) ∨
    ∃ r c, ADisk k (dA D) (dP D) (diskCrossed D) r c ∧
      ∀ i, boundaryDart D i = some ((dP D)^[i] r) := by
  cases D with
  | inl u => exact Or.inl ⟨u.2, inferInstanceAs (IsEmpty (Fin 0))⟩
  | inr T =>
    obtain ⟨c, hc⟩ := disk_abs T
    exact Or.inr ⟨root T.1, c, hc, fun _ => rfl⟩

theorem disk_euler {k : ℕ} (D : Disk k) :
    2 * (cyc (dP D) + cyc (rot (dA D) (dP D))) = Nat.card (DiskDart D) + 4 * one (0 < k) := by
  rcases disk_cases D with ⟨h0, h⟩ | ⟨r, c, h, -⟩
  · have h1 := cyc_le (dP D)
    have h2 := cyc_le (rot (dA D) (dP D))
    rw [Nat.card_of_isEmpty] at *
    rw [one_neg (by omega)]
    omega
  · rw [one_pos h.pos]; exact h.euler

theorem disk_color {k : ℕ} (D : Disk k) : ∃ c, Col (dA D) (dP D) (diskCrossed D) c ∧
    ∀ i x, boundaryDart D i = some x → c x = true ∧ ¬ diskCrossed D x := by
  rcases disk_cases D with ⟨h0, h⟩ | ⟨r, c, h, hb⟩
  · exact ⟨fun _ => true, ⟨fun x => isEmptyElim x, fun x => isEmptyElim x⟩, fun _ x => isEmptyElim x⟩
  · refine ⟨c, h.col, fun i x hx => ?_⟩
    rw [hb] at hx
    cases hx
    have : (dP D).SameCycle r ((dP D)^[i] r) := ⟨i, by rw [zpow_natCast, Perm.coe_pow]⟩
    exact ⟨h.bdc _ this, h.bdx _ this⟩

theorem disk_lists {k l : ℕ} (hkl : 0 < k + l) (D : Disk k) (E : Disk l) :
    ∃ β γ : ℕ → DiskDart D ⊕ DiskDart E, Lists k l (Equiv.sumCongr (dP D) (dP E)) β γ ∧
      (0 < k → ∀ i, (boundaryDart D i).map Sum.inl = some (β i)) ∧
      (0 < l → ∀ i, (boundaryDart E i).map Sum.inr = some (γ i)) := by
  have hper : ∀ {j : ℕ} {F : Disk j} {r c}, ADisk j (dA F) (dP F) (diskCrossed F) r c →
      (∀ n, (dP F)^[n+j] r = (dP F)^[n] r) ∧
      (∀ n < j, ∀ n' < j, (dP F)^[n] r = (dP F)^[n'] r → n = n') := by
    intro j F r c h
    constructor
    · intro n
      rw [Function.iterate_add_apply]
      congr 1
      have := Function.iterate_minimalPeriod (f := dP F) (x := r)
      rwa [h.per] at this
    · intro n hn n' hn' he
      rw [← h.per] at hn hn'
      exact Function.iterate_injOn_Iio_minimalPeriod hn hn' he
  rcases disk_cases D with ⟨h0, h⟩ | ⟨r, c, h, hb⟩ <;>
    rcases disk_cases E with ⟨h0', h'⟩ | ⟨r', c', h', hb'⟩
  · omega
  · obtain ⟨p1, p2⟩ := hper h'
    refine ⟨fun _ => .inr r', fun n => .inr ((dP E)^[n] r'), ⟨fun hk => by omega, fun _ => rfl,
      fun _ _ => rfl, fun n hn => by omega, fun _ n => ?_, fun n => congrArg _ (p1 n),
      fun hl => by have := h'.pos; omega, fun n hn n' hn' he => p2 n hn n' hn' (Sum.inr.inj he),
      fun hk => by omega⟩, fun hk => by omega, fun _ i => by rw [hb']; rfl⟩
    exact congrArg Sum.inr (Function.iterate_succ_apply' _ _ _).symm
  · obtain ⟨p1, p2⟩ := hper h
    refine ⟨fun n => .inl ((dP D)^[n] r), fun _ => .inl r, ⟨fun _ n => ?_, fun n => congrArg _ (p1 n),
      fun hl => by have := h.pos; omega, fun n hn n' hn' he => p2 n hn n' hn' (Sum.inl.inj he),
      fun hk => by omega, fun _ => rfl, fun _ _ => rfl, fun n hn => by omega,
      fun _ hk => by omega⟩, fun _ i => by rw [hb]; rfl, fun hk => by omega⟩
    exact congrArg Sum.inl (Function.iterate_succ_apply' _ _ _).symm
  · obtain ⟨p1, p2⟩ := hper h
    obtain ⟨p3, p4⟩ := hper h'
    refine ⟨fun n => .inl ((dP D)^[n] r), fun n => .inr ((dP E)^[n] r'),
      ⟨fun _ n => ?_, fun n => congrArg _ (p1 n),
      fun hl => by have := h.pos; omega, fun n hn n' hn' he => p2 n hn n' hn' (Sum.inl.inj he),
      fun _ n => ?_, fun n => congrArg _ (p3 n),
      fun hl => by have := h'.pos; omega, fun n hn n' hn' he => p4 n hn n' hn' (Sum.inr.inj he),
      fun _ _ _ _ he => by cases he⟩, fun _ i => by rw [hb]; rfl, fun _ i => by rw [hb']; rfl⟩
    · exact congrArg Sum.inl (Function.iterate_succ_apply' _ _ _).symm
    · exact congrArg Sum.inr (Function.iterate_succ_apply' _ _ _).symm

/-- The abstract ring gluing whose permutations are `ringFlip` and `ringNext`. -/
theorem glue_exists {k l : ℕ} (hkl : 0 < k + l) (w : RingWord k l) (D : Disk k) (E : Disk l) :
    ∃ G : RingData (DiskDart D ⊕ DiskDart E) (Fin (k+l)),
      G.a = Equiv.sumCongr (dA D) (dA E) ∧ G.p = Equiv.sumCongr (dP D) (dP E) ∧
      G.w = w.val ∧ G.s = cycP (k+l) ∧
      (∀ i, ringBase w D E i = some (.inl (G.base i))) ∧
      (∀ y, G.gFlip y = ringFlip D E y) ∧ (∀ y, G.gNext y = ringNext w D E y) := by
  obtain ⟨β, γ, h, h1, h2⟩ := disk_lists hkl D E
  let G := wordRing w (Equiv.sumCongr (dA D) (dA E)) (Equiv.sumCongr (dP D) (dP E)) β γ h
  have hb : ∀ i, ringBase w D E i = some (.inl (G.base i)) := by
    intro i
    have hG : G.base i = if w.val i then β (rk w.val i.val true)
      else γ ((l - rk w.val i.val false) % l) := rfl
    rw [hG]
    unfold ringBase
    cases hw : w.val i
    · have := h2 ((word_red w).mp ⟨i, hw⟩) ((l - rk w.val i.val false) % l)
      simp only [Bool.false_eq_true, ↓reduceIte]
      change ((boundaryDart E ((l - rk w.val i.val false) % l)).map _) = _
      rw [← Option.map_map, this]; rfl
    · have := h1 ((word_blue w).mp ⟨i, hw⟩) (rk w.val i.val true)
      simp only [↓reduceIte]
      change ((boundaryDart D (rk w.val i.val true)).map _) = _
      rw [← Option.map_map, this]; rfl
  refine ⟨G, rfl, rfl, rfl, rfl, hb, ?_, ?_⟩
  · rintro ((x | x) | ⟨i, _ | _⟩)
    · exact congrArg (fun z => Sum.inl (Sum.inl z)) (dA_apply D x)
    · exact congrArg (fun z => Sum.inl (Sum.inr z)) (dA_apply E x)
    · rfl
    · rfl
  · rintro (x | ⟨i, b⟩)
    · by_cases hx : ∃ i, G.base i = x
      · obtain ⟨i, rfl⟩ := hx
        rw [G.gNext_base]
        have H : ∃ j, ringBase w D E j = some (.inl (G.base i)) := ⟨i, hb i⟩
        have he : H.choose = i := by
          have := H.choose_spec
          rw [hb] at this
          exact G.inj (Sum.inl.inj (Option.some.inj this))
        unfold ringNext
        simp only
        rw [dite_eq_left H, he]; rfl
      · rw [G.gNext_out x (fun i hi => hx ⟨i, hi⟩)]
        have H : ¬ ∃ j, ringBase w D E j = some (.inl x) := by
          rintro ⟨j, hj⟩
          rw [hb] at hj
          exact hx ⟨j, Sum.inl.inj (Option.some.inj hj)⟩
        unfold ringNext
        simp only
        rw [dite_eq_right H]
        rcases x with x | x
        · exact congrArg (fun z => Sum.inl (Sum.inl z)) (dP_apply D x)
        · exact congrArg (fun z => Sum.inl (Sum.inr z)) (dP_apply E x)
    · by_cases hc : b = w.val i
      · subst hc
        exact (G.gNext_same i).trans (ite_eq_left rfl).symm
      · have hb' : b = !w.val i := by revert hc; cases b <;> cases w.val i <;> simp
        subst hb'
        refine (G.gNext_diff i).trans ?_
        change _ = if (!w.val i) = w.val i then _ else (ringBase w D E i).getD _
        rw [ite_eq_right hc, hb]; rfl

#print axioms glue_exists
end CriticalFK.P84
