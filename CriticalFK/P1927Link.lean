import CriticalFK.P1488Names
import CriticalFK.P1492Ring

/-! P1927: the names of `P1488` and the pieces of `P1492`. The links of a ring are determined by the polygon and the word;
the numbered darts of two children with one filling are the pairs of `P1492.RC`. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1927
open I01 S03 ST1 P490 P506 P1487 P1492 P1488

variable {n n' : ℕ+} {M : ST1.Decorated n} {M' : ST1.Decorated n'}

/-- The part of `FaceAt` which determines the links. -/
structure Chain (T : EmbeddedDisk M) (w : List Bool) (rt : TutteSide M) (lk : Fin w.length × Bool → TutteSide M) : Prop where
  root : (sd T 0).map (tutteFlip M) = some rt
  flip1 : ∀ i, tutteFlip M (lk (i, true)) = lk (cyclicNext i, false)
  next : ∀ i, tutteNext M (lk (i, w[i])) = lk (i, !w[i])
  base0 : ∀ i, w[i] = true → ct w true i.val = 0 → tutteNext M (lk (i, !w[i])) = rt

theorem FaceAt.chain {T C E : EmbeddedDisk M} {k : ℕ} {w : List Bool} {rt : Bool → TutteSide M} {lk : Fin w.length × Bool → TutteSide M}
    (h : FaceAt T C E k w rt lk) : Chain T w (rt true) lk :=
  ⟨by rw [h.root.zero, Option.map_some, h.root.flip]; rfl, h.flip1, h.next, h.base0⟩

theorem next_inj {s t : TutteSide M} (h : tutteNext M s = tutteNext M t) : s = t := (P70.tutteNextPerm M).injective h

theorem Chain.unique {T : EmbeddedDisk M} {w : List Bool} {rt rt₂ : TutteSide M} {lk lk₂ : Fin w.length × Bool → TutteSide M}
    (h : Chain T w rt lk) (h₂ : Chain T w rt₂ lk₂) (h0 : 0 < ct w true w.length) : lk = lk₂ := by
  obtain rfl : rt = rt₂ := Option.some.inj (h.root.symm.trans h₂.root)
  have one : ∀ i, lk (i, !w[i]) = lk₂ (i, !w[i]) → ∀ b, lk (i,b) = lk₂ (i,b) := by
    intro i hi b
    by_cases hb : b = w[i]
    · subst hb; exact next_inj ((h.next i).trans (hi.trans (h₂.next i).symm))
    · obtain rfl : b = !w[i] := by revert hb; cases b <;> cases w[i] <;> simp
      exact hi
  have step : ∀ i, (∀ b, lk (i,b) = lk₂ (i,b)) → ∀ b, lk (cyclicNext i, b) = lk₂ (cyclicNext i, b) := by
    intro i hi
    have h1 : lk (cyclicNext i, false) = lk₂ (cyclicNext i, false) := by rw [← h.flip1, ← h₂.flip1, hi]
    refine one _ ?_
    cases hw : w[cyclicNext i]
    · have a := h.next (cyclicNext i)
      have b := h₂.next (cyclicNext i)
      rw [hw] at a b
      rw [← a, ← b, h1]
    · exact h1
  obtain ⟨i, hi, hc⟩ := ct_surj h0
  have start := one i (next_inj ((h.base0 i hi hc).trans (h₂.base0 i hi hc).symm))
  have all : ∀ m : ℕ, ∀ b, lk (cyclicNext^[m] i, b) = lk₂ (cyclicNext^[m] i, b) := by
    intro m
    induction m with
    | zero => exact start
    | succ m ih => rw [Function.iterate_succ_apply']; exact step _ ih
  have val : ∀ m : ℕ, (cyclicNext^[m] i).val = (i.val + m) % w.length := by
    intro m
    induction m with
    | zero => simp [Nat.mod_eq_of_lt i.2]
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      change ((cyclicNext^[m] i).val + 1) % w.length = _
      rw [ih, Nat.mod_add_mod, Nat.add_assoc]
  funext ⟨j, b⟩
  have hj : cyclicNext^[j.val + w.length - i.val] i = j := by
    apply Fin.ext
    rw [val, show i.val + (j.val + w.length - i.val) = j.val + w.length by have := i.2; omega, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
  have := all (j.val + w.length - i.val) b
  rwa [hj] at this

/-- A ring flag is a link. -/
theorem ringFlag_iff {T C E : EmbeddedDisk M} {side : F14.Side} {runs : List ℕ} (hT : DiskGeometry T) (hm : EmbeddedFaceModel T C E side runs)
    {k : ℕ} {rt : Bool → TutteSide M} {lk : Fin (runWord side runs).length × Bool → TutteSide M} {E₀ : EmbeddedDisk M}
    (h : FaceAt T C E₀ k (runWord side runs) rt lk) {i : ℕ} {b : Bool} {u : Flag n} :
    P1488.RingFlag T C side runs i b u ↔ ∃ hi : i < (runWord side runs).length, lk (⟨i,hi⟩, b) = .inl u := by
  have h0 : 0 < ct (runWord side runs) true (runWord side runs).length := by rw [h.countT]; exact h.one
  have key : ∀ (E₁ : EmbeddedDisk M) (f : FaceDart C.filling.2 E₁.filling.2 (runWord side runs).length ≃ DiskDart T.filling.2),
      ActiveModel T.rootState (faceFlip C.filling.2 E₁.filling.2) (faceNext C.filling.2 E₁.filling.2 (runWord side runs))
        (faceCrossed C.filling.2 E₁.filling.2) (.inl (.inr false)) f → (fun y => T.dart (f (.inr y))) = lk := by
    intro E₁ f hj
    have hj' := P1284.active_join hT.injective hj
    have hp : 0 < T.filling.1 := pos_of_dart (f (.inl (.inr false)))
    have hlk : ∀ y, ∃ t, T.dart (f (.inr y)) = .inl t := fun y => (hT.crossed _).1 ((hj'.2.2.1 (.inr y)).1 trivial)
    have hnx : ∀ y, tutteNext M (T.dart (f (.inr y))) = T.dart (f (faceNext C.filling.2 E₁.filling.2 (runWord side runs) (.inr y))) := by
      intro y
      have h1 : f (faceNext C.filling.2 E₁.filling.2 (runWord side runs) (.inr y)) = diskNext T.filling.2 (f (.inr y)) := hj'.2.1 (.inr y)
      rw [h1]
      refine (hT.next _ ((P1284.not_slot_iff _).1 fun hs => ?_)).symm
      exact hs.uncrossed ((hT.crossed _).2 (hlk y))
    have hfl : ∀ a, tutteFlip M (T.dart (f a)) = T.dart (f (faceFlip C.filling.2 E₁.filling.2 a)) := by
      intro a
      have h1 : f (faceFlip C.filling.2 E₁.filling.2 a) = diskFlip T.filling.2 (f a) := hj'.1 a
      rw [h1, hT.flip]
    refine Chain.unique (rt := T.dart (f (.inl (.inr true)))) (rt₂ := rt true) ⟨?_, fun i => hfl _, fun i => ?_, fun i h1 h2 => ?_⟩ (FaceAt.chain h) h0
    · rw [sd_some (hj'.2.2.2 0 hp)]; exact congrArg some (hfl _)
    · simp only [hnx, next_ring, ite_true]
    · simp only [hnx]
      rw [next_ring, ite_eq_right (by simp), ring_base_true h1, ite_eq_left h2]; rfl
  constructor
  · rintro ⟨E₁, f, hi, -, hj, -, hu⟩
    exact ⟨hi, by rw [← key E₁ f hj]; exact hu⟩
  · rintro ⟨hi, hu⟩
    obtain ⟨-, -, hper, e, hj, hd, -⟩ := hm
    exact ⟨E, e, hi, hper, hj, hd, by rw [← key E e hj] at hu; exact hu⟩

/-! ### Children -/

theorem dartNo_all (F : S08.Filling) (a : DiskDart F.2) : ∃ m < Nat.card (DiskDart F.2), dartNo F m = some a := by
  have : Finite (DiskDart F.2) := by
    rcases F with ⟨p, D | D⟩
    · exact inferInstanceAs (Finite (Fin 0))
    · exact inferInstanceAs (Finite (Dart D.1))
  have h : ∃ f : ℕ → Option (DiskDart F.2), ∀ a, ∃ k < Nat.card (DiskDart F.2), f k = some a := by
    let e := Finite.equivFin (DiskDart F.2)
    refine ⟨fun k => if h : k < Nat.card (DiskDart F.2) then some (e.symm ⟨k,h⟩) else none, fun a => ⟨(e a).val, (e a).2, ?_⟩⟩
    have h2 : (e a).val < Nat.card (DiskDart F.2) := (e a).2
    dsimp only
    rw [dite_eq_left h2]; exact congrArg some (e.symm_apply_apply a)
  have e : dartNo F = h.choose := by funext m; exact dite_eq_left h
  rw [e]; exact h.choose_spec a

/-- Corresponding flags of two children have one number. -/
theorem child_iff {C : EmbeddedDisk M} {C' : EmbeddedDisk M'} (h : C.filling = C'.filling) {t : Flag n} {t' : Flag n'} :
    RC C C' (.inl t) (.inl t') ↔ ∃ m, ChildFlag C m t ∧ ChildFlag C' m t' := by
  rcases C with ⟨F, f, c, b⟩
  rcases C' with ⟨F', f', c', b'⟩
  dsimp only at h
  subst h
  constructor
  · rintro ⟨_, a, h1, h2⟩
    obtain ⟨m, hm, ha⟩ := dartNo_all F a
    exact ⟨m, ⟨hm, by dsimp only; rw [ha, Option.map_some]; exact congrArg some h1.symm⟩, hm, by dsimp only; rw [ha, Option.map_some]; exact congrArg some h2.symm⟩
  · rintro ⟨m, ⟨hm, h1⟩, -, h2⟩
    obtain ⟨a, ha, e⟩ := Option.map_eq_some_iff.1 h1
    dsimp only at ha h2
    rw [ha, Option.map_some] at h2
    exact ⟨rfl, a, e.symm, (Option.some.inj h2).symm⟩

theorem ChildFlag.mem {C : EmbeddedDisk M} {m : ℕ} {u : Flag n} (h : ChildFlag C m u) : .inl u ∈ range C.dart := by
  obtain ⟨a, -, e⟩ := Option.map_eq_some_iff.1 h.2
  exact ⟨a, e⟩

theorem ChildFlag.fn {C : EmbeddedDisk M} {m : ℕ} {u v : Flag n} (h : ChildFlag C m u) (h' : ChildFlag C m v) : u = v :=
  Sum.inl.inj (Option.some.inj (h.2.symm.trans h'.2))

theorem child_name {C : EmbeddedDisk M} {u : Flag n} (h : .inl u ∈ range C.dart) : ∃ m, ChildFlag C m u := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨m, hm, e⟩ := dartNo_all C.filling a
  exact ⟨m, hm, by rw [e, Option.map_some, ha]⟩

end CriticalFK.P1927
