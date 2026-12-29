import CriticalFK.P1616Unique
import CriticalFK.P1646Ring
import CriticalFK.P874Ring

/-! P1616: the central rings of two maps with the same outside of a disk correspond, if the disk contains no dart
of the ring; so the two sides correspond. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1616
open I01 P594 S03 S48 P1158

/-- The equations of a cut, without the numbers of the loop. -/
structure Cutting {n : ℕ+} {M : ST1.Decorated n} (t : ST1.Flag n) {k l : ℕ} (w : RingWord k l) (F : Disk k)
    (G : Disk l) (e : TutteSide M ≃ RingDart F G) : Prop where
  pos : 0 < k + l
  flip : ∀ a, e (tutteFlip M a) = ringFlip F G (e a)
  next : ∀ a, e (tutteNext M a) = ringNext w F G (e a)
  cross : ∀ a, (∃ u, a = .inl u) ↔ ringCrossed F G (e a)
  start : ∀ h : 0 < k + l, e (.inl t) = .inr (⟨0, h⟩, true)

section
variable {n : ℕ+} {M : ST1.Decorated n} {t : ST1.Flag n} {k l : ℕ} {w : RingWord k l} {F : Disk k} {G : Disk l}
  {e : TutteSide M ≃ RingDart F G}

/-- The place m on the ring, counted cyclically. -/
def idx (h : 0 < k + l) (m : ℕ) : Fin (k + l) := ⟨m % (k + l), Nat.mod_lt _ h⟩

def ps (e : TutteSide M ≃ RingDart F G) (h : 0 < k + l) (m : ℕ) (b : Bool) : TutteSide M :=
  e.symm (.inr (idx h m, b))

theorem Cutting.flip_ps (H : Cutting t w F G e) (m : ℕ) :
    tutteFlip M (ps e H.pos m true) = ps e H.pos (m+1) false := by
  apply e.injective
  rw [H.flip, ps, ps, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  change (Sum.inr (cyclicNext (idx H.pos m), false) : RingDart F G) = _
  refine congrArg (fun i => (Sum.inr (i, false) : RingDart F G)) (Fin.ext ?_)
  simp [idx, cyclicNext]

theorem Cutting.next_same (H : Cutting t w F G e) {m : ℕ} {b : Bool} (h : w.val (idx H.pos m) = b) :
    tutteNext M (ps e H.pos m b) = ps e H.pos m (!b) := by
  apply e.injective
  rw [H.next, ps, ps, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact ite_eq_left h.symm

theorem Cutting.next_two (H : Cutting t w F G e) (m : ℕ) :
    tutteNext M (tutteNext M (ps e H.pos m (!w.val (idx H.pos m)))) = ps e H.pos m (w.val (idx H.pos m)) := by
  rw [← H.next_same rfl, P70.tutteNext_cube]

theorem base_some (w : RingWord k l) (F : Disk k) (G : Disk l) (i : Fin (k + l)) :
    ∃ q, ringBase w F G i = some (.inl q) := by
  unfold ringBase
  split_ifs with h
  · have h1 := (P1646.ranks_word w true).lt i h
    obtain ⟨a, ha⟩ := P490.bd_exists F (Nat.zero_lt_of_lt h1) (wordRank w i true)
    exact ⟨.inl a, by rw [ha]; rfl⟩
  · have h1 := (P1646.ranks_word w false).lt i (by simpa using h)
    obtain ⟨a, ha⟩ := P490.bd_exists G (Nat.zero_lt_of_lt h1) ((l - wordRank w i false) % l)
    exact ⟨.inr a, by rw [ha]; rfl⟩

theorem Cutting.next_base (H : Cutting t w F G e) {m : ℕ} {q} (h : ringBase w F G (idx H.pos m) = some (.inl q)) :
    tutteNext M (ps e H.pos m (!w.val (idx H.pos m))) = e.symm (.inl q) := by
  apply e.injective
  rw [H.next, ps, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  refine (ite_eq_right (by simp)).trans ?_
  rw [h]; rfl

theorem Cutting.link (H : Cutting t w F G e) (m : ℕ) (b : Bool) :
    (∃ u, tutteNext M (ps e H.pos m b) = .inl u) ↔ w.val (idx H.pos m) = b := by
  constructor
  · rintro hu
    by_contra hb
    obtain ⟨q, hq⟩ := base_some w F G (idx H.pos m)
    have hb' : b = !w.val (idx H.pos m) := by cases b <;> cases hh : w.val (idx H.pos m) <;> simp_all
    rw [hb', H.next_base hq, H.cross, Equiv.apply_symm_apply] at hu
    exact P874.ringBase_uncrossed hq hu
  · intro h
    rw [H.next_same h, H.cross, ps, Equiv.apply_symm_apply]
    trivial

theorem Cutting.ps_zero (H : Cutting t w F G e) : ps e H.pos 0 true = .inl t := by
  apply e.injective
  rw [H.start H.pos, ps, Equiv.apply_symm_apply]
  simp [idx]

theorem ps_eq (h : 0 < k + l) {m m' : ℕ} {b : Bool} : ps e h m b = ps e h m' b ↔ m % (k+l) = m' % (k+l) := by
  unfold ps
  rw [e.symm.injective.eq_iff]
  simp [idx]
end

variable {x x' : PalmSample} {D : ED x} {D' : ED x'} {ρ : Sd x → Sd x' → Prop}

section
variable {k l : ℕ} {w : RingWord k l} {F : Disk k} {G : Disk l} {e : Sd x ≃ RingDart F G}
  {k' l' : ℕ} {w' : RingWord k' l'} {F' : Disk k'} {G' : Disk l'} {e' : Sd x' ≃ RingDart F' G'}

theorem word_step (h : Outside x x' D D' ρ) (H : Cutting x.2.2 w F G e) (H' : Cutting x'.2.2 w' F' G' e')
    {m : ℕ} {b : Bool} (hr : ρ (ps e H.pos m b) (ps e' H'.pos m b)) :
    w'.val (idx H'.pos m) = w.val (idx H.pos m) := by
  have h1 := h.link _ _ (h.next _ _ hr)
  rw [H.link, H'.link] at h1
  revert h1
  cases w'.val (idx H'.pos m) <;> cases w.val (idx H.pos m) <;> cases b <;> simp

theorem other_step (h : Outside x x' D D' ρ) (H : Cutting x.2.2 w F G e) (H' : Cutting x'.2.2 w' F' G' e')
    {m : ℕ} {b : Bool} (hr : ρ (ps e H.pos m b) (ps e' H'.pos m b)) :
    ρ (ps e H.pos m (!b)) (ps e' H'.pos m (!b)) := by
  have hw := word_step h H H' hr
  have h1 := h.next _ _ hr
  by_cases hb : w.val (idx H.pos m) = b
  · rwa [H.next_same hb, H'.next_same (hw.trans hb)] at h1
  · have h2 := h.next _ _ h1
    have hb' : b = !w.val (idx H.pos m) := by cases b <;> cases hh : w.val (idx H.pos m) <;> simp_all
    have e1 := H.next_two m
    have e2 := H'.next_two m
    rw [hw] at e2
    rw [hb', e1, e2] at h2
    rwa [hb', Bool.not_not]

theorem ring_related (h : Outside x x' D D' ρ) (H : Cutting x.2.2 w F G e) (H' : Cutting x'.2.2 w' F' G' e')
    (hD : ∀ m b, ps e H.pos m b ∉ rg D) (m : ℕ) (b : Bool) : ρ (ps e H.pos m b) (ps e' H'.pos m b) := by
  have key : ∀ m, ρ (ps e H.pos m true) (ps e' H'.pos m true) := by
    intro m
    induction m with
    | zero => rw [H.ps_zero, H'.ps_zero]; exact h.start
    | succ m ih =>
      have h1 := h.flip _ _ ih (hD m true)
      rw [H.flip_ps, H'.flip_ps] at h1
      exact other_step h H H' h1
  cases b
  · exact other_step h H H' (key m)
  · exact key m

theorem ring_length (h : Outside x x' D D' ρ) (H : Cutting x.2.2 w F G e) (H' : Cutting x'.2.2 w' F' G' e')
    (hD : ∀ m b, ps e H.pos m b ∉ rg D) : k' + l' = k + l := by
  have key : ∀ m m', m % (k+l) = m' % (k+l) ↔ m % (k'+l') = m' % (k'+l') := by
    intro m m'
    rw [← ps_eq (e := e) (b := true) H.pos, ← ps_eq (e := e') (b := true) H'.pos]
    exact h.one _ _ _ _ (ring_related h H H' hD m true) (ring_related h H H' hD m' true)
  have h1 := (key (k+l) 0).1 (by simp)
  have h2 := (key (k'+l') 0).2 (by simp)
  rw [Nat.zero_mod] at h1 h2
  exact Nat.dvd_antisymm (Nat.dvd_of_mod_eq_zero h1) (Nat.dvd_of_mod_eq_zero h2)

theorem ring_first (h : Outside x x' D D' ρ) (H : Cutting x.2.2 w F G e) (H' : Cutting x'.2.2 w' F' G' e')
    (hD : ∀ m b, ps e H.pos m b ∉ rg D) : k' = k := by
  have hN := ring_length h H H' hD
  rw [← w.2, ← w'.2]
  refine Finset.card_bij (fun i _ => Fin.cast hN i) ?_ ?_ ?_
  · intro i hi
    have h1 := word_step h H H' (ring_related h H H' hD i.val true)
    rw [show idx H'.pos i.val = i from Fin.ext (Nat.mod_eq_of_lt i.2),
      show idx H.pos i.val = Fin.cast hN i from Fin.ext (Nat.mod_eq_of_lt (hN ▸ i.2))] at h1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rw [← h1, hi]
  · intro i _ j _ hij
    exact Fin.ext (by simpa using congrArg Fin.val hij)
  · intro i hi
    have h1 := word_step h H H' (ring_related h H H' hD i.val true)
    rw [show idx H.pos i.val = i from Fin.ext (Nat.mod_eq_of_lt i.2),
      show idx H'.pos i.val = Fin.cast hN.symm i from Fin.ext (Nat.mod_eq_of_lt (by have := i.2; omega))] at h1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    refine ⟨Fin.cast hN.symm i, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [h1, hi]
end

section
variable {k l : ℕ} {w w' : RingWord k l} {F F' : Disk k} {G G' : Disk l} {e : Sd x ≃ RingDart F G}
  {e' : Sd x' ≃ RingDart F' G'}

theorem ring_word (h : Outside x x' D D' ρ) (H : Cutting x.2.2 w F G e) (H' : Cutting x'.2.2 w' F' G' e')
    (hD : ∀ m b, ps e H.pos m b ∉ rg D) : w' = w := by
  refine Subtype.ext (funext fun i => ?_)
  have h1 := word_step h H H' (ring_related h H H' hD i.val true)
  rwa [show idx H.pos i.val = i from Fin.ext (Nat.mod_eq_of_lt i.2)] at h1

theorem base_related (h : Outside x x' D D' ρ) (H : Cutting x.2.2 w F G e) (H' : Cutting x'.2.2 w F' G' e')
    (hD : ∀ m b, ps e H.pos m b ∉ rg D) (i : Fin (k+l)) {q q'} (hq : ringBase w F G i = some (.inl q))
    (hq' : ringBase w F' G' i = some (.inl q')) : ρ (e.symm (.inl q)) (e'.symm (.inl q')) := by
  have hi : idx H.pos i.val = i := Fin.ext (Nat.mod_eq_of_lt i.2)
  have h1 := h.next _ _ (ring_related h H H' hD i.val (!w.val i))
  have e1 := H.next_base (m := i.val) (q := q) (by rw [hi]; exact hq)
  have e2 := H'.next_base (m := i.val) (q := q') (by rw [show idx H'.pos i.val = i from hi]; exact hq')
  rw [hi] at e1
  rw [show idx H'.pos i.val = i from hi] at e2
  rwa [e1, e2] at h1

theorem blue_slots (h : Outside x x' D D' ρ) (H : Cutting x.2.2 w F G e) (H' : Cutting x'.2.2 w F' G' e')
    (hD : ∀ m b, ps e H.pos m b ∉ rg D) (m : ℕ) (b b') (hb : boundaryDart F m = some b)
    (hb' : boundaryDart F' m = some b') : ρ (e.symm (.inl (.inl b))) (e'.symm (.inl (.inl b'))) := by
  obtain ⟨i, hi, hr⟩ := (P1646.ranks_word w true).surj (m % k) (Nat.mod_lt _ (P490.pos_of_dart b))
  replace hr : wordRank w i _ = _ := hr
  refine base_related h H H' hD i (q := .inl b) (q' := .inl b') ?_ ?_
  · unfold ringBase; rw [ite_eq_left hi, hr, P160.boundary_mod, hb]; rfl
  · unfold ringBase; rw [ite_eq_left hi, hr, P160.boundary_mod, hb']; rfl

theorem red_slots (h : Outside x x' D D' ρ) (H : Cutting x.2.2 w F G e) (H' : Cutting x'.2.2 w F' G' e')
    (hD : ∀ m b, ps e H.pos m b ∉ rg D) (m : ℕ) (b b') (hb : boundaryDart G m = some b)
    (hb' : boundaryDart G' m = some b') : ρ (e.symm (.inl (.inr b))) (e'.symm (.inl (.inr b'))) := by
  have hl : 0 < l := P490.pos_of_dart b
  obtain ⟨i, hi, hr⟩ := (P1646.ranks_word w false).surj ((l - m % l) % l) (Nat.mod_lt _ hl)
  replace hr : wordRank w i _ = _ := hr
  have hm := Nat.mod_lt m hl
  have hh : (l - wordRank w i false) % l = m % l := by
    rw [hr]
    rcases Nat.eq_zero_or_pos (m % l) with h0 | h0
    · rw [h0]; simp
    · rw [Nat.mod_eq_of_lt (show l - m % l < l by omega), Nat.sub_sub_self hm.le, Nat.mod_mod]
  have hi' : ¬ w.val i = true := by simp [hi]
  refine base_related h H H' hD i (q := .inr b) (q' := .inr b') ?_ ?_
  · unfold ringBase; rw [ite_eq_right hi', hh, P160.boundary_mod, hb]; rfl
  · unfold ringBase; rw [ite_eq_right hi', hh, P160.boundary_mod, hb']; rfl
end

end CriticalFK.P1616
