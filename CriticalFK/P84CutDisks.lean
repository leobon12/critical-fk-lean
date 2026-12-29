import CriticalFK.P84Side
import CriticalFK.P84Sphere

/-! Cutting an abstract colored sphere along a ring gives exactly two disks. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P84
open Equiv ST1 S03 RingData

theorem euler_rot {α : Type} [Finite α] (a f : Perm α) (hi : ∀ x, a (a x) = x) (hne : ∀ x, a x ≠ x) :
    2 * (cyc f + cyc (rot a f)) ≤ Nat.card α + 4 * orb a f := euler_le a f hi hne

theorem cyc_split {R : Type} [Finite R] (p : Perm R) (P : R → Prop) (h : ∀ x, P (p x) ↔ P x)
    (h' : ∀ x, ¬ P (p x) ↔ ¬ P x) :
    cyc p = cyc (p.subtypePerm h) + cyc (p.subtypePerm (p := fun x => ¬ P x) h') := by
  rw [← cyc_sum]
  symm
  refine cyc_conj _ _ (Equiv.sumCompl P) ?_
  rintro (x | x) <;> rfl

theorem rot_sub {R : Type} (a p : Perm R) (P : R → Prop) (ha : ∀ x, P (a x) ↔ P x)
    (hp : ∀ x, P (p x) ↔ P x) (hr : ∀ x, P (rot a p x) ↔ P x) :
    rot (a.subtypePerm ha) (p.subtypePerm hp) = (rot a p).subtypePerm hr := by
  ext x
  obtain ⟨y, rfl⟩ := (p.subtypePerm hp).surjective x
  have h1 : rot (a.subtypePerm ha) (p.subtypePerm hp) (p.subtypePerm hp y) = a.subtypePerm ha y :=
    congrArg (a.subtypePerm ha) ((p.subtypePerm hp).symm_apply_apply y)
  rw [h1]
  exact (congrArg a (p.symm_apply_apply y.val)).symm

/-- Occurrence data of the two sides of a cut, for one ring. -/
structure Halves {k l : ℕ} {R : Type} (G : RingData R (Fin (k+l))) (W : RingWord k l)
    (cr : R → Prop) (D : Disk k) (E : Disk l) (f : DiskDart D ⊕ DiskDart E ≃ R) : Prop where
  flip : ∀ x, f (Equiv.sumCongr (dA D) (dA E) x) = G.a (f x)
  next : ∀ x, f (Equiv.sumCongr (dP D) (dP E) x) = G.p (f x)
  cross : ∀ x, Sum.elim (diskCrossed D) (diskCrossed E) x ↔ cr (f x)
  base : ∀ i, ∃ x, ringBase W D E i = some (.inl x) ∧ f x = G.base i

theorem side_or_point {R : Type} (G : ℕ) (P : R → Prop)
    (Q : ∀ D : Disk G, (DiskDart D ≃ {x // P x}) → Prop)
    (h0 : G = 0 → (∀ x, ¬ P x) ∧ ∀ D f, Q D f)
    (h1 : 0 < G → ∃ (D : PositiveDisk G) (f : DiskDart (.inr D : Disk G) ≃ {x // P x}), Q (.inr D) f) :
    ∃ (D : Disk G) (f : DiskDart D ≃ {x // P x}), Q D f := by
  rcases Nat.eq_zero_or_pos G with h | h
  · obtain ⟨hP, hQ⟩ := h0 h
    have : IsEmpty {x // P x} := ⟨fun x => hP x.val x.property⟩
    exact ⟨.inl ⟨(), h⟩, Equiv.equivOfIsEmpty (Fin 0) _, hQ _ _⟩
  · obtain ⟨D, f, h⟩ := h1 h
    exact ⟨.inr D, f, h⟩

theorem cut_disks {k l : ℕ} (hkl : 0 < k + l) {R : Type} [Finite R] {G : RingData R (Fin (k+l))}
    {W : RingWord k l} {cr : R → Prop} {c : R → Bool} (H : Outer G W cr c) :
    ∃ (D : Disk k) (E : Disk l) (f : DiskDart D ⊕ DiskDart E ≃ R), Halves G W cr D E f := by
  have hI : Nonempty (Fin (k+l)) := ⟨⟨0, hkl⟩⟩
  let i₀ : Fin (k+l) := ⟨0, hkl⟩
  let O := orbS G.a G.p
  have hblue : G.HasBlue ↔ 0 < k := by unfold HasBlue; rw [H.w, word_blue]
  have hred : G.HasRed ↔ 0 < l := by unfold HasRed; rw [H.w, word_red]
  have hB : ∀ i, G.w i = true → O.r (G.b i₀) (G.base i) := by
    intro i hi
    rw [← (G.b_true i hi).1]
    exact orbS_cycle _ _ ((P73.cycleClass_eq_iff _ _ _).mp (G.b_class _ _))
  have hR : ∀ i, G.w i = false → O.r (G.r i₀) (G.base i) := by
    intro i hi
    rw [← (G.r_false i hi).1]
    exact orbS_cycle _ _ ((P73.cycleClass_eq_iff _ _ _).mp (G.r_class _ _))
  have hinv : ∀ y, Inv2 G.a G.p (fun x => O.r y x) := by
    intro y x
    exact ⟨⟨fun h => O.trans h (orbS_left _ _ x), fun h => O.trans h (O.symm (orbS_left _ _ x))⟩,
      ⟨fun h => O.trans h (orbS_right _ _ x), fun h => O.trans h (O.symm (orbS_right _ _ x))⟩⟩
  have hcover : ∀ x, (G.HasBlue ∧ O.r (G.b i₀) x) ∨ (G.HasRed ∧ O.r (G.r i₀) x) := by
    refine G.base_of_conn hI H.conn _ (fun x => ⟨?_, ?_⟩) (fun i => ?_)
    · exact or_congr (and_congr Iff.rfl (hinv _ x).1) (and_congr Iff.rfl (hinv _ x).1)
    · exact or_congr (and_congr Iff.rfl (hinv _ x).2) (and_congr Iff.rfl (hinv _ x).2)
    · cases hi : G.w i
      · exact Or.inr ⟨⟨i, hi⟩, hR i hi⟩
      · exact Or.inl ⟨⟨i, hi⟩, hB i hi⟩
  have heul : 2 * (cyc G.p + cyc (rot G.a G.p)) =
      Nat.card R + 4 * one G.HasBlue + 4 * one G.HasRed := by
    have h1 := G.euler_identity
    have h2 := H.euler
    rw [G.card_Y] at h2
    omega
  have hsep : G.HasBlue → G.HasRed → ¬ O.r (G.b i₀) (G.r i₀) := by
    intro h1 h2 h
    have hc : Conn G.a G.p := by
      have : ∀ x, O.r (G.b i₀) x := fun x => (hcover x).elim (fun h => h.2) (fun h' => O.trans h h'.2)
      exact fun x y => O.trans (O.symm (this x)) (this y)
    have h3 := euler_rot G.a G.p H.invol H.ne
    have h4 := orb_le_one _ _ hc
    rw [one_pos h1, one_pos h2] at heul
    omega
  let P : R → Prop := fun x => G.HasBlue ∧ O.r (G.b i₀) x
  have hPa : ∀ x, P (G.a x) ↔ P x := fun x => and_congr Iff.rfl (hinv _ x).1
  have hPp : ∀ x, P (G.p x) ↔ P x := fun x => and_congr Iff.rfl (hinv _ x).2
  have hPr : ∀ x, P (rot G.a G.p x) ↔ P x := by
    intro x
    obtain ⟨y, rfl⟩ := G.p.surjective x
    have : rot G.a G.p (G.p y) = G.a y := congrArg G.a (G.p.symm_apply_apply y)
    rw [this, hPa, hPp]
  have hPb : ∀ i, P (G.base i) ↔ G.w i = true := by
    intro i
    constructor
    · rintro ⟨h1, h2⟩
      cases hi : G.w i
      · exact (hsep h1 ⟨i, hi⟩ (O.trans h2 (O.symm (hR i hi)))).elim
      · rfl
    · exact fun hi => ⟨⟨i, hi⟩, hB i hi⟩
  have hnot : ∀ x, ¬ P x → G.HasRed ∧ O.r (G.r i₀) x := fun x hx => (hcover x).resolve_left hx
  have hNa : ∀ x, ¬ P (G.a x) ↔ ¬ P x := fun x => not_congr (hPa x)
  have hNp : ∀ x, ¬ P (G.p x) ↔ ¬ P x := fun x => not_congr (hPp x)
  have hNr : ∀ x, ¬ P (rot G.a G.p x) ↔ ¬ P x := fun x => not_congr (hPr x)
  have hNb : ∀ i, ¬ P (G.base i) ↔ G.w i = false := by
    intro i; rw [hPb]; simp
  have connP : ∀ x y, P x → P y → O.r x y := fun x y hx hy => O.trans (O.symm hx.2) hy.2
  have connN : ∀ x y, ¬ P x → ¬ P y → O.r x y :=
    fun x y hx hy => O.trans (O.symm (hnot x hx).2) (hnot y hy).2
  -- the Euler inequality on both sides, with equality for the sum
  have bound : ∀ (Q : R → Prop) (hQa : ∀ x, Q (G.a x) ↔ Q x) (hQp : ∀ x, Q (G.p x) ↔ Q x)
      (A : Prop), (∀ x, Q x → A) → (∀ x y, Q x → Q y → O.r x y) →
      2 * (cyc (G.p.subtypePerm hQp) + cyc (rot (G.a.subtypePerm hQa) (G.p.subtypePerm hQp))) ≤
        Nat.card {x // Q x} + 4 * one A := by
    intro Q hQa hQp A hA hQc
    by_cases h : A
    · have hc : Conn (G.a.subtypePerm hQa) (G.p.subtypePerm hQp) := by
        intro x y S hS
        have := hQc x.val y.val x.property y.property (fun z => ∃ h : Q z, S ⟨z, h⟩) (fun z =>
          ⟨⟨fun ⟨h, hq⟩ => ⟨(hQa z).mp h, (hS ⟨z, (hQa z).mp h⟩).1.mp hq⟩,
            fun ⟨h, hq⟩ => ⟨(hQa z).mpr h, (hS ⟨z, h⟩).1.mpr hq⟩⟩,
           ⟨fun ⟨h, hq⟩ => ⟨(hQp z).mp h, (hS ⟨z, (hQp z).mp h⟩).2.mp hq⟩,
            fun ⟨h, hq⟩ => ⟨(hQp z).mpr h, (hS ⟨z, h⟩).2.mpr hq⟩⟩⟩)
        exact ⟨fun h => (this.mp ⟨x.property, h⟩).2, fun h => (this.mpr ⟨y.property, h⟩).2⟩
      have h1 := euler_rot (G.a.subtypePerm hQa) (G.p.subtypePerm hQp)
        (fun x => Subtype.ext (H.invol _)) (fun x h => H.ne x.val (congrArg Subtype.val h))
      have h2 := orb_le_one _ _ hc
      rw [one_pos h]
      omega
    · have : IsEmpty {x // Q x} := ⟨fun x => h (hA x.val x.property)⟩
      have h1 := cyc_le (G.p.subtypePerm hQp)
      have h2 := cyc_le (rot (G.a.subtypePerm hQa) (G.p.subtypePerm hQp))
      have h3 : Nat.card {x // Q x} = 0 := Nat.card_of_isEmpty
      omega
  have b1 := bound P hPa hPp G.HasBlue (fun x h => h.1) connP
  have b2 := bound (fun x => ¬ P x) hNa hNp G.HasRed (fun x h => (hnot x h).1) connN
  have e1 := cyc_split G.p P hPp hNp
  have e2 := cyc_split (rot G.a G.p) P hPr hNr
  rw [← rot_sub G.a G.p P hPa hPp hPr, ← rot_sub G.a G.p (fun x => ¬ P x) hNa hNp hNr] at e2
  have e3 : Nat.card R = Nat.card {x // P x} + Nat.card {x // ¬ P x} := by
    rw [← Nat.card_sum]; exact (Nat.card_congr (Equiv.sumCompl P)).symm
  -- the red root
  let ρ : R := G.p⁻¹ (G.r i₀)
  have hρ0 : G.r i₀ = G.p ρ := (G.p.apply_symm_apply _).symm
  have hρ : G.HasRed → ∃ j, G.w j = false ∧ ρ = G.base j := by
    rintro ⟨j, hj⟩
    obtain ⟨m, h1, h2⟩ := G.ind_bwd (Q := fun i => ∃ j, G.w j = false ∧ G.r i = G.p (G.base j))
      (fun i hi => by
        obtain ⟨m, h1, h2⟩ := hi
        cases hw : G.w i
        · exact ⟨i, hw, (G.r_false i hw).2.symm⟩
        · exact ⟨m, h1, (G.r_true i hw).symm.trans h2⟩)
      ⟨j, hj, (G.r_false j hj).2.symm⟩ i₀
    exact ⟨m, h1, G.p.injective (hρ0.symm.trans h2)⟩
  -- first side
  have s1 : ∃ (D : Disk k) (f : DiskDart D ≃ {x // P x}),
      (∀ d, (f (dA D d)).val = G.a (f d).val) ∧ (∀ d, (f (dP D d)).val = G.p (f d).val) ∧
      (∀ d, diskCrossed D d ↔ cr (f d).val) ∧
      (0 < k → ∀ m, ∃ d, boundaryDart D m = some d ∧ (f d).val = G.p^[m] (G.b i₀)) := by
    apply side_or_point k P
    · intro h
      have hP : ∀ x, ¬ P x := fun x hx => by have := hblue.mp hx.1; omega
      exact ⟨hP, fun D f => ⟨fun d => (hP _ (f d).property).elim, fun d => (hP _ (f d).property).elim,
        fun d => (hP _ (f d).property).elim, fun h' => by omega⟩⟩
    · intro h
      obtain ⟨j, hj, hj'⟩ := G.b_mem (hblue.mpr h) i₀
      rw [one_pos (hblue.mpr h)] at b1 heul
      obtain ⟨-, D, f, h1, h2, h3, h4⟩ := one_side H true P hPa hPp hPb (G.b i₀) j hj hj'
        (fun i hi => by
          rw [← (G.b_true i hi).1]
          exact (P73.cycleClass_eq_iff _ _ _).mp (G.b_class _ _)) connP (by omega)
      exact ⟨D, f, h1, h2, h3, fun _ => h4⟩
  have s2 : ∃ (E : Disk l) (f : DiskDart E ≃ {x // ¬ P x}),
      (∀ d, (f (dA E d)).val = G.a (f d).val) ∧ (∀ d, (f (dP E d)).val = G.p (f d).val) ∧
      (∀ d, diskCrossed E d ↔ cr (f d).val) ∧
      (0 < l → G.p^[l] ρ = ρ ∧ ∀ m, ∃ d, boundaryDart E m = some d ∧ (f d).val = G.p^[m] ρ) := by
    apply side_or_point l (fun x => ¬ P x)
    · intro h
      have hP : ∀ x, ¬ ¬ P x := fun x hx => by have := hred.mp (hnot x hx).1; omega
      exact ⟨hP, fun D f => ⟨fun d => (hP _ (f d).property).elim, fun d => (hP _ (f d).property).elim,
        fun d => (hP _ (f d).property).elim, fun h' => by omega⟩⟩
    · intro h
      obtain ⟨j, hj, hj'⟩ := hρ (hred.mpr h)
      rw [one_pos (hred.mpr h)] at b2 heul
      obtain ⟨h0, D, f, h1, h2, h3, h4⟩ := one_side H false (fun x => ¬ P x) hNa hNp hNb ρ j hj hj'
        (fun i hi => by
          rw [← (G.r_false i hi).1]
          have h1 : G.p.SameCycle ρ (G.r i₀) := by
            rw [hρ0]; exact Perm.SameCycle.apply_right .rfl
          exact h1.trans ((P73.cycleClass_eq_iff _ _ _).mp (G.r_class _ _))) connN (by omega)
      exact ⟨D, f, h1, h2, h3, fun _ => ⟨h0, h4⟩⟩
  obtain ⟨D, f, f1, f2, f3, f4⟩ := s1
  obtain ⟨E, g, g1, g2, g3, g4⟩ := s2
  refine ⟨D, E, (Equiv.sumCongr f g).trans (Equiv.sumCompl P), ?_, ?_, ?_, ?_⟩
  · rintro (x | x)
    · exact f1 x
    · exact g1 x
  · rintro (x | x)
    · exact f2 x
    · exact g2 x
  · rintro (x | x)
    · exact f3 x
    · exact g3 x
  · intro i
    unfold ringBase
    cases hi : W.val i
    · obtain ⟨h0, h1⟩ := g4 ((word_red W).mp ⟨i, hi⟩)
      obtain ⟨d, hd, hd'⟩ := h1 ((l - rk W.val i.val false) % l)
      refine ⟨.inr d, ?_, ?_⟩
      · simp only [Bool.false_eq_true, ↓reduceIte]
        change (boundaryDart E ((l - rk W.val i.val false) % l)).map _ = _
        rw [hd]; rfl
      · change (g d).val = _
        rw [hd', red_base H.s H.w hkl ρ hρ0 h0 i hi]
    · obtain ⟨d, hd, hd'⟩ := f4 ((word_blue W).mp ⟨i, hi⟩) (rk W.val i.val true)
      refine ⟨.inl d, ?_, ?_⟩
      · simp only [↓reduceIte]
        change (boundaryDart D (rk W.val i.val true)).map _ = _
        rw [hd]; rfl
      · change (f d).val = _
        rw [hd', ← (G.b_true i (by rw [H.w]; exact hi)).1, b_iter H.s H.w hkl i]

#print axioms cut_disks
end CriticalFK.P84
