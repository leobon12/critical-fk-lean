import CriticalFK.P84Disks

/-! One side of a cut sphere is a disk. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P84
open Equiv ST1 S03 RingData

theorem orbS_cycle {X : Type} [Finite X] (a p : Perm X) {x y : X} (h : p.SameCycle x y) :
    (orbS a p).r x y :=
  Quotient.exact (sameCycle_inv p (Quotient.mk (orbS a p))
    (fun z => Quotient.sound (orbS_right a p z)) h)

theorem tot_card {k l : ℕ} (W : RingWord k l) (σ : Bool) :
    Nat.card {i // W.val i = σ} = tot k l σ := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  cases σ
  · exact word_false W
  · exact W.property

/-- The hypotheses which hold outside the ring of a colored sphere. -/
structure Outer {k l : ℕ} {R : Type} [Finite R] (G : RingData R (Fin (k+l))) (W : RingWord k l)
    (cr : R → Prop) (c : R → Bool) : Prop where
  s : G.s = cycP (k+l)
  w : G.w = W.val
  invol : ∀ x, G.a (G.a x) = x
  ne : ∀ x, G.a x ≠ x
  conn : Conn G.gFlip G.gNext
  euler : 2 * (cyc G.nextP + cyc (rot G.flipP G.nextP)) = Nat.card G.Y + 4
  bcr : ∀ i, ¬ cr (G.base i)
  bc : ∀ i, c (G.base i) = G.w i
  col : ∀ x, c (G.a x) = c (G.p x)
  cross : ∀ x, cr x ↔ c x ≠ c (G.a x)
  tri : ∀ x, (∀ i, G.base i ≠ x) → Tri G.p cr x

theorem one_side {k l : ℕ} {R : Type} [Finite R] {G : RingData R (Fin (k+l))} {W : RingWord k l}
    {cr : R → Prop} {c : R → Bool} (H : Outer G W cr c) (σ : Bool) (P : R → Prop)
    (hPa : ∀ x, P (G.a x) ↔ P x) (hPp : ∀ x, P (G.p x) ↔ P x)
    (hPb : ∀ i, P (G.base i) ↔ G.w i = σ) (ρ : R) (i₁ : Fin (k+l)) (hi₁ : G.w i₁ = σ)
    (hρ : ρ = G.base i₁) (hcyc : ∀ i, G.w i = σ → G.p.SameCycle ρ (G.base i))
    (hconn : ∀ x y, P x → P y → (orbS G.a G.p).r x y)
    (heul : 2 * (cyc (G.p.subtypePerm hPp) + cyc (rot (G.a.subtypePerm hPa) (G.p.subtypePerm hPp))) =
      Nat.card {x // P x} + 4) :
    G.p^[tot k l σ] ρ = ρ ∧
    ∃ (D : PositiveDisk (tot k l σ)) (f : DiskDart (.inr D : Disk (tot k l σ)) ≃ {x // P x}),
      (∀ d, (f (dA (.inr D) d)).val = G.a (f d).val) ∧ (∀ d, (f (dP (.inr D) d)).val = G.p (f d).val) ∧
      (∀ d, diskCrossed (.inr D : Disk (tot k l σ)) d ↔ cr (f d).val) ∧
      ∀ m, ∃ d, boundaryDart (.inr D) m = some d ∧ (f d).val = G.p^[m] ρ := by
  have hPρ : P ρ := by rw [hρ, hPb]; exact hi₁
  let r : {x // P x} := ⟨ρ, hPρ⟩
  -- the boundary cycle consists of the bases of this color
  have hbase : ∀ x, G.p.SameCycle ρ x → ∃ i, G.w i = σ ∧ x = G.base i := by
    intro x hx
    have := sameCycle_inv G.p (fun x => ∃ i, G.w i = σ ∧ x = G.base i) (fun x => by
      apply propext
      constructor
      · rintro ⟨i, hi, hxi⟩
        by_cases hb : ∃ j, G.base j = x
        · obtain ⟨j, rfl⟩ := hb
          exact ⟨j, (hPb j).mp ((hPp _).mp (by rw [hxi, hPb]; exact hi)), rfl⟩
        · exact (G.p_out x (fun j hj => hb ⟨j, hj⟩) i hxi.symm).elim
      · rintro ⟨i, hi, rfl⟩
        obtain ⟨j, h1, h2⟩ := G.p_base i
        exact ⟨j, h1.trans hi, h2⟩) hx
    exact this.mp ⟨i₁, hi₁, hρ⟩
  have hsub : ∀ x : {x // P x}, (G.p.subtypePerm hPp).SameCycle r x ↔ G.p.SameCycle ρ x.val :=
    fun x => Perm.sameCycle_subtypePerm
  have hper : Function.minimalPeriod (G.p.subtypePerm hPp) r = tot k l σ := by
    have e1 := Nat.card_congr (P73.permOrbitEquiv (G.p.subtypePerm hPp) r)
    let e2 : {i // W.val i = σ} → {b // (G.p.subtypePerm hPp).SameCycle r b} := fun i =>
      ⟨⟨G.base i.val, by rw [hPb, H.w]; exact i.property⟩,
        (hsub _).mpr (hcyc _ (by rw [H.w]; exact i.property))⟩
    have h2 : Function.Bijective e2 := by
      constructor
      · intro i j h
        exact Subtype.ext (G.inj (congrArg (fun z => z.val.val) h))
      · rintro ⟨⟨x, hx⟩, hs⟩
        obtain ⟨i, hi, rfl⟩ := hbase x ((hsub _).mp hs)
        exact ⟨⟨i, by rw [← H.w]; exact hi⟩, rfl⟩
    rw [Nat.card_eq_fintype_card (α := Fin _), Fintype.card_fin] at e1
    rw [e1, ← Nat.card_congr (Equiv.ofBijective e2 h2), tot_card]
  have hiter : ∀ m, (((G.p.subtypePerm hPp)^[m] r).val) = G.p^[m] ρ := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]; rfl
  have habs : ADisk (tot k l σ) (G.a.subtypePerm hPa) (G.p.subtypePerm hPp) (fun x => cr x.val) r
      (fun x => decide (c x.val = σ)) := by
    have hbc : ∀ x : {x // P x}, (G.p.subtypePerm hPp).SameCycle r x → c x.val = σ ∧ ¬ cr x.val := by
      intro x hx
      obtain ⟨i, hi, he⟩ := hbase _ ((hsub x).mp hx)
      rw [he]
      exact ⟨(H.bc i).trans hi, H.bcr i⟩
    refine ⟨?_, fun x => Subtype.ext (H.invol _), fun x h => H.ne x.val (congrArg Subtype.val h),
      ?_, heul, ⟨fun x => ?_, fun x => ?_⟩, hper, fun x hx => by simp [(hbc x hx).1],
      fun x hx => (hbc x hx).2, ?_⟩
    · rw [← tot_card W σ]
      exact Nat.card_pos_iff.mpr ⟨⟨⟨i₁, by rw [← H.w]; exact hi₁⟩⟩, inferInstance⟩
    · intro x y Q hQ
      have := hconn x.val y.val x.property y.property (fun z => ∃ h : P z, Q ⟨z, h⟩) (fun z => by
        constructor
        · constructor
          · rintro ⟨h, hq⟩
            exact ⟨(hPa z).mp h, (hQ ⟨z, (hPa z).mp h⟩).1.mp hq⟩
          · rintro ⟨h, hq⟩
            exact ⟨(hPa z).mpr h, (hQ ⟨z, h⟩).1.mpr hq⟩
        · constructor
          · rintro ⟨h, hq⟩
            exact ⟨(hPp z).mp h, (hQ ⟨z, (hPp z).mp h⟩).2.mp hq⟩
          · rintro ⟨h, hq⟩
            exact ⟨(hPp z).mpr h, (hQ ⟨z, h⟩).2.mpr hq⟩)
      constructor
      · intro h; exact (this.mp ⟨x.property, h⟩).2
      · intro h; exact (this.mpr ⟨y.property, h⟩).2
    · change decide (c (G.a x.val) = σ) = decide (c (G.p x.val) = σ)
      rw [H.col]
    · change cr x.val ↔ decide (c x.val = σ) ≠ decide (c (G.a x.val) = σ)
      rw [H.cross]
      cases c x.val <;> cases c (G.a x.val) <;> cases σ <;> simp
    · intro x hx
      rw [hsub] at hx
      refine (Tri.map (Subtype.val : {x // P x} → R) Subtype.val_injective (fun z => rfl)
        (fun z => Iff.rfl)).mpr (H.tri x.val ?_)
      intro i hi
      exact hx (hi ▸ hcyc i ((hPb i).mp (hi ▸ x.property)))
  refine ⟨?_, ?_⟩
  · have := Function.iterate_minimalPeriod (f := G.p.subtypePerm hPp) (x := r)
    rw [hper] at this
    rw [← hiter, this]
  · obtain ⟨D, f, hf, hr⟩ := realize_disk habs
    refine ⟨D, f, fun d => congrArg Subtype.val (hf.flip d), fun d => congrArg Subtype.val (hf.face d),
      hf.cross, fun m => ⟨_, rfl, ?_⟩⟩
    have : ∀ m, f ((faceRotation (representative D.2.val).1.val)^[m] (root D.1)) =
        (G.p.subtypePerm hPp)^[m] r := by
      intro m
      induction m with
      | zero => exact hr
      | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hf.face, ih]
    exact (congrArg Subtype.val (this m)).trans (hiter m)

section ranks
variable {k l : ℕ} {R : Type} [Finite R] {G : RingData R (Fin (k+l))} {W : RingWord k l}

omit [Finite R] in
theorem b_iter (hs : G.s = cycP (k+l)) (hw : G.w = W.val) (hkl : 0 < k+l) (i : Fin (k+l)) :
    G.b i = G.p^[rk W.val i.val true] (G.b ⟨0, hkl⟩) := by
  obtain ⟨n, hn⟩ := i
  induction n with
  | zero => rw [rk_zero]; rfl
  | succ n ih =>
    have hn' : n < k + l := by omega
    have hj : G.s ⟨n, hn'⟩ = ⟨n+1, hn⟩ := by
      rw [hs]; exact Fin.ext (Nat.mod_eq_of_lt hn)
    have ih := ih hn'
    have hr := rk_succ W.val ⟨n, hn'⟩ true
    rw [← hj]
    change _ = G.p^[rk W.val (G.s ⟨n, hn'⟩).val true] _
    rw [hj]
    dsimp only at hr ih ⊢
    rw [hr, ← hj]
    cases h : W.val ⟨n, hn'⟩
    · rw [G.b_false _ (by rw [hw]; exact h), ih]; simp
    · have h2 := G.b_true ⟨n, hn'⟩ (by rw [hw]; exact h)
      rw [h2.2, ← h2.1, ih]
      simp only [↓reduceIte]
      rw [Function.iterate_succ_apply']

omit [Finite R] in
theorem r_iter (hs : G.s = cycP (k+l)) (hw : G.w = W.val) (hkl : 0 < k+l) (ρ : R)
    (h0 : G.r ⟨0, hkl⟩ = G.p ρ) (hl : G.p^[l] ρ = ρ) (i : Fin (k+l)) :
    G.r i = G.p^[l + 1 - rk W.val i.val false] ρ := by
  obtain ⟨n, hn⟩ := i
  induction n with
  | zero =>
    rw [h0, rk_zero, Nat.sub_zero, Function.iterate_succ_apply', hl]
  | succ n ih =>
    have hn' : n < k + l := by omega
    have hj : G.s ⟨n, hn'⟩ = ⟨n+1, hn⟩ := by
      rw [hs]; exact Fin.ext (Nat.mod_eq_of_lt hn)
    have ih := ih hn'
    have hr := rk_succ W.val ⟨n, hn'⟩ false
    dsimp only at hr ih ⊢
    rw [hr, ← hj]
    cases h : W.val ⟨n, hn'⟩
    · have h2 := G.r_false ⟨n, hn'⟩ (by rw [hw]; exact h)
      have h3 : rk W.val n false < l := rk_lt W ⟨n, hn'⟩ false h
      apply G.p.injective
      rw [h2.1, h2.2, ih]
      simp only [↓reduceIte]
      rw [← Function.iterate_succ_apply' (f := G.p)]
      congr 2; omega
    · rw [G.r_true _ (by rw [hw]; exact h), ih]; simp

omit [Finite R] in
theorem red_base (hs : G.s = cycP (k+l)) (hw : G.w = W.val) (hkl : 0 < k+l) (ρ : R)
    (h0 : G.r ⟨0, hkl⟩ = G.p ρ) (hl : G.p^[l] ρ = ρ) (i : Fin (k+l)) (hi : W.val i = false) :
    G.base i = G.p^[(l - rk W.val i.val false) % l] ρ := by
  have h3 : rk W.val i.val false < l := rk_lt W i false hi
  have h4 : G.base i = G.p^[l - rk W.val i.val false] ρ := by
    apply G.p.injective
    rw [(G.r_false i (by rw [hw]; exact hi)).2, r_iter hs hw hkl ρ h0 hl i,
      ← Function.iterate_succ_apply' (f := G.p)]
    congr 2; omega
  by_cases h : rk W.val i.val false = 0
  · rw [h4, h]; simp [hl]
  · rw [h4, Nat.mod_eq_of_lt (by omega)]
end ranks

#print axioms one_side
#print axioms red_base
end CriticalFK.P84
