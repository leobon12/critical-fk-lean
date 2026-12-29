import CriticalFK.P84Disks

/-! The ring gluing of two disks is an abstract colored sphere. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P84
open Equiv ST1 S03 RingData

/-- Triangles of the glued map from triangles outside. -/
theorem RingData.tri_glue {R I : Type} [Finite I] (G : RingData R I) (cr : G.Y → Prop)
    (hr : ∀ i b, cr (.inr (i, b))) (hb : ∀ i, ¬ cr (.inl (G.base i)))
    (h : ∀ x, (∀ i, G.base i ≠ x) → Tri G.p (fun x => cr (.inl x)) x) (y : G.Y) :
    Tri G.gNext cr y := by
  have hbase : ∀ i, Tri G.gNext cr (.inl (G.base i)) := by
    intro i
    unfold Tri
    rw [G.gNext_base, G.gNext_same, G.gNext_diff]
    exact ⟨rfl, by simp, Or.inl ⟨hb i, hr _ _, hr _ _⟩⟩
  rcases y with x | ⟨i, b⟩
  · by_cases hx : ∃ i, G.base i = x
    · obtain ⟨i, rfl⟩ := hx; exact hbase i
    · have h1 : ∀ i, G.base i ≠ x := fun i hi => hx ⟨i, hi⟩
      have h2 := G.p_out x h1
      have h3 := G.p_out _ h2
      obtain ⟨t1, t2, t3⟩ := h x h1
      unfold Tri
      rw [G.gNext_out x h1, G.gNext_out _ h2, G.gNext_out _ h3]
      exact ⟨by rw [t1], fun he => t2 (Sum.inl.inj he), t3⟩
  · have h1 := (hbase i).next
    rw [G.gNext_base] at h1
    have h2 := h1.next
    rw [G.gNext_same] at h2
    by_cases hc : b = G.w i
    · rw [hc]; exact h1
    · have : b = !G.w i := by revert hc; cases b <;> cases G.w i <;> simp
      rw [this]; exact h2

theorem rot_sum {X Z : Type} (a p : Perm X) (a' p' : Perm Z) :
    rot (Equiv.sumCongr a a') (Equiv.sumCongr p p') = Equiv.sumCongr (rot a p) (rot a' p') := by
  ext x; rcases x with x | x <;> rfl

theorem dA_invol {k : ℕ} (D : Disk k) (x : DiskDart D) : dA D (dA D x) = x := by
  rcases disk_cases D with ⟨-, h⟩ | ⟨r, c, h, -⟩
  · exact isEmptyElim x
  · exact h.invol x

theorem dA_ne {k : ℕ} (D : Disk k) (x : DiskDart D) : dA D x ≠ x := by
  rcases disk_cases D with ⟨-, h⟩ | ⟨r, c, h, -⟩
  · exact isEmptyElim x
  · exact h.ne x

theorem glue_sphere {k l : ℕ} (hkl : 0 < k + l) (w : RingWord k l) (D : Disk k) (E : Disk l) :
    ∃ (al ph : Perm (RingDart D E)) (c : RingDart D E → Bool),
      (∀ y, al y = ringFlip D E y) ∧ (∀ y, ph y = ringNext w D E y) ∧
      (∀ i b, c (.inr (i, b)) = b) ∧
      ∀ r, ringCrossed D E r → c r = true → ASphere al ph (ringCrossed D E) r c := by
  obtain ⟨G, ha, hp, hw, hs, hb, hf, hn⟩ := glue_exists hkl w D E
  obtain ⟨cD, hcD, hbD⟩ := disk_color D
  obtain ⟨cE, hcE, hbE⟩ := disk_color E
  have hblue : ∀ i, G.w i = true → ∃ m d, boundaryDart D m = some d ∧ G.base i = .inl d := by
    intro i hi
    have h := hb i
    rw [hw] at hi
    unfold ringBase at h
    rw [ite_eq_left hi, Option.map_eq_some_iff] at h
    obtain ⟨d, h1, h2⟩ := h
    exact ⟨_, d, h1, (Sum.inl.inj h2).symm⟩
  have hred : ∀ i, G.w i = false → ∃ m d, boundaryDart E m = some d ∧ G.base i = .inr d := by
    intro i hi
    have h := hb i
    rw [hw] at hi
    unfold ringBase at h
    rw [ite_eq_right (by simp [hi]), Option.map_eq_some_iff] at h
    obtain ⟨d, h1, h2⟩ := h
    exact ⟨_, d, h1, (Sum.inl.inj h2).symm⟩
  have hap : ∀ x, G.a (.inl x) = .inl (dA D x) := fun x => by rw [ha]; rfl
  have hap' : ∀ x, G.a (.inr x) = .inr (dA E x) := fun x => by rw [ha]; rfl
  have hpp : ∀ x, G.p (.inl x) = .inl (dP D x) := fun x => by rw [hp]; rfl
  have hpp' : ∀ x, G.p (.inr x) = .inr (dP E x) := fun x => by rw [hp]; rfl
  let cR : DiskDart D ⊕ DiskDart E → Bool := Sum.elim cD (fun x => !cE x)
  let c : RingDart D E → Bool := Sum.elim cR (fun x => x.2)
  have hbc : ∀ i, cR (G.base i) = G.w i := by
    intro i
    cases hi : G.w i
    · obtain ⟨m, d, h1, h2⟩ := hred i hi
      rw [h2]; change (!cE d) = false; rw [(hbE m d h1).1]; rfl
    · obtain ⟨m, d, h1, h2⟩ := hblue i hi
      rw [h2]; exact (hbD m d h1).1
  have hcR : ∀ x, cR (G.a x) = cR (G.p x) := by
    rintro (x | x)
    · rw [hap, hpp]; exact hcD.1 x
    · rw [hap', hpp']; exact congrArg Bool.not (hcE.1 x)
  have hbx : ∀ i, ¬ ringCrossed D E (.inl (G.base i)) := by
    intro i
    cases hi : G.w i
    · obtain ⟨m, d, h1, h2⟩ := hred i hi
      rw [h2]; exact (hbE m d h1).2
    · obtain ⟨m, d, h1, h2⟩ := hblue i hi
      rw [h2]; exact (hbD m d h1).2
  have hcol : Col G.gFlip G.gNext (ringCrossed D E) c := by
    constructor
    · rintro (x | ⟨i, b⟩)
      · change cR (G.a x) = _
        rw [hcR]
        by_cases hx : ∃ i, G.base i = x
        · obtain ⟨i, rfl⟩ := hx
          obtain ⟨j, h1, h2⟩ := G.p_base i
          rw [G.gNext_base, h2, hbc, h1]; rfl
        · rw [G.gNext_out x (fun i hi => hx ⟨i, hi⟩)]; rfl
      · have h1 : c (G.gFlip (.inr (i, b))) = !b := by cases b <;> rfl
        rw [h1]
        by_cases hc : b = G.w i
        · subst hc; rw [G.gNext_same]; rfl
        · have : b = !G.w i := by revert hc; cases b <;> cases G.w i <;> simp
          subst this
          rw [G.gNext_diff, Bool.not_not]; exact (hbc i).symm
    · rintro ((x | x) | ⟨i, b⟩)
      · change diskCrossed D x ↔ cD x ≠ cR (G.a (.inl x))
        rw [hap]; exact hcD.2 x
      · change diskCrossed E x ↔ (!cE x) ≠ cR (G.a (.inr x))
        rw [hap', hcE.2 x]
        change _ ↔ (!cE x) ≠ !cE (dA E x)
        simp
      · refine iff_of_true trivial ?_
        cases b <;> simp [c, gFlip]
  have hI : Nonempty (Fin (k+l)) := ⟨⟨0, hkl⟩⟩
  have hconn : Conn G.gFlip G.gNext := by
    refine G.conn_of_base hI ?_
    intro Q hQ hQb
    rintro (x | x)
    · rcases disk_cases D with ⟨-, h⟩ | ⟨r, c', h, -⟩
      · exact isEmptyElim x
      · obtain ⟨i, hi⟩ := (word_blue w).mpr h.pos
        obtain ⟨m, d, h1, h2⟩ := hblue i (by rw [hw]; exact hi)
        refine (h.conn d x (fun z => Q (.inl z)) (fun z => ?_)).mp (h2 ▸ hQb i)
        dsimp only; rw [← hap, ← hpp]; exact hQ _
    · rcases disk_cases E with ⟨-, h⟩ | ⟨r, c', h, -⟩
      · exact isEmptyElim x
      · obtain ⟨i, hi⟩ := (word_red w).mpr h.pos
        obtain ⟨m, d, h1, h2⟩ := hred i (by rw [hw]; exact hi)
        refine (h.conn d x (fun z => Q (.inr z)) (fun z => ?_)).mp (h2 ▸ hQb i)
        dsimp only; rw [← hap', ← hpp']; exact hQ _
  have heuler : 2 * (cyc G.nextP + cyc (rot G.flipP G.nextP)) = Nat.card G.Y + 4 := by
    have h1 := G.euler_identity
    have h2 := disk_euler D
    have h3 := disk_euler E
    have h4 : one G.HasBlue = one (0 < k) := by
      unfold one HasBlue; rw [hw, word_blue]
    have h5 : one G.HasRed = one (0 < l) := by
      unfold one HasRed; rw [hw, word_red]
    rw [G.card_Y, Nat.card_sum]
    rw [h4, h5, ha, hp, rot_sum, cyc_sum, cyc_sum] at h1
    rw [Nat.card_eq_fintype_card (α := Fin _), Fintype.card_fin] at h1 ⊢
    omega
  have hpb : ∀ x, (∃ i, G.base i = G.p x) ↔ ∃ i, G.base i = x := by
    intro x
    constructor
    · intro h
      by_contra hx
      obtain ⟨i, hi⟩ := h
      exact G.p_out x (fun i hi => hx ⟨i, hi⟩) i hi
    · rintro ⟨i, rfl⟩
      obtain ⟨j, -, hj⟩ := G.p_base i
      exact ⟨j, hj.symm⟩
  have htri : ∀ x, (∀ i, G.base i ≠ x) → Tri G.p (fun x => ringCrossed D E (.inl x)) x := by
    rintro (x | x) hx
    · rcases disk_cases D with ⟨-, h⟩ | ⟨r, c', h, hbr⟩
      · exact isEmptyElim x
      · have hnot : ¬ (dP D).SameCycle r x := by
          intro hs
          obtain ⟨i, hi⟩ := (word_blue w).mpr h.pos
          obtain ⟨m, d, h1, h2⟩ := hblue i (by rw [hw]; exact hi)
          rw [hbr] at h1; cases h1
          have hr : (dP D).SameCycle ((dP D)^[m] r) x :=
            (show (dP D).SameCycle r ((dP D)^[m] r) from
              ⟨m, by rw [zpow_natCast, Perm.coe_pow]⟩).symm.trans hs
          have := sameCycle_inv (dP D) (fun z => ∃ i, G.base i = .inl z) (fun z => by
            apply propext
            rw [← hpp]; exact hpb _) hr
          obtain ⟨j, hj⟩ := this.mp ⟨i, h2⟩
          exact hx j hj
        exact (Tri.map (Sum.inl : DiskDart D → DiskDart D ⊕ DiskDart E) Sum.inl_injective (fun z => (hpp z).symm)
          (fun z => Iff.rfl)).mp (h.tri x hnot)
    · rcases disk_cases E with ⟨-, h⟩ | ⟨r, c', h, hbr⟩
      · exact isEmptyElim x
      · have hnot : ¬ (dP E).SameCycle r x := by
          intro hs
          obtain ⟨i, hi⟩ := (word_red w).mpr h.pos
          obtain ⟨m, d, h1, h2⟩ := hred i (by rw [hw]; exact hi)
          rw [hbr] at h1; cases h1
          have hr : (dP E).SameCycle ((dP E)^[m] r) x :=
            (show (dP E).SameCycle r ((dP E)^[m] r) from
              ⟨m, by rw [zpow_natCast, Perm.coe_pow]⟩).symm.trans hs
          have := sameCycle_inv (dP E) (fun z => ∃ i, G.base i = .inr z) (fun z => by
            apply propext
            rw [← hpp']; exact hpb _) hr
          obtain ⟨j, hj⟩ := this.mp ⟨i, h2⟩
          exact hx j hj
        exact (Tri.map (Sum.inr : DiskDart E → DiskDart D ⊕ DiskDart E) Sum.inr_injective (fun z => (hpp' z).symm)
          (fun z => Iff.rfl)).mp (h.tri x hnot)
  refine ⟨G.flipP, G.nextP, c, hf, hn, fun _ _ => rfl, fun r hr hrc => ?_⟩
  refine ⟨(G.gFlip_invol).mpr ?_, ?_, hconn, heuler, hcol,
    G.tri_glue _ (fun _ _ => trivial) hbx htri, hrc, ?_⟩
  · rintro (x | x)
    · rw [hap, hap, dA_invol]
    · rw [hap', hap', dA_invol]
  · rintro ((x | x) | ⟨i, b⟩) h
    · change (Sum.inl (G.a (.inl x)) : G.Y) = _ at h
      rw [hap] at h
      exact dA_ne D x (Sum.inl.inj (Sum.inl.inj h))
    · change (Sum.inl (G.a (.inr x)) : G.Y) = _ at h
      rw [hap'] at h
      exact dA_ne E x (Sum.inr.inj (Sum.inl.inj h))
    · cases b <;> (injection h with h; injection h with _ h; cases h)
  · have := (hcol.2 r).mp hr
    rw [hrc] at this
    revert this
    change _ → c (G.gFlip r) = false
    cases c (G.gFlip r) <;> simp

#print axioms glue_sphere
end CriticalFK.P84
