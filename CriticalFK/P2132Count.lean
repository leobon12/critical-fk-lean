import CriticalFK.P2132Defs

/-! P2132: counting. On one rim the far pairs which are near on their loop are few in every window; so few slots belong to `P2051.TwoAt`. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2132
open I01 P1856 P2051

/-! ### Numbers -/

theorem diam_card {A : Set ℕ} {L : ℕ} (h : ∀ p ∈ A, ∀ q ∈ A, p ≤ q → q ≤ p + L) : A.encard ≤ (L + 1 : ℕ) := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  have hsub : A ⊆ (Finset.Icc (sInf A) (sInf A + L) : Finset ℕ) := fun q hq => by
    have h1 := Nat.sInf_le hq
    simpa using ⟨h1, h _ (Nat.sInf_mem hA) q hq h1⟩
  refine (encard_le_encard hsub).trans ?_
  rw [encard_coe_eq_coe_finsetCard, Nat.card_Icc]
  exact_mod_cast (by omega)

theorem window_card {A : Set ℕ} {L R M : ℕ} (hM : ∀ p ∈ A, ∀ q ∈ A, q ≤ p + M) (h : ∀ p ∈ A, ∀ q ∈ A, p ≤ q → q ≤ p + R → q ≤ p + L) :
    A.encard ≤ ((M / (R + 1) + 1) * (L + 1) : ℕ) := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  set a := sInf A with ha
  have a1 : ∀ q ∈ A, a ≤ q ∧ q ≤ a + M := fun q hq => ⟨Nat.sInf_le hq, hM _ (Nat.sInf_mem hA) q hq⟩
  let B : ℕ → Set ℕ := fun i => {q ∈ A | (q - a) / (R + 1) = i}
  have hsub : A ⊆ ⋃ i ∈ Finset.range (M / (R + 1) + 1), B i := fun q hq => by
    refine mem_iUnion₂.2 ⟨(q - a) / (R + 1), Finset.mem_range.2 ?_, hq, rfl⟩
    have := Nat.div_le_div_right (c := R + 1) (show q - a ≤ M by have := a1 q hq; omega)
    omega
  have hB : ∀ i, (B i).encard ≤ (L + 1 : ℕ) := fun i => diam_card fun p hp q hq hpq => by
    refine h p hp.1 q hq.1 hpq ?_
    have h1 := Nat.div_add_mod (p - a) (R + 1)
    have h2 := Nat.div_add_mod (q - a) (R + 1)
    rw [hp.2] at h1
    rw [hq.2] at h2
    have h3 := Nat.mod_lt (q - a) (show 0 < R + 1 by omega)
    have := (a1 p hp.1).1
    have := (a1 q hq.1).1
    omega
  have key : ∀ I : Finset ℕ, (⋃ i ∈ I, B i).encard ≤ (I.card * (L + 1) : ℕ) := fun I => by
    induction I using Finset.induction_on with
    | empty => simp
    | insert i I hi ih =>
      rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem hi]
      refine (encard_union_le _ _).trans ((add_le_add (hB i) ih).trans ?_)
      rw [← Nat.cast_add]; exact_mod_cast (by ring_nf; omega)
  refine (encard_le_encard hsub).trans ((key _).trans ?_)
  rw [Finset.card_range]

section rim
variable {S : Scene} {q : ℕ × ℕ} {L R M : ℕ}

/-- Places with a far partner above. -/
def Up (S : Scene) (q : ℕ × ℕ) (L R : ℕ) : Set ℕ := {p | ∃ p' t t', At S q p t ∧ At S q p' t' ∧ p + 2 * R ≤ p' ∧ Within S L t t'}
/-- Places with a far partner below. -/
def Down (S : Scene) (q : ℕ × ℕ) (L R : ℕ) : Set ℕ := {p | ∃ p' t t', At S q p t ∧ At S q p' t' ∧ p' + 2 * R ≤ p ∧ Within S L t t'}

theorem up_card (O : RimOrder S q) (hLR : L < R) {A : Set ℕ} (hA : A ⊆ Up S q L R) (hM : ∀ p ∈ A, ∀ p' ∈ A, p' ≤ p + M) :
    A.encard ≤ ((M / (R + 1) + 1) * (L + 1) : ℕ) := by
  refine window_card hM fun p₁ h₁ p₂ h₂ h h' => ?_
  obtain ⟨p₁', t₁, t₁', a1, a2, a3, a4⟩ := hA h₁
  obtain ⟨p₂', t₂, t₂', b1, b2, b3, b4⟩ := hA h₂
  have s := O.between _ _ _ _ _ _ a1 b1 a2 h (by omega) a4.same
  rcases O.low L _ _ _ _ _ _ a1 b1 b2 h (by omega) s b4 with k | k <;> omega

theorem down_card (O : RimOrder S q) (hLR : L < R) {A : Set ℕ} (hA : A ⊆ Down S q L R) (hM : ∀ p ∈ A, ∀ p' ∈ A, p' ≤ p + M) :
    A.encard ≤ ((M / (R + 1) + 1) * (L + 1) : ℕ) := by
  refine window_card hM fun p₁ h₁ p₂ h₂ h h' => ?_
  obtain ⟨p₁', t₁, t₁', a1, a2, a3, a4⟩ := hA h₁
  obtain ⟨p₂', t₂, t₂', b1, b2, b3, b4⟩ := hA h₂
  have s := O.between _ _ _ _ _ _ b2 a1 b1 (by omega) h b4.symm.same
  rcases O.high L _ _ _ _ _ _ a2 a1 b1 (by omega) h (s.symm.trans b4.symm.same) a4.symm with k | k <;> omega
end rim

/-- Slots on a line, counted by the place on the rim. -/
theorem line_card {A : Set ℕ} {σ w : ℤ} {T : Set ℕ} (h : ∀ n ∈ T, ∃ p ∈ A, (n : ℤ) = σ * p + w) : T.encard ≤ A.encard := by
  have : T ⊆ (fun p : ℕ => (σ * p + w).toNat) '' A := fun n hn => by
    obtain ⟨p, hp, e⟩ := h n hn
    exact ⟨p, hp, by dsimp only; rw [← e]; simp⟩
  exact (encard_le_encard this).trans (encard_image_le _ _)

/-- **The count for one pair of lines.** -/
theorem two_card {S : Scene} {Z : Set ℂ} {β : ℝ} {k y : ℕ} {l l' : (ℕ × ℕ) × ℤ × ℤ} {L R M : ℕ} (hl : Line S k y l.1 l.2.1 l.2.2) (hl' : Line S k y l'.1 l'.2.1 l'.2.2)
    (hne : l ≠ l') (O : ∀ q, RimOrder S q) (X : RimsApart S) (hL : L = ⌊β * S.real.scale⌋₊) (hLR : L < R)
    (hsep : l.1 = l'.1 → l.2.1 = l'.2.1 → (2 * R : ℤ) ≤ |l.2.2 - l'.2.2|) (hM : ∀ n v, Slot S k y n v → n ≤ M) :
    (TwoAt S Z β k y l l').encard ≤ ((2 * R + 1) + 2 * ((M / (R + 1) + 1) * (L + 1)) + (2 * L + 3) : ℕ) := by
  obtain ⟨q, σ, w⟩ := l
  obtain ⟨q', σ', w'⟩ := l'
  have hσ : σ = 1 ∨ σ = -1 := line_sign hl
  have hσ' : σ' = 1 ∨ σ' = -1 := line_sign hl'
  -- what one slot gives
  have read : ∀ n ∈ TwoAt S Z β k y (q,σ,w) (q',σ',w'), n ≤ M ∧ ∃ p p' t t', At S q p t ∧ At S q' p' t' ∧ (n : ℤ) = σ * p + w ∧ (n : ℤ) = σ' * p' + w' ∧
      Within S L t t' := by
    rintro n ⟨⟨v, hv⟩, a, a', p, p', t, t', -, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    exact ⟨hM n v hv, p, p', t, t', ⟨⟨a, h1, h3⟩, h5⟩, ⟨⟨a', h2, h4⟩, h6⟩, h7, h8, hL ▸ within_of h9⟩
  by_cases hq : q = q'
  · subst hq
    -- far partners
    let I : Set ℕ := {p | ∃ n : ℕ, n ≤ M ∧ (n : ℤ) = σ * p + w}
    have hI : ∀ p ∈ I, ∀ p' ∈ I, p' ≤ p + M := by
      rintro p ⟨n, h1, h2⟩ p' ⟨n', h1', h2'⟩
      rcases hσ with rfl | rfl <;> omega
    have cu := up_card (M := M) (O q) hLR (inter_subset_left : Up S q L R ∩ I ⊆ _) fun p hp p' hp' => hI p hp.2 p' hp'.2
    have cd := down_card (M := M) (O q) hLR (inter_subset_left : Down S q L R ∩ I ⊆ _) fun p hp p' hp' => hI p hp.2 p' hp'.2
    let N : Set ℕ := {p | σ' = -σ ∧ ∃ p' : ℕ, σ * p + w = σ' * p' + w' ∧ p' < p + 2 * R ∧ p < p' + 2 * R}
    have cn : N.encard ≤ (2 * R + 1 : ℕ) := diam_card fun p hp p₁ hp₁ _ => by
      obtain ⟨e, p', h1, h2, h3⟩ := hp
      obtain ⟨-, p₁', h1', h2', h3'⟩ := hp₁
      subst e
      rcases hσ with rfl | rfl <;> omega
    have hsub : (TwoAt S Z β k y (q,σ,w) (q,σ',w')).encard ≤ (N ∪ (Up S q L R ∩ I ∪ Down S q L R ∩ I)).encard := by
      refine line_card (σ := σ) (w := w) fun n hn => ?_
      obtain ⟨hn, p, p', t, t', h1, h2, h3, h4, h5⟩ := read n hn
      refine ⟨p, ?_, h3⟩
      by_cases u : p + 2 * R ≤ p'
      · exact .inr (.inl ⟨⟨p', t, t', h1, h2, u, h5⟩, n, hn, h3⟩)
      by_cases d : p' + 2 * R ≤ p
      · exact .inr (.inr ⟨⟨p', t, t', h1, h2, d, h5⟩, n, hn, h3⟩)
      refine .inl ⟨?_, p', by rw [← h3, ← h4], by omega, by omega⟩
      by_contra hs
      have e : σ = σ' := by rcases hσ with rfl | rfl <;> rcases hσ' with rfl | rfl <;> simp_all
      subst e
      have h6 := hsep rfl rfl
      dsimp only at h6
      have h7 : w - w' = σ * ((p' : ℤ) - p) := by linarith
      have h8 : |w - w'| = |(p' : ℤ) - p| := by rw [h7]; rcases hσ with rfl | rfl <;> simp [abs_sub_comm]
      rw [h8] at h6
      have : |(p' : ℤ) - p| < 2 * R := abs_lt.2 ⟨by omega, by omega⟩
      omega
    refine hsub.trans ((encard_union_le _ _).trans ((add_le_add cn ((encard_union_le _ _).trans (add_le_add cu cd))).trans ?_))
    exact_mod_cast (by omega)
  · let A : Set ℕ := {p | p ≤ L}
    let T : Set ℕ := {p | (∃ t, At S q p t) ∧ ∀ p₀ t₀, At S q p₀ t₀ → p₀ ≤ p + L}
    have cA : A.encard ≤ (L + 1 : ℕ) := diam_card fun p _ p' (h : p' ≤ L) _ => by omega
    have cT : T.encard ≤ (L + 1 : ℕ) := diam_card fun p hp p' ⟨⟨t, h⟩, _⟩ _ => hp.2 p' t h
    let D : Set ℕ := {n | (n : ℤ) = σ' * (0 : ℕ) + w'}
    have cD : D.encard ≤ (0 + 1 : ℕ) := diam_card fun n (h : (n : ℤ) = _) n' (h' : (n' : ℤ) = _) _ => by omega
    have hsub : TwoAt S Z β k y (q,σ,w) (q',σ',w') ⊆ {n | ∃ p ∈ A ∪ T, (n : ℤ) = σ * p + w} ∪ D := fun n hn => by
      obtain ⟨-, p, p', t, t', h1, h2, h3, h4, h5⟩ := read n hn
      rcases X k y _ _ hl hl' hq L p p' t t' h1 h2 h5 with h | h | h
      · exact .inl ⟨p, .inl h, h3⟩
      · subst h; exact .inr h4
      · exact .inl ⟨p, .inr ⟨⟨t, h1⟩, h⟩, h3⟩
    refine (encard_le_encard hsub).trans ((encard_union_le _ _).trans ((add_le_add ((line_card (σ := σ) (w := w) fun n hn => hn).trans
      ((encard_union_le A T).trans (add_le_add cA cT))) cD).trans ?_))
    exact_mod_cast (by omega)

end CriticalFK.P2132
