import CriticalFK.P2002Walk

/-! P2002: the order of the detachments of fixed children does not change from some size on. So "n is a member of the piece" and "the window is
clean" are settled. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2002
open S08 I01 P1153 P1374 P1484 P1948

/-- True at all large sizes, or false at all large sizes. -/
def Settled (P : ℕ → Prop) : Prop := (∀ᶠ j in atTop, P j) ∨ ∀ᶠ j in atTop, ¬ P j

theorem Settled.const (P : Prop) : Settled fun _ => P := by
  by_cases h : P
  · exact Or.inl (.of_forall fun _ => h)
  · exact Or.inr (.of_forall fun _ => h)

theorem Settled.not {P : ℕ → Prop} (h : Settled P) : Settled fun j => ¬ P j :=
  h.symm.imp id fun h => h.mono fun _ h h' => h' h

theorem Settled.and {P Q : ℕ → Prop} (h : Settled P) (h' : Settled Q) : Settled fun j => P j ∧ Q j := by
  rcases h with h | h
  · rcases h' with h' | h'
    · exact Or.inl (h.and h')
    · exact Or.inr (h'.mono fun _ h h' => h h'.2)
  · exact Or.inr (h.mono fun _ h h' => h h'.1)

theorem Settled.all {ι : Type*} (F : Finset ι) {P : ι → ℕ → Prop} (h : ∀ i ∈ F, Settled (P i)) : Settled fun j => ∀ i ∈ F, P i j := by
  by_cases h1 : ∀ i ∈ F, ∀ᶠ j in atTop, P i j
  · exact Or.inl ((eventually_all_finset _).2 h1)
  · push Not at h1
    obtain ⟨i, hi, h2⟩ := h1
    exact Or.inr (((h i hi).resolve_left (not_eventually.2 h2)).mono fun j h3 h4 => h3 (h4 i hi))

theorem Settled.option (i : Option ℕ) {P : ℕ → ℕ → Prop} (h : ∀ n, Settled (P n)) : Settled fun j => ∀ n ∈ i, P n j := by
  cases i with
  | none => exact Or.inl (.of_forall fun j n hn => by cases hn)
  | some n =>
    refine (h n).imp (fun h => h.mono fun j h m hm => ?_) fun h => h.mono fun j h h' => h (h' n rfl)
    cases hm; exact h

theorem Settled.congr {P Q : ℕ → Prop} (h : Settled P) (h' : ∀ᶠ j in atTop, (P j ↔ Q j)) : Settled Q :=
  h.imp (fun h => by filter_upwards [h, h'] with j h1 h2 using h2.1 h1) fun h => by filter_upwards [h, h'] with j h1 h2 using fun h3 => h1 (h2.2 h3)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω}

/-- The steps of all children, with a settled order. -/
theorem steps (H : P1587.Fine p ω) (A : S12.Address) : ∃ I : ℕ → ℕ → ℕ, (∀ n, ∀ᶠ j in atTop, ∀ d, finiteCaller (p.finite j ω) A = some d →
    ∀ l, Out (p.finite j ω).2.1 d n l ↔ l = I n j) ∧ ∀ n m, Settled fun j => I n j < I m j := by
  obtain ⟨v, hv⟩ := P1160.present_all H.good A
  choose I τ h0 h1 h2 using kid_out H hv
  refine ⟨I, h2, fun n m => ?_⟩
  rcases lt_trichotomy (τ n) (τ m) with h | h | h
  · exact Or.inl (lt_ev H.base tendsto_id (at_tendsto H.base hv (h1 n)) (at_tendsto H.base hv (h1 m)) (NNReal.coe_lt_coe.2 h))
  · exact Or.inr (((h1 n).same H.base hv (h ▸ h1 m)).mono fun j h => by omega)
  · exact Or.inr ((lt_ev H.base tendsto_id (at_tendsto H.base hv (h1 m)) (at_tendsto H.base hv (h1 n)) (NNReal.coe_lt_coe.2 h)).mono
      fun j h => not_lt.2 h.le)

/-- A child is inside a window: read from the order. -/
theorem inside_iff {k : ℕ} {x : FiniteSample k} {d : FanCaller (ST1.representative x.1.1)} {J : ℕ → ℕ} {i i' : Option ℕ} {n : ℕ}
    (hi : ∀ m ∈ i, ∀ l, Out x d m l ↔ l = J m) (hi' : ∀ m ∈ i', ∀ l, Out x d m l ↔ l = J m) (hn : ∀ l, Out x d n l ↔ l = J n) :
    (∃ l, Out x d n l ∧ Past x d i l ∧ Ahead x d i' l) ↔ (∀ m ∈ i, J m < J n) ∧ ∀ m ∈ i', J n < J m := by
  constructor
  · rintro ⟨l, h1, h2, h3⟩
    obtain rfl := (hn l).1 h1
    refine ⟨fun m hm => ?_, fun m hm => ?_⟩
    · obtain ⟨l₀, h4, h5⟩ := h2 m hm
      rwa [(hi m hm _).1 h5] at h4
    · obtain ⟨l₀, h4, h5⟩ := h3 m hm
      rwa [(hi' m hm _).1 h5] at h4
  · rintro ⟨h2, h3⟩
    exact ⟨J n, (hn _).2 rfl, fun m hm => ⟨J m, h2 m hm, (hi m hm _).2 rfl⟩, fun m hm => ⟨J m, h3 m hm, (hi' m hm _).2 rfl⟩⟩

theorem option_ev {P : ℕ → ℕ → Prop} (h : ∀ n, ∀ᶠ j in atTop, P n j) (i : Option ℕ) : ∀ᶠ j in atTop, ∀ n ∈ i, P n j := by
  cases i with
  | none => exact .of_forall fun j n hn => by cases hn
  | some n => exact (h n).mono fun j h m hm => by cases hm; exact h

/-- **Clean windows are clean at all large sizes, or at none.** -/
theorem clean_settled (H : P1587.Fine p ω) (A : S12.Address) (F : Finset ℕ) (i i' : Option ℕ) :
    (∀ᶠ j in atTop, ∀ d, finiteCaller (p.finite j ω) A = some d → Clean (p.finite j ω).2.1 d F i i') ∨
      ∀ᶠ j in atTop, ∀ d, finiteCaller (p.finite j ω) A = some d → ¬ Clean (p.finite j ω).2.1 d F i i' := by
  obtain ⟨I, h1, h2⟩ := steps H A
  have hset : Settled fun j => ((∀ n ∈ i, n ∈ F) ∧ ∀ n ∈ i', n ∈ F) ∧ ∀ m ∈ F, ¬ ((∀ n ∈ i, I n j < I m j) ∧ ∀ n ∈ i', I m j < I n j) :=
    (Settled.const _).and (Settled.all F fun m _ => ((Settled.option i fun n => h2 n m).and (Settled.option i' fun n => h2 m n)).not)
  have hiff : ∀ᶠ j in atTop, ∀ d, finiteCaller (p.finite j ω) A = some d → (Clean (p.finite j ω).2.1 d F i i' ↔
      ((∀ n ∈ i, n ∈ F) ∧ ∀ n ∈ i', n ∈ F) ∧ ∀ m ∈ F, ¬ ((∀ n ∈ i, I n j < I m j) ∧ ∀ n ∈ i', I m j < I n j)) := by
    filter_upwards [option_ev h1 i, option_ev h1 i', (eventually_all_finset F).2 fun m _ => h1 m] with j a1 a2 a3 d hd
    unfold Clean
    rw [and_assoc]
    refine and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun m hm => ?_
    rw [← inside_iff (J := fun n => I n j) (fun n hn => a1 n hn d hd) (fun n hn => a2 n hn d hd) (a3 m hm d hd)]
    push Not
    exact Iff.rfl
  refine hset.imp (fun h => ?_) fun h => ?_
  · filter_upwards [h, hiff] with j a1 a2 d hd using (a2 d hd).2 a1
  · filter_upwards [h, hiff] with j a1 a2 d hd using fun a3 => a1 ((a2 d hd).1 a3)

/-- **Members are settled.** -/
theorem member_settled (H : P1587.Fine p ω) {a : S12.Address} (w : Piece) (n : ℕ) :
    (∀ᶠ j in atTop, ∀ d, finiteCaller (p.finite j ω) a = some d → Member (p.finite j ω).2.1 d w n) ∨
      ∀ᶠ j in atTop, ∀ d, finiteCaller (p.finite j ω) a = some d → ¬ Member (p.finite j ω).2.1 d w n := by
  obtain ⟨b, k⟩ := w
  cases k with
  | none =>
    by_cases h : n = 0
    · exact Or.inl (.of_forall fun j d _ => h)
    · exact Or.inr (.of_forall fun j d _ => h)
  | some k =>
    obtain ⟨i, i'⟩ := k
    obtain ⟨I, h1, h2⟩ := steps H (P598.below' a b)
    have hset : Settled fun j => (∀ m ∈ i, I m j < I n j) ∧ ∀ m ∈ i', I n j < I m j :=
      (Settled.option i fun m => h2 m n).and (Settled.option i' fun m => h2 n m)
    have hiff : ∀ᶠ j in atTop, ∀ d, finiteCaller (p.finite j ω) a = some d → (Member (p.finite j ω).2.1 d (b, some (i, i')) n ↔
        (∀ m ∈ i, I m j < I n j) ∧ ∀ m ∈ i', I n j < I m j) := by
      filter_upwards [option_ev h1 i, option_ev h1 i', h1 n, H.full (P598.below' a b)] with j a1 a2 a3 ⟨d', hd', _⟩ d hd
      have hb := (caller_below hd b).symm.trans hd'
      rw [← inside_iff (J := fun n => I n j) (fun n hn => a1 n hn d' hd') (fun n hn => a2 n hn d' hd') (a3 d' hd')]
      constructor
      · rintro ⟨d'', h3, h4⟩
        cases h3.symm.trans hb
        exact h4
      · exact fun h => ⟨d', hb, h⟩
    refine hset.imp (fun h => ?_) fun h => ?_
    · filter_upwards [h, hiff] with j a1 a2 d hd using (a2 d hd).2 a1
    · filter_upwards [h, hiff] with j a1 a2 d hd using fun a3 => a1 ((a2 d hd).1 a3)

end CriticalFK.P2002
#print axioms CriticalFK.P2002.clean_settled
#print axioms CriticalFK.P2002.member_settled
