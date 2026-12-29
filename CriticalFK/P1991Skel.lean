import CriticalFK.P1991Route

/-! P1991: **the first addresses of two trees over one signed field** (`skeleton_of`): recursion over the addresses, from the roots and `kid_mate`. Deterministic. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1991
open CriticalFK.I01
open P1552 (Full Visits sideIx)
open P1998 (MovedEnds reframe)
open P598 (BornAt kid)

/-- An address and a change of time. -/
abbrev Aim := S12.Address × (ℝ≥0 ≃o ℝ≥0)

/-- An address comes before its children. -/
theorem encode_kid (b : S12.Address) (i : ℕ) : Encodable.encode b ≤ Encodable.encode (kid b i) := by
  by_cases h : b = []
  · subst h; exact Nat.zero_le _
  · have e : kid b i = b ++ [i] := by show (if b = [] then _ else _) = _; rw [ite_eq_right h]
    rw [e]
    clear h e
    induction b with
    | nil => exact Nat.zero_le _
    | cons x l ih =>
      rw [List.cons_append, Encodable.encode_list_cons, Encodable.encode_list_cons]
      refine Nat.succ_le_succ ?_
      rcases ih.lt_or_eq with h | h
      · exact (Nat.pair_lt_pair_right _ h).le
      · rw [h]

section
variable (S : S12.Address → S12.Address → (ℝ≥0 ≃o ℝ≥0) → Prop) (L : S12.Address → ℕ → Aim → ℕ → Prop)

def rootAim (b : S12.Address) : Aim := (b,if h : ∃ Θ, S b b Θ then h.choose else OrderIso.refl _)
def stepAim (b : S12.Address) (i : ℕ) (x : Aim) : Aim :=
  if h : ∃ i' Θ', S (kid b i) (kid x.1 i') Θ' ∧ L b i x i' then (kid x.1 h.choose,h.choose_spec.choose) else (kid x.1 0,OrderIso.refl _)
/-- The partners, by recursion over the reversed address. -/
def aimRev : List ℕ → Aim
  | [] => rootAim S []
  | [i] => if i = 0 then rootAim S [0] else stepAim S L [] (i - 1) (rootAim S [])
  | i :: j :: t => stepAim S L (j :: t).reverse i (aimRev (j :: t))
def aimOf (b : S12.Address) : Aim := aimRev S L b.reverse

theorem aimOf_kid (b : S12.Address) (i : ℕ) : aimOf S L (kid b i) = stepAim S L b i (aimOf S L b) := by
  by_cases h : b = []
  · subst h
    show aimRev S L [i + 1] = _
    unfold aimRev
    rw [ite_eq_right (Nat.succ_ne_zero i)]; rfl
  · have e : kid b i = b ++ [i] := by show (if b = [] then _ else _) = _; rw [ite_eq_right h]
    unfold aimOf
    rw [e, List.reverse_append]
    obtain ⟨j,t,ht⟩ := List.exists_cons_of_ne_nil (show b.reverse ≠ [] by simpa using h)
    rw [ht]
    show stepAim S L (j :: t).reverse i _ = _
    rw [← ht, List.reverse_reverse]

/-- **Recursion over the addresses** below m. -/
theorem exists_aims {m : ℕ} (h0 : Encodable.encode ([] : S12.Address) < m → ∃ Θ, S [] [] Θ) (h1 : Encodable.encode ([0] : S12.Address) < m → ∃ Θ, S [0] [0] Θ)
    (hk : ∀ b i (x : Aim), Encodable.encode b < m → Encodable.encode (kid b i) < m → S b x.1 x.2 → ∃ i' Θ', S (kid b i) (kid x.1 i') Θ' ∧ L b i x i') :
    ∃ f : S12.Address → Aim, (f []).1 = [] ∧ (f [0]).1 = [0] ∧ (∀ b, Encodable.encode b < m → S b (f b).1 (f b).2) ∧
      ∀ b i, Encodable.encode b < m → Encodable.encode (kid b i) < m → ∃ i', (f (kid b i)).1 = kid (f b).1 i' ∧ L b i (f b) i' := by
  have key : ∀ b, Encodable.encode b < m → S b (aimOf S L b).1 (aimOf S L b).2 := by
    refine K13.address_cases _ (fun h => ?_) (fun h => ?_) fun b i ih h => ?_
    · show S [] (rootAim S []).1 (rootAim S []).2
      unfold rootAim; rw [dite_eq_left (h0 h)]; exact (h0 h).choose_spec
    · have e : aimOf S L [0] = rootAim S [0] := by show aimRev S L [0] = _; unfold aimRev; rw [ite_eq_left rfl]
      rw [e]; unfold rootAim; rw [dite_eq_left (h1 h)]; exact (h1 h).choose_spec
    · have hb := (encode_kid b i).trans_lt h
      have H := hk b i _ hb h (ih hb)
      have e : aimOf S L (K13.kid b i) = _ := aimOf_kid S L b i
      rw [e]; unfold stepAim; rw [dite_eq_left H]; exact H.choose_spec.choose_spec.1
  refine ⟨aimOf S L,rfl,?_,key,fun b i hb h => ?_⟩
  · have e : aimOf S L [0] = rootAim S [0] := by show aimRev S L [0] = _; unfold aimRev; rw [ite_eq_left rfl]
    rw [e]; rfl
  · have H := hk b i _ hb h (key b hb)
    rw [aimOf_kid S L b i]; unfold stepAim; rw [dite_eq_left H]
    exact ⟨_,rfl,H.choose_spec.choose_spec.2⟩
end

/-- **The first m addresses.** -/
theorem skeleton_of {z a : ℂ} {VV O : Window} {n m : ℕ} {w w' : Full} {V V' : Visits} (ha : a ≠ 0) (hd : Function.Injective w.1.1.2.1.1.1.2)
    (F : Fine w V) (F' : Fine w' V') (E : MovedEnds z a VV O n w.2 w'.2) (T : TwinCallers z a w V w' V') (R : TwinRoots z a w V w' V') (hmn : m ≤ n)
    (hb : ∀ b, Encodable.encode b < m → (V b).caller < n ∧ (V b).goal < n) : P1622.Skeleton m (reframe z a w.1.1) w'.1.1 := by
  obtain ⟨R1,R2⟩ := R
  have root : ∀ (b : S12.Address) (c : Bool), (V b).Enters w.2.1 (K13.rootCaller w.2.1 c) true (K13.caller w.2.1 (K13.rootCaller w.2.1 true)).interiorSide w.2.2 →
      (V' b).Enters w'.2.1 (K13.rootCaller w'.2.1 c) true (K13.caller w'.2.1 (K13.rootCaller w'.2.1 true)).interiorSide w'.2.2 → (V b).caller < n →
      ∃ Θ, Mate z a w V w' V' b b Θ := fun b c e e' hc => by
    obtain ⟨r1,r2,r3⟩ := R2 c
    rw [r1] at r3
    exact fresh_mate ha F F' E T r2 r3 e e' (by rw [e.up, e'.up, R1]) E.spot hc
  obtain ⟨f,f0,f1,f2,f3⟩ := exists_aims (fun b b' Θ => Mate z a w V w' V' b b' Θ)
    (fun b i x i' => ∀ t σ, (V b).Cut w.2.1 i (t,σ) → (V' x.1).Cut w'.2.1 i' (x.2 t,σ)) (m := m)
    (fun h => root [] true F.tour.1.blue F'.tour.1.blue (hb _ h).1) (fun h => root [0] false F.tour.1.red F'.tour.1.red (hb _ h).1)
    (fun b i x _ h hx => kid_mate ha F F' E T hx i (hb _ h).1 (hb _ h).2)
  refine ⟨fun b => (f b).1,fun b => shifted (f b).2 (V b).start,f0,f1,fun b h => ?_,fun b i h h' => ?_⟩
  · exact route_of ha hd F F' (shared_of F E T (f2 b h) (hb b h).1 (hb b h).2) hmn
  · obtain ⟨i',e,hi⟩ := f3 b i h h'
    refine ⟨i',e,fun k τ hk => (F'.births.born _ _ _ _).2 ?_⟩
    rw [(f2 b h).start_add]
    exact hi _ _ ((F.births.born b i k τ).1 hk)

end CriticalFK.P1991
