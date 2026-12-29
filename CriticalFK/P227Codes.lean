import CriticalFK.P227Same

/-! P227: one look (one picture in the window) has finitely many codes. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped Classical
namespace CriticalFK.P227
open S11

variable {ι : Type*} {F : ι → SFan} {q : ι → Set Sph} {A : List DirectedPortion} {W : Set Sph} {V : Window}

theorem finite_pi_range {α β : Type*} [Finite α] {g : ι → α → β} (h : ∀ a, (range fun i => g i a).Finite) : (range g).Finite :=
  (Set.Finite.pi' h).subset (by rintro _ ⟨i, rfl⟩ a; exact ⟨i, rfl⟩)

theorem finite_pair_range {α β : Type*} [Finite α] {f : ι → α} {g : ι → β} (h : ∀ a, (g '' {i | f i = a}).Finite) : (range fun i => (f i, g i)).Finite := by
  refine (Set.finite_iUnion fun a : α => (h a).image fun b => (a, b)).subset ?_
  rintro _ ⟨i, rfl⟩
  exact mem_iUnion.2 ⟨f i, g i, ⟨i, rfl, rfl⟩, rfl⟩

/-- All slots of the family have one look. -/
structure Looks (F : ι → SFan) (q : ι → Set Sph) (A : List DirectedPortion) (W : Set Sph) (V : Window) : Prop where
  one : ∀ i, One (F i) (q i) A W (onSphere V)
  two : ∀ i j, Two (F i) (F j) A (onSphere V)
  sub : W ⊆ onSphere V
  match_ : ∀ i j, AllMatch (F i) (F j) (q i) (q j) V

def endAt (V₀ : Window) (z : Sph) : IntervalEnd Sph := if z ∈ onSphere V₀ then .local z else .exterior 0

/-- The ends of the target interval of the marker. -/
def kap5 (S : SFan) (Q : Set Sph) (A : List DirectedPortion) (V₀ : Window) : Anc A → IntervalEnd Sph × IntervalEnd Sph := fun a =>
  if Marked S a then (endAt V₀ (S.pos (gapOf S Q a).1), endAt V₀ (S.pos (gapOf S Q a).2)) else (.exterior 0, .exterior 0)

abbrev Full (A : List DirectedPortion) : Type :=
  ((Anc A → Prop × Prop × LCode A) × Set (LCode A) × (Anc A → Prop × LCode A)) × (Anc A → Set Sph × Set Sph) × (Anc A → IntervalEnd Sph × IntervalEnd Sph)

instance : Finite (Option Bool) := Finite.of_fintype _
instance : Finite (AllTok A → Prop) := Pi.finite
instance : Finite (AllTok A → AllTok A → Prop) := Pi.finite
instance : Finite (AllTok A → AllTok A → Option Bool) := Pi.finite
instance code_fin : Finite (LCode A) := Finite.instProd
instance : Finite (Set (LCode A)) := inferInstanceAs (Finite (LCode A → Prop))
instance : Finite (Prop × LCode A) := Finite.instProd
instance : Finite (Prop × Prop × LCode A) := Finite.instProd
instance : Finite (Anc A → Prop × LCode A) := Pi.finite
instance : Finite (Anc A → Prop × Prop × LCode A) := Pi.finite

def full (S : SFan) (Q : Set Sph) (pick : Curve → Sph) (A : List DirectedPortion) (O K₂ : Set Sph) (V₀ : Window) : Full A :=
  ((kap1 S Q A O, kap3 S Q A O V₀, kap4 S Q pick A O), kap2 S Q A K₂, kap5 S Q A V₀)

/-- **Finitely many codes in one look.** -/
theorem Looks.finite (H : Looks F q A W V) (hW : IsOpen W) {K₁ W' K₂ : Set Sph} (hK₁ : IsCompact K₁) (hKW : K₁ ⊆ W) (hW' : IsOpen W') (hW'K : W' ⊆ K₁)
    (hK₂ : IsCompact K₂) (hK₂' : K₂ ⊆ W') {V₀ : Window} (h0 : onSphere V₀ ⊆ K₂) (pick : ι → Curve → Sph) :
    (range fun i => full (F i) (q i) (pick i) A (onSphere V) K₂ V₀).Finite := by
  refine finite_pair_range fun k => ?_
  let J := {i : ι // kap1 (F i) (q i) A (onSphere V) = k.1}
  have hF : Fam (fun i : J => F i.1) (fun i : J => q i.1) A W V :=
    ⟨fun i => H.one _, fun i j => H.two _ _, H.sub, fun i j => H.match_ _ _, fun i j => i.2.trans j.2.symm⟩
  have mk : ∀ {a : Curve} (ha : a ∈ A) (i j : J), Marked (F i.1) a → Marked (F j.1) a := fun ha i j h => (kap1_spec (i.2.trans j.2.symm) ha).2.1.1 h
  have f2 : (range fun i : J => kap2 (F i.1) (q i.1) A K₂).Finite := by
    refine finite_pi_range fun a => ?_
    by_cases hm : ∃ i : J, Marked (F i.1) a.1
    · obtain ⟨i₀, h₀⟩ := hm
      obtain ⟨g1, g2⟩ := hF.arcs_finite hW hK₁ hKW hW' hW'K hK₂ hK₂' a.2 (fun i => mk a.2 i₀ i h₀)
      refine (g1.prod g2).subset ?_
      rintro _ ⟨i, rfl⟩
      simp only [kap2, ite_eq_left (mk a.2 i₀ i h₀)]
      exact ⟨⟨i, rfl⟩, ⟨i, rfl⟩⟩
    · refine (Set.finite_singleton (∅, ∅)).subset ?_
      rintro _ ⟨i, rfl⟩
      simp only [kap2, ite_eq_right (fun h => hm ⟨i, h⟩)]
      exact rfl
  have f5 : (range fun i : J => kap5 (F i.1) (q i.1) A V₀).Finite := by
    refine finite_pi_range fun a => ?_
    by_cases hm : ∃ i : J, Marked (F i.1) a.1
    · obtain ⟨i₀, h₀⟩ := hm
      obtain ⟨E, hE, hE'⟩ := hF.gap_finite hW hK₂ (hK₂'.trans (hW'K.trans hKW)) a.2 (fun i => mk a.2 i₀ i h₀)
      have hE2 : (insert (IntervalEnd.exterior 0) (IntervalEnd.local '' E)).Finite := (hE.image _).insert _
      have key : ∀ z : Sph, (z ∈ K₂ → z ∈ E) → endAt V₀ z ∈ insert (IntervalEnd.exterior 0) (IntervalEnd.local '' E) := fun z hz => by
        unfold endAt
        by_cases h : z ∈ onSphere V₀
        · rw [ite_eq_left h]; exact Or.inr ⟨z, hz (h0 h), rfl⟩
        · rw [ite_eq_right h]; exact Or.inl rfl
      refine (hE2.prod hE2).subset ?_
      rintro _ ⟨i, rfl⟩
      simp only [kap5, ite_eq_left (mk a.2 i₀ i h₀)]
      exact ⟨key _ (hE' i).1, key _ (hE' i).2⟩
    · refine (Set.finite_singleton (IntervalEnd.exterior 0, IntervalEnd.exterior 0)).subset ?_
      rintro _ ⟨i, rfl⟩
      simp only [kap5, ite_eq_right (fun h => hm ⟨i, h⟩)]
      exact rfl
  refine (f2.prod f5).subset ?_
  rintro _ ⟨i, hi, rfl⟩
  exact ⟨⟨⟨i, congrArg Prod.fst hi⟩, rfl⟩, ⟨⟨i, congrArg Prod.fst hi⟩, rfl⟩⟩

end CriticalFK.P227
#print axioms CriticalFK.P227.Looks.finite
