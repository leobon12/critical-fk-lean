import CriticalFK.P1551Pair
import CriticalFK.P1552Copies

/-! P1551, part 3: **finitely many classes of rings** (deterministic). `rings v` lists what `P598.Rings` compares. For two copies of one class of
`K13.Knows` every ring of the first is one of the second, or belongs to a finite list which depends on the class only (`rings_sub`). Dividing the classes
by the part of the list which occurs gives the relation (`refine_classes`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open IGBlueprint hiding Wall
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1551
open S10 S11 K13 P231 P1832 P1853 P1864 P1855
open P598 (Inside)

/-- Signs, trace in W, blue root, red root. -/
abbrev Ring := (Bool × Bool) × Set Sph × Bool × Bool

/-- The positive disks which meet W. -/
def rings (W : Window) (v : Input) : Set Ring :=
  {x | ∃ a p, K13.nodeAt v a = some p ∧ p.2.1 = true ∧ (K13.core v a ∩ onSphere W).Nonempty ∧
    x = (K13.signOf p, K13.core v a ∩ onSphere W, decide (a = []), decide (a = [0]))}

theorem rings_iff (W : Window) (v v' : Input) : (v, v') ∈ P598.Rings .marks (points W) ↔ rings W v ⊆ rings W v' := by
  constructor
  · rintro h _ ⟨a, p, h1, h2, h3, rfl⟩
    obtain ⟨a', p', g1, g2, g3, g4, g5⟩ := h a p h1 h2 h3
    have g2 : K13.signOf p = K13.signOf p' := g2
    have g3 : K13.core v a ∩ onSphere W = K13.core v' a' ∩ onSphere W := g3
    refine ⟨a', p', g1, (congrArg Prod.fst g2).symm.trans h2, g3 ▸ h3, ?_⟩
    rw [g2, g3, decide_eq_decide.2 g4, decide_eq_decide.2 g5]
  · intro h a p h1 h2 h3
    obtain ⟨a', p', g1, -, -, e⟩ := h ⟨a, p, h1, h2, h3, rfl⟩
    obtain ⟨e1, e⟩ := Prod.mk.inj e
    obtain ⟨e2, e⟩ := Prod.mk.inj e
    obtain ⟨e3, e4⟩ := Prod.mk.inj e
    exact ⟨a', p', g1, e1, e2, decide_eq_decide.1 e3, decide_eq_decide.1 e4⟩

/-- Classes which agree up to a finite list are divided once more. -/
theorem refine_classes {X : Type*} {T : ℕ → Set X} {m : ℕ} {c : ℕ → Fin m} {F : Fin m → Set X} (hF : ∀ y, (F y).Finite)
    (h : ∀ s t, c s = c t → T s ⊆ T t ∪ F (c s)) : ∃ (m' : ℕ) (c' : ℕ → Fin m'), ∀ s t, c' s = c' t → T s ⊆ T t := by
  have hU : (⋃ y, F y).Finite := finite_iUnion hF
  have := hU.finite_subsets.to_subtype
  let C : Type _ := Fin m × {S : Set X // S ⊆ ⋃ y, F y}
  have : Finite C := inferInstanceAs (Finite (Fin m × {S : Set X | S ⊆ ⋃ y, F y}))
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin C
  refine ⟨n, fun s => e (c s, ⟨T s ∩ ⋃ y, F y, inter_subset_right⟩), fun s t hst x hx => ?_⟩
  obtain ⟨h1, h2⟩ := Prod.mk.inj (e.injective hst)
  have h2 : T s ∩ ⋃ y, F y = T t ∩ ⋃ y, F y := congrArg Subtype.val h2
  rcases h s t h1 hx with k | k
  · exact k
  · exact (h2 ▸ (⟨hx, mem_iUnion.2 ⟨_, k⟩⟩ : x ∈ T s ∩ ⋃ y, F y) : x ∈ T t ∩ ⋃ y, F y).1

/-- The windows: W in finitely many parts P i, each in a connected V i inside a connected O i. -/
structure Parts (W U : Window) (N : ℕ) (P V O : Fin N → Window) (δ : Fin N → ℝ) : Prop where
  cover : (W : Set ℂ) = ⋃ i, (P i : Set ℂ)
  sub : ∀ i, points (P i) ⊆ points (V i)
  conn : ∀ i, IsPreconnected (V i : Set ℂ)
  inside : ∀ i, Inside (V i) (O i)
  conn' : ∀ i, IsPreconnected (O i : Set ℂ)
  inside' : ∀ i, Inside (O i) U
  room : ∀ i, Room (V i) (O i) (δ i)

theorem parts_exist {W U : Window} (h : Inside W U) : ∃ N P V O δ, Parts W U N P V O δ := by
  obtain ⟨N, P, O, h1, h2, h3, h4, -⟩ := H24.split h
  choose V v1 v2 v3 using fun i => H24.hold (h4 i) (h2 i).1 (h2 i).2
  choose δ hδ using fun i => room_exists (v3 i)
  exact ⟨N, P, V, O, δ, h1, fun i => subset_closure.trans (v2 i), v1, v3, h4, h3, hδ⟩

variable {W U : Window} {N : ℕ} {P V O : Fin N → Window} {δ : Fin N → ℝ}

/-- The finite list which r₀ shows. -/
def list (P : Fin N → Window) (δ : Fin N → ℝ) (r₀ : Tour) : Set Ring :=
  {x | ∃ B : Fin N → Set Sph, (∀ i, B i ∈ traces (P i) (δ i) r₀) ∧ x.2.1 = ⋃ i, B i}

theorem list_finite (hp : Parts W U N P V O δ) {r₀ : Tour} (h : Fine r₀) : (list P δ r₀).Finite := by
  have h1 : (Set.univ.pi fun i => traces (P i) (δ i) r₀).Finite := Set.Finite.pi fun i => traces_finite h (hp.room i).1
  refine ((finite_univ (α := Bool × Bool)).prod ((h1.image fun B => ⋃ i, B i).prod (finite_univ (α := Bool × Bool)))).subset ?_
  rintro ⟨σ, A, b⟩ ⟨B, hB, e⟩
  exact ⟨trivial, ⟨B, fun i _ => hB i, e.symm⟩, trivial⟩

/-- **Rings of alike explorations.** -/
theorem rings_sub (hp : Parts W U N P V O δ) {r r' r₀ : Tour} (h : Fine r) (h' : Fine r') (h₀ : Fine r₀) (l : ∀ i, Link (V i) (O i) r r')
    (l' : ∀ i, Link (V i) (O i) r' r) (l₀ : ∀ i, Link (V i) (O i) r r₀) : rings W r.1 ⊆ rings W r'.1 ∪ list P δ r₀ := by
  rintro _ ⟨a, p, h1, h2, h3, rfl⟩
  obtain ⟨n, X, t, x1, x2, x3, x4, x5, x6, x7, x8⟩ := disk h h1 h2
  by_cases hs : ∃ i, Small (V i) (O i) (δ i) r X
  · obtain ⟨i, hs⟩ := hs
    left
    have a1 : a ≠ [] := fun e => hs.2.2.2 (x7 (.inl e))
    have a2 : a ≠ [0] := fun e => hs.2.2.2 (x7 (.inr e))
    obtain ⟨a', p', b1, b2, b3, b4, b5⟩ := small_disk (hp.room i) h h' (l i) (l' i).centre x3 hs x5
    have e : K13.core r.1 a = K13.core r'.1 a' := x6.trans b5.symm
    refine ⟨a', p', b3, congrArg Prod.fst b4, e ▸ h3, ?_⟩
    rw [x8 a1 a2, b4, e, decide_eq_false a1, decide_eq_false a2, decide_eq_false b1, decide_eq_false b2]
  · right
    refine ⟨fun i => closure (X.side t) ∩ onSphere (P i), fun i => ?_, ?_⟩
    · exact other_side (hp.room i) (hp.conn i) (hp.sub i) h h₀ (l₀ i) x1 x2 x3 x4 fun hc => hs ⟨i, hc⟩
    · change K13.core r.1 a ∩ onSphere W = _
      rw [x6, ← inter_iUnion]
      congr 1
      change pt '' (W : Set ℂ) = ⋃ i, pt '' (P i : Set ℂ)
      rw [hp.cover, image_iUnion]

/-- **Finitely many classes of rings** among explorations with finitely many classes of local data. -/
theorem classes (hp : Parts W U N P V O δ) {ω : ℕ → P1552.Full} (hf : ∀ s, Fine ((ω s).1.1, (ω s).2))
    (hw : ∀ s t i, localField (O i) (ω s).2.1.1.1 = localField (O i) (ω t).2.1.1.1 →
      P209.SameIn (onSphere (O i)) (walls false (ω s).2.1.1.1) (walls false (ω t).2.1.1.1))
    (hk : ∀ i, ∃ (m : ℕ) (c : ℕ → Fin m), ∀ s t, c s = c t → SameLocal (V i) (O i) (ω s).2 (ω t).2) :
    P1552.Classes (fun w w' => (w.1.1, w'.1.1) ∈ P598.Rings .marks (points W)) ω := by
  obtain ⟨m, c, hc⟩ := H24.classes_all (R := fun i s t => SameLocal (V i) (O i) (ω s).2 (ω t).2) hk
  let r : ℕ → Tour := fun s => ((ω s).1.1, (ω s).2)
  have hl : ∀ s t, c s = c t → ∀ i, Link (V i) (O i) (r s) (r t) := fun s t hst i =>
    link_of (r := r s) (r' := r t) (hc s t hst i) (hw s t i (hc s t hst i).1.1)
  let rep : Fin m → ℕ := fun y => if h : ∃ s, c s = y then h.choose else 0
  have hrep : ∀ s, c (rep (c s)) = c s := fun s => by
    have h : ∃ t, c t = c s := ⟨s, rfl⟩
    change c (if h : ∃ t, c t = c s then h.choose else 0) = c s
    rw [dite_eq_left h]; exact h.choose_spec
  obtain ⟨m', c', h'⟩ := refine_classes (T := fun s => rings W (ω s).1.1) (c := c) (F := fun y => list P δ (r (rep y)))
    (fun y => list_finite hp (hf _)) fun s t hst =>
      rings_sub (r := r s) (r' := r t) hp (hf s) (hf t) (hf _) (hl s t hst) (hl t s hst.symm) (hl _ _ (hrep s).symm)
  exact ⟨m', c', fun s t hst => (rings_iff W _ _).2 (h' s t hst)⟩

end CriticalFK.P1551
#print axioms CriticalFK.P1551.classes
