import CriticalFK.P2211Pair
import CriticalFK.P2006Plan
import CriticalFK.P1896Copies

/-! P2211, part 3: **finitely many classes** (`pals_classes`). A caller near O₁ inside O is a caller of the other copy (`Twins`). The other callers of kind 0 near O₁ are finitely many in each copy (`Few`), and
all copies together show only finitely many traces of them in X: X is covered by finitely many connected windows Q i, and a trace in Q i is empty, all of Q i, the trace of a caller which crosses
Q i, or that of a caller inside Q' i; in one class the copies have the same ones. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2211
open CriticalFK.I01
open P1552 K13
open P598 (Inside)
open P2006 (Few Twins)

/-- A caller of kind 0 near O₁ which leaves O. -/
def Big (O₁ O : Window) (D : Data) (p : ℕ) : Prop := Near O₁ D p ∧ ¬S11.InternalCaller (caller D.1 p) (points O)

/-- Domains of the big callers inside Q', and traces in Q of the callers which cross Q and leave Q'. -/
def ins (O₁ O Q' : Window) (D : Data) : Set (Set ℂ) := {T | ∃ p, Big O₁ O D p ∧ S11.InternalCaller (caller D.1 p) (points Q') ∧ T = dom D p}
def outs (Q Q' : Window) (D : Data) : Set (Set ℂ) := {T | ∃ p, Met D.1 p ∧ S11.CrossingCaller (caller D.1 p) (points Q) (points Q') ∧ T = dom D p ∩ points Q}

theorem Big.cross {O₁ O : Window} {D : Data} {p : ℕ} (h : Big O₁ O D p) : S11.CrossingCaller (caller D.1 p) (points O₁) (points O) :=
  ⟨h.1.rim.mono (inter_subset_inter_left _ (subset_union_left.trans subset_union_left)), h.1.dom, h.2⟩

theorem Near.twin {O₁ : Window} {D E : Data} {p q : ℕ} (h : Near O₁ D p) (hq : Met E.1 q) (T : P1896.Twin (caller D.1 p) (caller E.1 q)) : Near O₁ E q := by
  have e : CriticalFK.P2211.dom D p = CriticalFK.P2211.dom E q := by unfold CriticalFK.P2211.dom; rw [T.node]
  exact ⟨hq, T.kind ▸ h.kind, e ▸ h.rim, e ▸ h.dom⟩

theorem ins_finite {O₁ O : Window} (Q' : Window) {D : Data} (h : Few O₁ O D) : (ins O₁ O Q' D).Finite :=
  (h.image (dom D)).subset (by rintro _ ⟨p, h1, -, rfl⟩; exact ⟨p, ⟨h1.1.met, h1.cross⟩, rfl⟩)

theorem outs_finite {Q Q' : Window} {D : Data} (h : Few Q Q' D) : (outs Q Q' D).Finite :=
  (h.image fun p => dom D p ∩ points Q).subset (by rintro _ ⟨p, h1, h2, rfl⟩; exact ⟨p, ⟨h1, h2⟩, rfl⟩)

theorem ins_sub {O₁ O Q' : Window} {D E : Data} (h : Twins Q' D E) : ins O₁ O Q' D ⊆ ins O₁ O Q' E := by
  rintro _ ⟨p, h1, h2, rfl⟩
  obtain ⟨q, q1, T⟩ := h p h1.1.met h2
  have e : ∀ S : Set ℂ, S11.InternalCaller (caller D.1 p) S ↔ S11.InternalCaller (caller E.1 q) S := fun S => by unfold S11.InternalCaller; rw [T.node]
  exact ⟨q, ⟨h1.1.twin q1 T, fun h => h1.2 ((e _).2 h)⟩, (e _).1 h2, by unfold dom; rw [T.node]⟩

theorem outs_sub {Q Q' : Window} {D E : Data} (h : K13.SameLocal Q Q' D E) : outs Q Q' D ⊆ outs Q Q' E := by
  rintro _ ⟨p, h1, h2, rfl⟩
  obtain ⟨q, q1, q2, q3, -⟩ := h.1.2.2.2 p h1.1 h2
  have e : ∀ C : S11.UnroutedCaller, points (S11.restrictCaller C Q []).domain = points C.node.domain ∩ points Q := fun C =>
    (C.node.domain.isOpen.inter Q.isOpen).interior_eq
  have k : (caller D.1 p).kind = (caller E.1 q).kind := congrArg S11.CellPattern.kind q3
  refine ⟨q, ⟨q1, fun h => h1.2 (k.trans h)⟩, q2, ?_⟩
  have := congrArg (fun P : S11.CellPattern => points P.domain) q3
  exact (e _).symm.trans (this.trans (e _))

/-- All sets of a kind which the copies show, if the copies of one class show the same ones. -/
theorem all_finite {ω : ℕ → Full} {R : Full → Full → Prop} (h : Classes R ω) {F : Data → Set (Set ℂ)} (hF : ∀ s, (F (ω s).2).Finite)
    (hR : ∀ w w', R w w' → F w.2 ⊆ F w'.2) : (⋃ s, F (ω s).2).Finite := by
  obtain ⟨m, c, hc⟩ := h
  exact P1896.union_finite c hF fun s t e => (hR _ _ (hc s t e)).antisymm (hR _ _ (hc t s e.symm))

/-- **Finitely many classes.** -/
theorem pals_classes {ω : ℕ → Full} {O₁ O X : Window} {N : ℕ} {Q Q' : Fin N → Window} (hX : points X ⊆ ⋃ i, points (Q i)) (cQ : ∀ i, IsPreconnected (points (Q i)))
    (few : ∀ s, Few O₁ O (ω s).2) (fewQ : ∀ i s, Few (Q i) (Q' i) (ω s).2) (tw : ∀ i, Classes (fun w w' : Full => Twins (Q' i) w.2 w'.2) ω)
    (loc : ∀ i, Classes (fun w w' : Full => K13.SameLocal (Q i) (Q' i) w.2 w'.2) ω) (twO : Classes (fun w w' : Full => Twins O w.2 w'.2) ω) :
    Classes (fun w w' : Full => Pals O₁ X w.2 w'.2) ω := by
  let F : Fin N → Set (Set ℂ) := fun i => {∅, points (Q i)} ∪ ((· ∩ points (Q i)) '' ⋃ s, ins O₁ O (Q' i) (ω s).2) ∪ ⋃ s, outs (Q i) (Q' i) (ω s).2
  have hF : ∀ i, (F i).Finite := fun i => (((toFinite _).union ((all_finite (tw i) (fun s => ins_finite _ (few s)) fun _ _ h => ins_sub h).image _)).union
    (all_finite (loc i) (fun s => outs_finite (fewQ i s)) fun _ _ h => outs_sub h))
  have mem : ∀ s p, Big O₁ O (ω s).2 p → ∀ i, dom (ω s).2 p ∩ points (Q i) ∈ F i := fun s p hp i => by
    by_cases h1 : S11.InternalCaller (caller (ω s).2.1 p) (points (Q' i))
    · exact .inl (.inr ⟨_, mem_iUnion.2 ⟨s, p, hp, h1, rfl⟩, rfl⟩)
    rcases (dom (ω s).2 p ∩ points (Q i)).eq_empty_or_nonempty with h2 | h2
    · exact .inl (.inl (.inl h2))
    by_cases h3 : (frontier (dom (ω s).2 p) ∩ points (Q i)).Nonempty
    · exact .inr (mem_iUnion.2 ⟨s, p, hp.1.met, ⟨h3.mono (inter_subset_inter_left _ (subset_union_left.trans subset_union_left)), h2, h1⟩, rfl⟩)
    · refine .inl (.inl (.inr (inter_eq_right.2 ?_)))
      by_contra hn
      obtain ⟨z, z1, z2⟩ := P211.meets_frontier (cQ i) (caller (ω s).2.1 p).node.domain.isOpen (by rwa [inter_comm] at h2) (not_subset.1 hn)
      exact h3 ⟨z, z2, z1⟩
  let code : ℕ → Set (Set ℂ × Bool) := fun s => {k | ∃ p, Big O₁ O (ω s).2 p ∧ k = (dom (ω s).2 p ∩ points X, (caller (ω s).2.1 p).interiorSide)}
  let R : Full → Full → Prop := fun w w' => ∀ p, Big O₁ O w.2 p → ∃ q, Big O₁ O w'.2 q ∧ dom w.2 p ∩ points X = dom w'.2 q ∩ points X ∧
      (caller w.2.1 p).interiorSide = (caller w'.2.1 q).interiorSide
  have hc : Classes R ω := by
    refine P1896.classes_of_finite (R := R) code ?_ fun s t e => ?_
    · refine (((Set.Finite.pi fun i => hF i).image fun T : Fin N → Set ℂ => (⋃ i, T i) ∩ points X).prod (finite_univ (α := Bool))).finite_subsets.subset ?_
      rintro _ ⟨s, rfl⟩ _ ⟨p, hp, rfl⟩
      refine ⟨⟨fun i => dom (ω s).2 p ∩ points (Q i), fun i _ => mem s p hp i, ?_⟩, mem_univ _⟩
      show (⋃ i, dom (ω s).2 p ∩ points (Q i)) ∩ points X = _
      rw [← inter_iUnion, inter_assoc, inter_eq_right.2 hX]
    · intro p hp
      have h : (dom (ω s).2 p ∩ points X, (caller (ω s).2.1 p).interiorSide) ∈ code t := e ▸ ⟨p, hp, rfl⟩
      obtain ⟨q, h1, h2⟩ := h
      exact ⟨q, h1, (Prod.mk.inj h2).1, (Prod.mk.inj h2).2⟩
  obtain ⟨m, c, h⟩ := hc.and twO
  refine ⟨m, c, fun s t e p hp => ?_⟩
  obtain ⟨h1, h2⟩ := h s t e
  by_cases hi : S11.InternalCaller (caller (ω s).2.1 p) (points O)
  · obtain ⟨q, q1, T⟩ := h2 p hp.met hi
    exact ⟨q, q1, T.kind ▸ hp.kind, T.side, by unfold dom; rw [T.node]⟩
  · obtain ⟨q, q1, q2, q3⟩ := h1 p ⟨hp, hi⟩
    exact ⟨q, q1.1.met, q1.1.kind, q3, q2⟩

end CriticalFK.P2211
#print axioms CriticalFK.P2211.pals_classes
