import CriticalFK.P2211
import CriticalFK.P2077Final

/-! P2212, part 2: **finitely many traces** (nothing random). All copies together show only finitely many traces in X of the regions of callers which cross a pair of windows (`regs_finite`). A caller
whose route visits K and which leaves K' crosses (`route_cross`); a loop which meets K, leaves K' and does not contain K is the region of a crossing caller (`loop_cross`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2212
open CriticalFK.I01
open P1552 K13
open P598 (Inside)
open P2006 (Few Twins)
open P2211 (dom tr Ok)

/-- The caller p crosses K and leaves K'. -/
def Crosses (K K' : Window) (D : Data) (p : ℕ) : Prop := Met D.1 p ∧ S11.CrossingCaller (caller D.1 p) (points K) (points K')

theorem Crosses.twin {K K' : Window} {D E : Data} {p q : ℕ} (h : Crosses K K' D p) (hq : Met E.1 q) (T : P1896.Twin (caller D.1 p) (caller E.1 q)) : Crosses K K' E q := by
  refine ⟨hq, ?_⟩
  have := h.2
  unfold S11.CrossingCaller S11.stageTrace at this ⊢
  rwa [T.node] at this

/-- Domains of the crossing callers inside Q'. -/
def ins (K K' Q' : Window) (D : Data) : Set (Set ℂ) := {T | ∃ p, Crosses K K' D p ∧ S11.InternalCaller (caller D.1 p) (points Q') ∧ T = dom D p}

theorem ins_finite {K K' : Window} (Q' : Window) {D : Data} (h : Few K K' D) : (ins K K' Q' D).Finite :=
  (h.image (dom D)).subset (by rintro _ ⟨p, h1, -, rfl⟩; exact ⟨p, h1, rfl⟩)

theorem ins_sub {K K' Q' : Window} {D E : Data} (h : Twins Q' D E) : ins K K' Q' D ⊆ ins K K' Q' E := by
  rintro _ ⟨p, h1, h2, rfl⟩
  obtain ⟨q, q1, T⟩ := h p h1.1 h2
  exact ⟨q, h1.twin q1 T, by unfold S11.InternalCaller at h2 ⊢; rwa [← T.node], by unfold dom; rw [T.node]⟩

/-- **Finitely many traces in X.** -/
theorem doms_finite {ω : ℕ → Full} {K K' X : Window} {N : ℕ} {Q Q' : Fin N → Window} (hX : points X ⊆ ⋃ i, points (Q i)) (cQ : ∀ i, IsPreconnected (points (Q i)))
    (few : ∀ s, Few K K' (ω s).2) (fewQ : ∀ i s, Few (Q i) (Q' i) (ω s).2) (tw : ∀ i, Classes (fun w w' : Full => Twins (Q' i) w.2 w'.2) ω)
    (loc : ∀ i, Classes (fun w w' : Full => K13.SameLocal (Q i) (Q' i) w.2 w'.2) ω) :
    {T | ∃ s p, Crosses K K' (ω s).2 p ∧ T = dom (ω s).2 p ∩ points X}.Finite := by
  let F : Fin N → Set (Set ℂ) := fun i => {∅, points (Q i)} ∪ ((· ∩ points (Q i)) '' ⋃ s, ins K K' (Q' i) (ω s).2) ∪ ⋃ s, P2211.outs (Q i) (Q' i) (ω s).2
  have hF : ∀ i, (F i).Finite := fun i => (((toFinite _).union ((P2211.all_finite (tw i) (fun s => ins_finite _ (few s)) fun _ _ h => ins_sub h).image _)).union
    (P2211.all_finite (loc i) (fun s => P2211.outs_finite (fewQ i s)) fun _ _ h => P2211.outs_sub h))
  have mem : ∀ s p, Crosses K K' (ω s).2 p → ∀ i, dom (ω s).2 p ∩ points (Q i) ∈ F i := fun s p hp i => by
    by_cases h1 : S11.InternalCaller (caller (ω s).2.1 p) (points (Q' i))
    · exact .inl (.inr ⟨_, mem_iUnion.2 ⟨s, p, hp, h1, rfl⟩, rfl⟩)
    rcases (dom (ω s).2 p ∩ points (Q i)).eq_empty_or_nonempty with h2 | h2
    · exact .inl (.inl (.inl h2))
    by_cases h3 : (frontier (dom (ω s).2 p) ∩ points (Q i)).Nonempty
    · exact .inr (mem_iUnion.2 ⟨s, p, hp.1, ⟨h3.mono (inter_subset_inter_left _ (subset_union_left.trans subset_union_left)), h2, h1⟩, rfl⟩)
    · refine .inl (.inl (.inr (inter_eq_right.2 ?_)))
      by_contra hn
      obtain ⟨z, z1, z2⟩ := P211.meets_frontier (cQ i) (caller (ω s).2.1 p).node.domain.isOpen (by rwa [inter_comm] at h2) (not_subset.1 hn)
      exact h3 ⟨z, z2, z1⟩
  refine ((Set.Finite.pi fun i => hF i).image fun T : Fin N → Set ℂ => (⋃ i, T i) ∩ points X).subset ?_
  rintro _ ⟨s, p, hp, rfl⟩
  refine ⟨fun i => dom (ω s).2 p ∩ points (Q i), fun i _ => mem s p hp i, ?_⟩
  show (⋃ i, dom (ω s).2 p ∩ points (Q i)) ∩ points X = _
  rw [← inter_iUnion, inter_assoc, inter_eq_right.2 hX]

/-- The trace of a region is the trace of the domain. -/
theorem reg_dom {w : Full} (H : Ok w) {p : ℕ} (hp : Met w.2.1 p) (X : Window) : P2040.region w.2 p ∩ onSphere X = pt '' (dom w.2 p ∩ points X) := by
  ext z
  constructor
  · rintro ⟨h, y, hy, rfl⟩
    exact ⟨y, ⟨(P2211.mem_reg H hp).1 h, hy⟩, rfl⟩
  · rintro ⟨y, ⟨h, hy⟩, rfl⟩
    exact ⟨(P2211.mem_reg H hp).2 h, y, hy, rfl⟩

/-- Traces on the sphere of the regions of all crossing callers. -/
def Regs (K K' X : Window) (ω : ℕ → Full) : Set (Set Sph) := {T | ∃ s p, Crosses K K' (ω s).2 p ∧ T = P2040.region (ω s).2 p ∩ onSphere X}

theorem regs_finite {ω : ℕ → Full} (H : ∀ s, Ok (ω s)) {K K' X : Window} (h : {T | ∃ s p, Crosses K K' (ω s).2 p ∧ T = dom (ω s).2 p ∩ points X}.Finite) :
    (Regs K K' X ω).Finite := by
  refine (h.image fun T => pt '' T).subset ?_
  rintro _ ⟨s, p, hp, rfl⟩
  exact ⟨_, ⟨s, p, hp, rfl⟩, (reg_dom (H s) hp.1 X).symm⟩

/-! ### Who crosses -/

/-- The rim of every caller lies in its half layer. -/
def Rims (D : Data) : Prop := ∀ n, Met D.1 n → frontier (dom D n) ⊆ (P227.hl (caller D.1 n)).trace

/-- A route which visits K belongs to a caller which crosses, if it leaves K'. -/
theorem route_cross {w : Full} {V : Visits} (S : ∀ n, Met w.2.1 n → P227.Slot K13.depth (K13.alone w.2.1) 0 n) (R : Rims w.2) (l : Level w V) {n : ℕ} (hn : Visited V n)
    (hm : Met w.2.1 n) {j : ℕ} {v : ℝ≥0} (hv : (v : ℝ≥0∞) < life w.2 n j) {K K' : Window} (hK : track w.2 n j v ∈ onSphere K)
    (hi : ¬S11.InternalCaller (caller w.2.1 n) (points K')) : Crosses K K' w.2 n := by
  obtain ⟨x, y, x0, xy, y1, ex, -, -⟩ := (l.line n hn j _ _).1 ⟨v, v, le_rfl, hv, rfl, rfl⟩
  obtain ⟨h1, h2⟩ := P2077.route_crosses (S n hm).all (R n hm) K j (z := track w.2 n j v) ⟨x, ⟨x0, xy.trans y1⟩, ex⟩ hK
  exact ⟨hm, h1, h2, hi⟩

/-- **A large loop is the region of a crossing caller.** -/
theorem loop_cross {w : Full} {V : Visits} (H : Ok w) (hV : Tour w V) {n : ℕ} (hn : Visited V n) {A : Set Sph} (hA : A ∈ P2040.loops w.2 n) {K K' : Window}
    (hK : IsPreconnected (points K)) (hK' : IsCompact (closure (points K'))) (h1 : (closure A ∩ onSphere K).Nonempty) (h2 : ¬closure A ⊆ onSphere K')
    (h3 : ¬onSphere K ⊆ A) : ∃ p, Crosses K K' w.2 p ∧ P2040.region w.2 p = A := by
  obtain ⟨j, σ, u, a1, a2, a3, rfl⟩ := hA
  obtain ⟨p, p1, p2, p3, -⟩ := P2211.born H hV hn a1 a2 a3
  have e : P2040.region w.2 p = piece w.2 n j σ u := p3
  refine ⟨p, ⟨p1, ?_⟩, e⟩
  rw [← e] at h1 h2 h3
  obtain ⟨z, z1, z2⟩ := h1
  obtain ⟨z', z1', z2'⟩ := mem_closure_iff.1 z1 _ (P2211.open_on K) z2
  obtain ⟨y, hy, rfl⟩ := z1'
  have hd : (dom w.2 p ∩ points K).Nonempty := ⟨y, (P2211.mem_reg H p1).1 z2', hy⟩
  obtain ⟨_, ⟨t, ht, rfl⟩, h4⟩ := not_subset.1 h3
  obtain ⟨f, f1, f2⟩ := P211.meets_frontier hK (caller w.2.1 p).node.domain.isOpen (by rwa [inter_comm] at hd) ⟨t, ht, fun h => h4 ((P2211.mem_reg H p1).2 h)⟩
  refine ⟨⟨f, .inl (.inl f2), f1⟩, hd, fun hi => h2 ?_⟩
  rw [show P2040.region w.2 p = _ from (H.nice p p1).reg hK' hi]
  have hc : IsCompact (closure (dom w.2 p)) := hK'.of_isClosed_subset isClosed_closure (hi.trans subset_closure)
  exact (closure_minimal (image_mono subset_closure) (hc.image OnePoint.continuous_coe).isClosed).trans (image_mono hi)

end CriticalFK.P2212
#print axioms CriticalFK.P2212.doms_finite
#print axioms CriticalFK.P2212.loop_cross
