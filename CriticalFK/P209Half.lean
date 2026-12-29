import CriticalFK.P202Separate
import CriticalFK.P202SideWindow
import CriticalFK.S10DefsSweep

/-! P209: the sides of walls as half-spaces. Inclusion of an open set in a side is disjointness from
the other side, and disjointness of open sets is read at rational points. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open IGBlueprint hiding Wall
open scoped Classical

namespace CriticalFK.P209
open S10 P202

theorem opp_opp (s : Side) : s.opp.opp = s := by cases s <;> rfl

theorem side_cases (s t : Side) : t = s ∨ t = s.opp := by
  cases s <;> cases t <;> first | exact Or.inl rfl | exact Or.inr rfl

theorem sides {W : Wall} (hW : W.Valid) (s : Side) :
    TwoSides W.loop.trace (W.side s) (W.side s.opp) := by
  cases s
  · exact wall_sides hW
  · exact (wall_sides hW).symm

/-- A rational point. -/
def rp (n : ℕ) : Sph := pt (rationalPoint n)

theorem exists_rp {O : Set Sph} (hO : IsOpen O) (hne : O.Nonempty) : ∃ n, rp n ∈ O := by
  have h1 : (pt ⁻¹' O).Nonempty := by
    obtain ⟨x, hx⟩ := hne
    cases x using OnePoint.rec with
    | infty =>
      obtain ⟨n, hn⟩ := exists_far hO hx
      exact ⟨(n : ℂ), hn (by show (n : ℝ) ≤ ‖(n : ℂ)‖; simp)⟩
    | coe w => exact ⟨w, hx⟩
  obtain ⟨n, hn⟩ := denseRange_rationalPoint.exists_mem_open (hO.preimage hcoe.continuous) h1
  exact ⟨n, hn⟩

/-- Two open sets with a common point. -/
def Meet (A B : Set Sph) : Prop := ∃ n, rp n ∈ A ∧ rp n ∈ B

theorem not_meet {A B : Set Sph} (hA : IsOpen A) (hB : IsOpen B) : ¬ Meet A B ↔ Disjoint A B := by
  constructor
  · intro h
    rw [disjoint_iff_inter_eq_empty]
    by_contra hn
    obtain ⟨n, hn⟩ := exists_rp (hA.inter hB) (nonempty_iff_ne_empty.2 hn)
    exact h ⟨n, hn⟩
  · rintro h ⟨n, h1, h2⟩
    exact h.le_bot ⟨h1, h2⟩

variable {W : Wall} {s : Side} {A : Set Sph}

theorem sub_iff (hW : W.Valid) (hA : IsOpen A) : A ⊆ W.side s ↔ Disjoint A (W.side s.opp) := by
  have h := sides hW s
  refine ⟨fun h1 => h.disj.mono_left h1, fun h1 x hx => ?_⟩
  by_contra hn
  have h2 : x ∈ closure (W.side s.opp) := by
    by_cases ht : x ∈ W.loop.trace
    · exact h.clB ht
    · exact subset_closure ((h.union ▸ ht : x ∈ W.side s ∪ W.side s.opp).resolve_left hn)
  exact (h1.closure_right hA).le_bot ⟨hx, h2⟩

theorem closure_sub_iff (hW : W.Valid) (hA : IsOpen A) :
    closure A ⊆ closure (W.side s) ↔ Disjoint A (W.side s.opp) := by
  have h := sides hW s
  refine ⟨fun h1 => ?_, fun h1 => closure_mono ((sub_iff hW hA).2 h1)⟩
  exact (h.disj.closure_left h.openB).mono_left (subset_closure.trans h1)

/-- The pieces of the complement of the carpet: sides of other walls inside the side `t` of `P`. -/
def Inn (S : WallSystem) (P : Wall) (t : Side) (V : Wall) (u : Side) : Prop :=
  Occurs S V ∧ V.loop ≠ P.loop ∧ V.side u ⊆ P.side t

def hol (S : WallSystem) (P : Wall) (t : Side) : Set Sph := {x | ∃ V u, Inn S P t V u ∧ x ∈ V.side u}

variable {p : Bool} {S : WallSystem} (hS : ValidSystem p S) {P : Wall} (hP : Occurs S P) {t : Side}
include hS

theorem hol_open : IsOpen (hol S P t) := by
  refine isOpen_iff_forall_mem_open.2 ?_
  rintro x ⟨V, u, h, hx⟩
  exact ⟨V.side u, fun y hy => ⟨V, u, h, hy⟩, side_open (valid_of hS h.1) u, hx⟩

include hP

theorem inn_trace {V : Wall} {u : Side} (h : Inn S P t V u) : V.loop.trace ⊆ P.side t := by
  intro x hx
  have h1 := sides (valid_of hS h.1) u
  have h2 := sides (valid_of hS hP) t
  have h3 : x ∈ closure (P.side t) := closure_mono h.2.2 (h1.clA hx)
  rw [h2.closureA] at h3
  exact h3.resolve_right fun hn => (disj_of hS h.1 hP h.2.1).le_bot ⟨hx, hn⟩

omit hS hP in
theorem hol_sub : hol S P t ⊆ P.side t := by
  rintro x ⟨V, u, h, hx⟩; exact h.2.2 hx

/-- Two walls on the side `t` of `P`, one of them containing the loop of the other in a side which stays on
the side `t`: the enclosed side goes inside. -/
theorem inn_nest {V X : Wall} {u v : Side} (hV : Inn S P t V u) (hX : Occurs S X)
    (hXV : X.loop ≠ V.loop) (hXs : X.side v ⊆ P.side t) (hVX : V.loop.trace ⊆ X.side v) :
    V.side u ⊆ X.side v := by
  have hVv := valid_of hS hV.1
  have hXv := valid_of hS hX
  have hPv := valid_of hS hP
  obtain ⟨u', hu'⟩ := exists_side hVv (trace_connected hXv).isPreconnected (disj_of hS hX hV.1 hXV)
  have key : ∀ w, w ≠ u' → V.side w ⊆ X.side v := fun w hw => by
    have hwu : u' = w.opp := (side_cases w u').resolve_left fun h => hw h.symm
    have hd : Disjoint (V.side w ∪ V.loop.trace) X.loop.trace := by
      refine Disjoint.mono_right hu' ?_
      rw [hwu]
      exact disjoint_union_left.2 ⟨(sides hVv w).disj, (side_disj hVv _).symm⟩
    obtain ⟨x, hx⟩ := (trace_connected hVv).nonempty
    exact subset_union_left.trans
      (sub_side hXv (side_union_connected hVv w).isPreconnected hd ⟨x, Or.inr hx, hVX hx⟩)
  by_cases h : u = u'
  · exfalso
    have h1 : V.side u.opp ⊆ X.side v := key _ (by rw [← h]; cases u <;> decide)
    have h2 : P.side t.opp ⊆ V.side u.opp := by
      rw [sub_iff hVv (side_open hPv _), opp_opp]
      exact ((sides hPv t).disj.mono_left hV.2.2).symm
    obtain ⟨x, hx⟩ := (sides hPv t).connB.nonempty
    exact (sides hPv t).disj.le_bot ⟨hXs (h1 (h2 hx)), hx⟩
  · exact key u h

theorem inn_finite {V : Wall} {u : Side} (hV : Inn S P t V u) :
    {n | ∃ X, S n = some X ∧ ∃ v, V.side u ⊆ X.side v ∧ X.side v ⊆ P.side t ∧ X.loop ≠ P.loop}.Finite := by
  have hVv := valid_of hS hV.1
  have hPv := valid_of hS hP
  have ntr : ∀ {Y : Wall}, Y.Valid → ∀ w, (Y.side w).Nontrivial := fun {Y} hY w => by
    have h := sides hY w
    by_contra hn
    rw [not_nontrivial_iff] at hn
    obtain ⟨x, hx⟩ := h.connA.nonempty
    have e : Y.side w = {x} := hn.eq_singleton_of_mem hx
    have hc := h.clA
    rw [e, closure_singleton] at hc
    exact (simple_trace_nontrivial hY.1).not_subsingleton (subsingleton_singleton.anti hc)
  obtain ⟨δ, hδ, h⟩ := exists_scale (ntr hVv u) (ntr hPv t.opp) (sides hVv u).connA.isPreconnected
  refine (hS.2.2.1 δ hδ).subset ?_
  rintro n ⟨X, hn, v, h1, h2, h3⟩
  refine ⟨X, hn, not_lt.1 fun hd => ?_⟩
  have hXv := valid_of hS ⟨n, hn⟩
  have h4 : P.side t.opp ⊆ X.side v.opp := by
    rw [sub_iff hXv (side_open hPv _), opp_opp]
    exact ((sides hPv t).disj.mono_left h2).symm
  have h5 := h X hXv hd ((side_disj hXv v).mono_left h1) ((side_disj hXv _).mono_left h4) v.opp h4
  obtain ⟨x, hx⟩ := (sides hVv u).connA.nonempty
  exact (sides hXv v).disj.le_bot ⟨h1 hx, h5 hx⟩

/-- Every piece lies in a piece bounded by a direct child. -/
theorem exists_child {V : Wall} {u : Side} (hV : Inn S P t V u) :
    ∃ X v, Inn S P t X v ∧ DirectChild S P t X ∧ V.side u ⊆ X.side v := by
  let C : Set (Set Sph) := {A | ∃ X v, Occurs S X ∧ V.side u ⊆ X.side v ∧ X.side v ⊆ P.side t ∧
    X.loop ≠ P.loop ∧ X.side v = A}
  have hC : C.Finite := by
    let G : ℕ × Bool → Set Sph := fun q => ((S q.1).getD defaultWall).side (if q.2 then .left else .right)
    refine (((inn_finite hS hP hV).prod (finite_univ (α := Bool))).image G).subset ?_
    rintro A ⟨X, v, ⟨n, hn⟩, h1, h2, h3, rfl⟩
    refine ⟨(n, match v with | .left => true | .right => false), ⟨⟨X, hn, v, h1, h2, h3⟩, mem_univ _⟩, ?_⟩
    show ((S n).getD defaultWall).side _ = _
    rw [hn]
    cases v <;> rfl
  obtain ⟨A, ⟨X, v, hX, h1, h2, h3, rfl⟩, hmax⟩ := hC.exists_maximal ⟨_, V, u, hV.1, Subset.rfl, hV.2.2, hV.2.1, rfl⟩
  have hXi : Inn S P t X v := ⟨hX, h3, h2⟩
  refine ⟨X, v, hXi, ⟨hX, inn_trace hS hP hXi, ?_⟩, h1⟩
  rintro ⟨Y, hY, hYX, hYs, w, hXY, hYw⟩
  have h4 := inn_nest hS hP hXi hY hYX hYw hXY
  have hYP : Y.loop ≠ P.loop := fun e => by
    obtain ⟨x, hx⟩ := (trace_connected (valid_of hS hY)).nonempty
    exact (side_disj (valid_of hS hP) t).le_bot ⟨hYs hx, e ▸ hx⟩
  have h5 : Y.side w ⊆ X.side v := hmax ⟨Y, w, hY, h1.trans h4, hYw, hYP, rfl⟩ h4
  obtain ⟨x, hx⟩ := (trace_connected (valid_of hS hX)).nonempty
  exact (side_disj (valid_of hS hX) v).le_bot ⟨h5 (hXY hx), hx⟩

theorem inn_of_child {V : Wall} {u : Side} (h : DirectChild S P t V) (hu : V.side u ⊆ P.side t) :
    Inn S P t V u := by
  refine ⟨h.1, fun e => ?_, hu⟩
  obtain ⟨x, hx⟩ := (trace_connected (valid_of hS h.1)).nonempty
  exact (side_disj (valid_of hS hP) t).le_bot ⟨h.2.1 hx, e ▸ hx⟩

/-- **The side carpet is the closed side without the pieces.** -/
theorem sideCarpet_eq : sideCarpet S P t = closure (P.side t) \ hol S P t := by
  unfold sideCarpet
  congr 1
  ext x
  simp only [mem_iUnion, exists_prop]
  constructor
  · rintro ⟨V, hV, u, hu, hx⟩
    exact ⟨V, u, inn_of_child hS hP hV hu, hx⟩
  · rintro ⟨V, u, hV, hx⟩
    obtain ⟨X, v, hX, hXc, hs⟩ := exists_child hS hP hV
    exact ⟨X, hXc, v, hX.2.2, hs hx⟩

/-- The loops of the direct children avoid all pieces. -/
theorem child_off {V : Wall} (h : DirectChild S P t V) : Disjoint V.loop.trace (hol S P t) := by
  have h1 := trace_sub_sideCarpet hS h
  rw [sideCarpet_eq hS hP] at h1
  exact disjoint_left.2 fun x hx => (h1 hx).2

/-- The enclosing parent in the language of half-spaces. -/
theorem enclosing_iff {D : Set Sph} (hD : IsOpen D) : EnclosingParent S D P t ↔
    Disjoint D (P.side t.opp) ∧ ∀ V u, Inn S P t V u → ¬ Disjoint D (V.side u.opp) := by
  unfold EnclosingParent
  rw [closure_sub_iff (valid_of hS hP) hD]
  constructor
  · rintro ⟨-, h1, h2⟩
    refine ⟨h1, fun V u hV hd => h2 ?_⟩
    obtain ⟨X, v, hX, hXc, hs⟩ := exists_child hS hP hV
    exact ⟨X, v, hXc, ((sub_iff (valid_of hS hV.1) hD).2 hd).trans hs, hX.2.2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨hP, h1, ?_⟩
    rintro ⟨V, u, hV, hDV, hu⟩
    exact h2 V u (inn_of_child hS hP hV hu) ((sub_iff (valid_of hS hV.1) hD).1 hDV)

end CriticalFK.P209
