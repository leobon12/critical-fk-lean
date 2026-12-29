import CriticalFK.P1550Plan
import CriticalFK.P1815Classes

/-! P2035: **two explorations which show their ends by the same seeds.** `Copy` is what `P1550.Gap3` gives for one exploration and one level of C. If two of them agree in the level with
equal names, and the marks are equal (patterns of the crossing callers with source in V; pattern of the blue root caller; "ρ in V"), they have the same data in V, seen from O (`pair_same`).
The geometry of rims, roots and patterns is that of P1815 (`P1815Root`, `P1815Pair`); only the reading from the seeds is different: `P1550.Shown` in place of `P1815.Told`. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open IGBlueprint hiding Wall Frame
open scoped ENNReal Classical Topology
namespace CriticalFK.P2035
open P1759 (Spot Base level isPresent callerOf rootTrace rimLength AgreeIn)
open S11
open P1896 (Typ)
open P1815 (srcMark)

/-- One exploration which shows its ends in level K of C by the seeds s. -/
structure Copy (N : Spot → ℕ → Base → ℕ → ℕ) (C : Window) (K : ℕ) (S : (ℕ → ℕ) → Measure Sph → I01.Seeds → Sph)
    (T : (ℕ → ℕ) → Measure Sph → I01.Seeds → ℕ → Option Sph) (R : Measure Sph → I01.Seeds → Sph) (s : I01.Seeds) (w : P1868.Full) : Prop where
  nice : P1550.Nice w
  shown : P1550.Shown N C K S T R w s

/-- The blue root caller. -/
def ro (w : P1868.Full) : ℕ := K13.rootCaller w.2.1 true

theorem isRoot {w : P1868.Full} (h : P1550.Nice w) : K13.IsRoot (K13.withBase w.2.1.1) true (ro w) := by
  obtain ⟨T,hT,-⟩ := h.shown.tour
  exact hT.roots true

theorem root_present {w : P1868.Full} (h : P1550.Nice w) : isPresent w.2.1.1 (ro w) := (isRoot h).1.1

theorem root_front {w : P1868.Full} (h : P1550.Nice w) : pt '' frontier (points (callerOf w.2.1.1 (ro w)).node.domain) = rootTrace w.2.1.1 :=
  (P1815.root_rim h.typ (isRoot h)).2.1

/-- The root point is on the central loop. -/
theorem root_mem {w : P1868.Full} (h : P1550.Nice w) : ∃ v ∈ frontier (points (callerOf w.2.1.1 (ro w)).node.domain), w.2.2 = pt v := by
  have hr := P1815.root_rim h.typ (isRoot h)
  have hm := isRoot h
  obtain ⟨T,hT,-⟩ := h.shown.tour
  have h1 := hT.blue.touch
  have h2 : ‖(T []).touch‖ = 1 := hT.blue.circle
  obtain ⟨v,hv,e⟩ := P1815.rim_in h.typ (n := ro w) hm.1 hr.1 h2
  exact ⟨v,hv,h1.symm.trans e⟩

/-- The pattern of the blue root caller, if ρ is in V or the central loop in O. -/
def rootMark (L V O : Window) (w : P1868.Full) : Option CellPattern :=
  if w.2.2 ∈ onSphere V ∨ rootTrace w.2.1.1 ⊆ onSphere O then some (restrictCaller (callerOf w.2.1.1 (ro w)) L []) else none

/-- If all targets lie in V, the list in V is the whole list. -/
theorem target_all {σ : P598.Slice} {n : ℕ} {V : Window} (h : ∀ i, targetPoint (P598.alone σ) 0 n i ∈ onSphere V) (k : ℕ) :
    P598.localTarget σ n V k = some (targetPoint (P598.alone σ) 0 n k) := by
  have hl : ∀ i, ((List.range i).filter fun l => decide (targetPoint (P598.alone σ) 0 n l ∈ onSphere V)).length = i := fun i => by
    rw [List.filter_eq_self.2 fun l _ => decide_eq_true (h l), List.length_range]
  have hx : ∃ i, targetPoint (P598.alone σ) 0 n i ∈ onSphere V ∧
      ((List.range i).filter fun l => decide (targetPoint (P598.alone σ) 0 n l ∈ onSphere V)).length = k := ⟨k,h k,hl k⟩
  unfold P598.localTarget
  rw [dite_eq_left hx]
  exact congrArg (fun i => some (targetPoint (P598.alone σ) 0 n i)) ((hl _).symm.trans hx.choose_spec.2)

/-- The list in a smaller window is read from the list in a larger one. -/
theorem target_small {B V : Window} (h : onSphere V ⊆ onSphere B) {σ τ : P598.Slice} {n m : ℕ}
    (e : ∀ k, P598.localTarget σ n B k = P598.localTarget τ m B k) (k : ℕ) : P598.localTarget σ n V k = P598.localTarget τ m V k := by
  refine P1815.target_list h (funext fun j => ?_) k
  rw [P1815.sub_code, P1815.sub_code]
  exact congrArg _ (e j)

section Pair
variable {N : Spot → ℕ → Base → ℕ → ℕ} {C : Window} {K : ℕ} {S : (ℕ → ℕ) → Measure Sph → I01.Seeds → Sph}
  {T : (ℕ → ℕ) → Measure Sph → I01.Seeds → ℕ → Option Sph} {R : Measure Sph → I01.Seeds → Sph} {s : I01.Seeds} {w w' : P1868.Full}
  (D : Copy N C K S T R s w) (D' : Copy N C K S T R s w')

theorem code_eq {b b' : Base} {n m : ℕ} (h : ∀ k ≤ K, N (.patch C) k b n = N (.patch C) k b' m) : P1550.code N C K b n = P1550.code N C K b' m := by
  funext k
  unfold P1550.code
  split_ifs with hk
  · exact h k hk
  · rfl

section Read
include D D'
variable {n m : ℕ} (hn : K13.Met w.2.1 n) (hm : K13.Met w'.2.1 m) (hl : rimLength w.2.1.1 n (level (.patch C) K) = rimLength w'.2.1.1 m (level (.patch C) K))
  (hN : ∀ k ≤ K, N (.patch C) k w.2.1.1 n = N (.patch C) k w'.2.1.1 m)
include hn hm hl hN

theorem read_source (h1 : sourcePoint (P598.alone w.2.1) 0 n ∈ onSphere (level (.patch C) K)) (h2 : sourcePoint (P598.alone w'.2.1) 0 m ∈ onSphere (level (.patch C) K)) :
    sourcePoint (P598.alone w.2.1) 0 n = sourcePoint (P598.alone w'.2.1) 0 m := by
  have a := ((D.shown.1 n hn).1 h1).2
  have b := ((D'.shown.1 m hm).1 h2).2
  rw [a, b, code_eq hN, hl]

theorem read_list (k : ℕ) : P598.localTarget w.2.1 n (level (.patch C) K) k = P598.localTarget w'.2.1 m (level (.patch C) K) k := by
  have a := (D.shown.1 n hn).2 k
  have b := (D'.shown.1 m hm).2 k
  rw [a, b, code_eq hN, hl]
end Read

variable {V O : Window} (hVO : points V ⊆ points O) (hOL : points O ⊆ points (level (.patch C) K))
variable (hF : restrictField (level (.patch C) K) (K13.frameOf w).1.1.1 = restrictField (level (.patch C) K) (K13.frameOf w').1.1.1)
variable (hA : AgreeIn (level (.patch C) K) (fun b b' n m => ∀ k ≤ K, N (.patch C) k b n = N (.patch C) k b' m) w.2.1.1 w'.2.1.1)
include D D' hOL hA

/-- Callers inside O have the same ends. -/
theorem inside_same (hOb : Bornology.IsBounded (points O)) {n m : ℕ} (hn : isPresent w.2.1.1 n) (hm : isPresent w'.2.1.1 m) (hi : InternalCaller (callerOf w.2.1.1 n) (points O))
    (hs : SameCaller (callerOf w.2.1.1 n) (callerOf w'.2.1.1 m)) :
    sourcePoint (P598.alone w.2.1) 0 n = sourcePoint (P598.alone w'.2.1) 0 m ∧ ∀ i, targetPoint (P598.alone w.2.1) 0 n i = targetPoint (P598.alone w'.2.1) 0 m i := by
  have t := D.nice.typ
  have t' := D'.nice.typ
  by_cases h1 : (callerOf w.2.1.1 n).kind = 1
  · have a1 := (P1896.half_iff _ _).1 h1
    have a2 := (P1896.half_iff _ _).1 (hs.2.2.1 ▸ h1)
    exact ⟨(P1868.source_half (D := w.2) t.tidy a1).trans (P1868.source_half (D := w'.2) t'.tidy a2).symm,
      fun i => (P1868.target_half (D := w.2) t.tidy a1 i).trans (P1868.target_half (D := w'.2) t'.tidy a2 i).symm⟩
  · have hn1 : K13.Met w.2.1 n := ⟨hn,h1⟩
    have hm1 : K13.Met w'.2.1 m := ⟨hm,fun e => h1 (hs.2.2.1.trans e)⟩
    have hi' : InternalCaller (callerOf w'.2.1.1 m) (points O) := by unfold InternalCaller at hi ⊢; rw [← hs.1]; exact hi
    have reg : ∀ {E : Window}, closure (points E) ⊆ points O → P227.Reg E := fun h => by
      obtain ⟨r,hr⟩ := hOb.subset_closedBall 0
      obtain ⟨M,hM⟩ := exists_nat_ge r
      exact ⟨M,.inl ((subset_closure.trans h).trans (hr.trans (Metric.closedBall_subset_closedBall hM)))⟩
    have inL : ∀ {u : P1759.Frame} (_ : Typ u) {n : ℕ} (_ : K13.Met (P1759.idle u.2) n) (_ : InternalCaller (callerOf u.2 n) (points O)) {z : ℂ} (_ : ‖z‖ = 1),
        (K13.quantum (K13.withBase u.2) n).embed z ∈ onSphere (level (.patch C) K) := fun {u} t {n} hn hi {z} hz => by
      obtain ⟨v,hv,e⟩ := P1815.rim_in t hn (reg hi) hz
      rw [e]; exact ⟨v,hOL (hi (frontier_subset_closure hv)),rfl⟩
    have G := D.nice.ends n hn1
    have G' := D'.nice.ends m hm1
    obtain ⟨v,hv,-⟩ := P1815.rim_in t (n := n) hn1 (reg hi) G.1
    obtain ⟨m',hm',hP,hN⟩ := hA.2.2 n hn (P1815.touches_at hv (hOL (hi (frontier_subset_closure hv))))
    have hS := hP.2.2 (.inl (hi.trans hOL))
    obtain rfl : m' = m := t'.unique hm' hm (hS.1.symm.trans hs.1) (hS.2.2.1.symm.trans hs.2.2.1)
    refine ⟨read_source D D' hn1 hm1 hP.2.1 hN (inL t hn1 hi G.1) (inL t' hm1 hi' G'.1),fun i => ?_⟩
    have h2 := read_list D D' hn1 hm1 hP.2.1 hN i
    have j1 : ∀ i, targetPoint (P598.alone w.2.1) 0 n i ∈ onSphere (level (.patch C) K) := fun i => inL t hn1 hi (G.2.2 i).1
    have j2 : ∀ i, targetPoint (P598.alone w'.2.1) 0 m' i ∈ onSphere (level (.patch C) K) := fun i => inL t' hm1 hi' (G'.2.2 i).1
    rw [target_all j1, target_all j2] at h2
    exact Option.some.inj h2

include hVO
/-- Crossing callers have partners with the same ends in V. -/
theorem crossing_same (hS : srcMark (level (.patch C) K) V O w = srcMark (level (.patch C) K) V O w') {n : ℕ} (hn : isPresent w.2.1.1 n)
    (hc : CrossingCaller (callerOf w.2.1.1 n) (points V) (points O)) :
    ∃ m, isPresent w'.2.1.1 m ∧ CrossingCaller (callerOf w'.2.1.1 m) (points V) (points O) ∧ restrictCaller (callerOf w.2.1.1 n) V [] = restrictCaller (callerOf w'.2.1.1 m) V [] ∧
      (sourcePoint (P598.alone w.2.1) 0 n ∈ onSphere V ∨ sourcePoint (P598.alone w'.2.1) 0 m ∈ onSphere V →
        sourcePoint (P598.alone w.2.1) 0 n = sourcePoint (P598.alone w'.2.1) 0 m) ∧
      ∀ k, P598.localTarget w.2.1 n V k = P598.localTarget w'.2.1 m V k := by
  have hVL := hVO.trans hOL
  have hVL' : onSphere V ⊆ onSphere (level (.patch C) K) := image_mono hVL
  obtain ⟨m,hm,hP,hN⟩ := hA.2.2 n hn ⟨hc.1.mono (inter_subset_inter_right _ hVL),hc.2.1.mono (inter_subset_inter_right _ hVL)⟩
  have hc' := P1815.cross_of hP hVL hOL hc
  have hk : (callerOf w.2.1.1 n).kind = (callerOf w'.2.1.1 m).kind := congrArg CellPattern.kind hP.1
  -- a source in V belongs to a caller of kind 0 or 2
  have met : ∀ {u : P1868.Full} (_ : Typ (K13.frameOf u)) {k : ℕ} (_ : isPresent u.2.1.1 k) (_ : sourcePoint (P598.alone u.2.1) 0 k ∈ onSphere V), K13.Met u.2.1 k :=
    fun {u} t {k} hk hx => ⟨hk,fun e => P1868.pole_outside V (P1868.source_half (D := u.2) t.tidy ((P1896.half_iff _ _).1 e) ▸ hx)⟩
  have key : ∀ {u : P1868.Full} (_ : Copy N C K S T R s u) {k l : ℕ} (_ : isPresent u.2.1.1 k) (_ : isPresent u.2.1.1 l) (_ : sourcePoint (P598.alone u.2.1) 0 k ∈ onSphere V)
      (_ : restrictCaller (callerOf u.2.1.1 k) (level (.patch C) K) [] = restrictCaller (callerOf u.2.1.1 l) (level (.patch C) K) []), k = l := fun E k l hk hl hx hp =>
    P1898.germ_unique E.nice.typ hk hl (P1815.dom_eq hp) (congrArg CellPattern.kind hp)
      (P1898.rim_meets E.nice.typ hk ((E.shown.1 k (met E.nice.typ hk hx)).1 (hVL' hx)).1)
  refine ⟨m,hm,hc',P227.restrict_smaller hVL hP.1,fun h => ?_,fun k => ?_⟩
  · have both : sourcePoint (P598.alone w.2.1) 0 n ∈ onSphere V ∧ sourcePoint (P598.alone w'.2.1) 0 m ∈ onSphere V := by
      rcases h with h | h
      · refine ⟨h,?_⟩
        have h1 : restrictCaller (callerOf w.2.1.1 n) (level (.patch C) K) [] ∈ srcMark (level (.patch C) K) V O w' := hS ▸ ⟨n,hn,hc,h,rfl⟩
        obtain ⟨m',q1,q2,q3,q4⟩ := h1
        obtain rfl : m' = m := key D' q1 hm q3 (q4.symm.trans hP.1)
        exact q3
      · refine ⟨?_,h⟩
        have h1 : restrictCaller (callerOf w'.2.1.1 m) (level (.patch C) K) [] ∈ srcMark (level (.patch C) K) V O w := hS ▸ ⟨m,hm,hc',h,rfl⟩
        obtain ⟨n',q1,q2,q3,q4⟩ := h1
        obtain rfl : n' = n := key D q1 hn q3 (q4.symm.trans hP.1.symm)
        exact q3
    exact read_source D D' (met D.nice.typ hn both.1) (met D'.nice.typ hm both.2) hP.2.1 hN (hVL' both.1) (hVL' both.2)
  · by_cases h1 : (callerOf w.2.1.1 n).kind = 1
    · rw [P1868.localTarget_half (D := w.2) D.nice.typ.tidy ((P1896.half_iff _ _).1 h1), P1868.localTarget_half (D := w'.2) D'.nice.typ.tidy ((P1896.half_iff _ _).1 (hk ▸ h1))]
    · exact target_small hVL' (read_list D D' ⟨hn,h1⟩ ⟨hm,fun e => h1 (hk.trans e)⟩ hP.2.1 hN) k

include hF
/-- The root points are the same. -/
theorem root_same (hR : rootMark (level (.patch C) K) V O w = rootMark (level (.patch C) K) V O w') (hb : w.2.2 ∈ onSphere V ↔ w'.2.2 ∈ onSphere V)
    (h : rootTrace w.2.1.1 ⊆ onSphere O ∨ w.2.2 ∈ onSphere V ∨ w'.2.2 ∈ onSphere V) : w.2.2 = w'.2.2 := by
  have hOL' : onSphere O ⊆ onSphere (level (.patch C) K) := image_mono hOL
  have hVL' : onSphere V ⊆ onSphere (level (.patch C) K) := image_mono (hVO.trans hOL)
  have tr : ∀ {u : P1868.Full} (_ : P1550.Nice u), rootTrace u.2.1.1 ⊆ onSphere O → u.2.2 ∈ onSphere (level (.patch C) K) := fun {u} E h => by
    obtain ⟨v,hv,e⟩ := root_mem E
    refine hOL' (h ?_)
    rw [e, ← root_front E]
    exact ⟨v,hv,rfl⟩
  have go : ∀ (_ : w.2.2 ∈ onSphere V ∨ rootTrace w.2.1.1 ⊆ onSphere O) (_ : w'.2.2 ∈ onSphere V ∨ rootTrace w'.2.1.1 ⊆ onSphere O), w.2.2 = w'.2.2 := fun h1 h2 => by
    unfold rootMark at hR
    rw [ite_eq_left h1, ite_eq_left h2] at hR
    have hl : rimLength w.2.1.1 (ro w) (level (.patch C) K) = rimLength w'.2.1.1 (ro w') (level (.patch C) K) :=
      P1896.rim_eq D.nice.typ D'.nice.typ hF (n := ro w) (m := ro w') (root_present D.nice) (root_present D'.nice) (Option.some.inj hR)
    have a := (D.shown.2 (h1.elim (fun h => hVL' h) (tr D.nice))).2
    have b := (D'.shown.2 (h2.elim (fun h => hVL' h) (tr D'.nice))).2
    exact a.trans ((congrArg (fun μ => R μ s) hl).trans b.symm)
  rcases h with h | h | h
  · exact go (.inr h) (.inr (hA.2.1 (h.trans hOL') ▸ h))
  · exact go (.inl h) (.inl (hb.1 h))
  · exact go (.inl (hb.2 h)) (.inl h)

/-- **Two explorations with the same seeds and marks have the same data in V, seen from O.** -/
theorem pair_same (hOb : Bornology.IsBounded (points O)) (hS : srcMark (level (.patch C) K) V O w = srcMark (level (.patch C) K) V O w')
    (hR : rootMark (level (.patch C) K) V O w = rootMark (level (.patch C) K) V O w') (hb : w.2.2 ∈ onSphere V ↔ w'.2.2 ∈ onSphere V) : K13.SameLocal V O w.2 w'.2 := by
  refine ⟨⟨P223.localField_le hOL hA.1,fun h => hA.2.1 (h.trans (image_mono hOL)),fun n m hn hm hi hs => ?_,fun n hn hc => ?_⟩,fun h => ?_⟩
  · exact inside_same D D' hOL hA hOb hn hm hi hs
  · exact crossing_same D D' hVO hOL hA hS hn hc
  · exact root_same D D' hVO hOL hF hA hR hb h

end Pair

end CriticalFK.P2035
#print axioms CriticalFK.P2035.pair_same
