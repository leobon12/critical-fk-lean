import CriticalFK.P1897Callers

/-! P1897: two frames which are alike at a shell have the same callers after the similarity, with proportional boundary lengths. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall Frame
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1897
open S10 S11 P1759 P1018 P1895
open P1896 (Typ baseOf)
open IGBlueprint.Lib.N21_2Fin (CodeIx)

variable {z a : ℂ} {ε : Finset ℕ → Option CodeIx → ℕ → ℝ} {u u' : Frame}

/-- What two alike frames have in common. -/
structure Alike (z a : ℂ) (ha : a ≠ 0) (u u' : Frame) : Prop where
  mates : SameW (P1917.aff z a ha) (walls false u.2.1) (walls false u'.2.1)
  lifts : ∀ W W', Occurs (walls false u.2.1) W → Occurs (walls false u'.2.1) W' → ∃ k : ℤ,
    liftAtWall u'.2.1 W' = mvP z a k (liftAtWall u.2.1 W)
  root : P1917.aff z a ha '' rootTrace u'.2 = rootTrace u.2

theorem alike_of (ha : a ≠ 0) (hε : Scales ε) (h : Ready ε u) (h' : Ready ε u') (m : Movable ε z a ha u)
    (e1 : u'.1.1.2 = P1915.pull z a u.1.1.2) (e2 : P1917.aff z a ha '' u'.1.2.trace = u.1.2.trace)
    (e3 : SameW (P1917.aff z a ha) (comparisonWalls u.2.1) (comparisonWalls u'.2.1)) : Alike z a ha u u' := by
  have hL : LoopsVia (P1917.aff z a ha) u.2.1 u'.2.1 := loopsVia_of h.pair h'.pair (by rw [e1]; exact m.add)
  have hW := partners h.nice hL e3
  obtain ⟨j, hj⟩ := field_match hε h'.fine m.fine (inside_moved h.fine.valid h'.fine.valid m.fine.valid m.sys hW)
  refine ⟨hW, fun W W' o o' => ?_, ?_⟩
  · exact lift_mate ha hj (h.nice.lift false W o).1 (h'.nice.lift false W' o').1
  · have t : ∀ {v : Frame}, Typ v → rootTrace v.2 = v.1.2.trace := fun hv => hv.trace
    rw [t h.typ, t h'.typ, e2]

/-- **The means at mates** rise by the same whole number of gaps. -/
theorem mean_mate (ha : a ≠ 0) (h : Ready ε u) (h' : Ready ε u') (A : Alike z a ha u u') {W W' : S10.Wall}
    (o : Occurs (walls false u.2.1) W) (o' : Occurs (walls false u'.2.1) W') (hm : Mate (P1917.aff z a ha) W W') {k : ℤ}
    (hk : liftAtWall u'.2.1 W' = mvP z a k (liftAtWall u.2.1 W)) (s : Side) : baseMean W' s = baseMean W s + k := by
  have v := (h.fine.valid.1 W o).1
  have v' := (h'.fine.valid.1 W' o').1
  obtain ⟨t, ht⟩ := exists_can h.typ o
  have ht' := (can_mate hm o o' A.root t).1 ht
  obtain ⟨n, n1, n2, n3, -⟩ := back h.typ (x := []) ht rfl
  obtain ⟨n', n1', n2', n3', -⟩ := back h'.typ (x := []) ht' rfl
  have m : K13.Met (idle u.2) n := ⟨n1, by show (callerOf u.2 n).kind ≠ 1; rw [n3]; simp [kindOf]⟩
  have m' : K13.Met (idle u'.2) n' := ⟨n1', by show (callerOf u'.2 n').kind ≠ 1; rw [n3']; simp [kindOf]⟩
  obtain ⟨r, r1, r2⟩ := h.read n m
  obtain ⟨r', r1', r2'⟩ := h'.read n' m'
  have f : P223.Fits (K13.quantum (idle u.2) n) (callerOf u.2 n).node.domain := P231.fits_slot (h.typ.charts n m)
  have f' : P223.Fits (K13.quantum (idle u'.2) n') (callerOf u'.2 n').node.domain := P231.fits_slot (h'.typ.charts n' m')
  rw [n2] at r1 r2 f
  rw [n2'] at r1' r2' f'
  have q1 : (K13.quantum (idle u.2) n).Pulls 0 (restrictField (sideWindow W t) (liftAtWall u.2.1 W)) r := r1
  have q1' : (K13.quantum (idle u'.2) n').Pulls 0 (restrictField (sideWindow W' t) (liftAtWall u'.2.1 W')) r' := r1'
  have g : P223.Fits (K13.quantum (idle u.2) n) (sideWindow W t) := f
  have g' : P223.Fits (K13.quantum (idle u'.2) n') (sideWindow W' t) := f'
  rw [mate_window ha hm v v' t, hk] at q1'
  rw [mate_window ha hm v v' t] at g'
  have h1 : baseMean W' t = baseMean W t + k := mean_moved ha g g' q1 q1' r2 r2'
  rw [baseMean_eq, baseMean_eq] at h1 ⊢
  linarith

/-- **The nodes at mates.** -/
theorem nodes_mate (ha : a ≠ 0) (h : Ready ε u) (h' : Ready ε u') (m : Movable ε z a ha u) (A : Alike z a ha u u') {W W' : S10.Wall}
    (o : Occurs (walls false u.2.1) W) (o' : Occurs (walls false u'.2.1) W') (hm : Mate (P1917.aff z a ha) W W') (s : Side) :
    (∀ x, (nd u.2 W s x).present = true → ∃ y : List ℕ, y.length = x.length ∧ (nd u'.2 W' s y).present = true ∧
      (nd u'.2 W' s y).domain = bk z a (nd u.2 W s x).domain) ∧
    ∀ y, (nd u'.2 W' s y).present = true → ∃ x : List ℕ, x.length = y.length ∧ (nd u.2 W s x).present = true ∧
      (nd u'.2 W' s y).domain = bk z a (nd u.2 W s x).domain := by
  obtain ⟨k, hk⟩ := A.lifts W W' o o'
  have hv := mate_window ha hm (h.fine.valid.1 W o).1 (h'.fine.valid.1 W' o').1 s
  have hb := mean_mate ha h h' A o o' hm hk s
  have e : ∀ y, nd u'.2 W' s y = P214.from' (baseMean W s + k) (bk z a (sideWindow W s)) (baseMean W s + k)
      (restrictField (bk z a (sideWindow W s)) (mvP z a k (liftAtWall u.2.1 W))) y := fun y => by
    show P214.from' (baseMean W' s) (sideWindow W' s) (baseMean W' s) (restrictField (sideWindow W' s) (liftAtWall u'.2.1 W')) y = _
    rw [hk, hb, hv]
  obtain ⟨h1, h2⟩ := sweep_rel (z := z) (k := (k : ℝ)) (c := baseMean W s) (d := baseMean W s) (h := liftAtWall u.2.1 W) (V := sideWindow W s) ha
    fun x hx => m.same k W o s x hx
  constructor
  · intro x hx
    obtain ⟨y, y1, y2⟩ := h1 x hx
    exact ⟨y, y1, by rw [e]; exact y2.pres.trans hx, by rw [e]; exact y2.dom⟩
  · intro y hy
    rw [e] at hy
    obtain ⟨x, x1, x2⟩ := h2 y hy
    exact ⟨x, x1, x2.pres.symm.trans hy, by rw [e]; exact x2.dom⟩

theorem kindOf_len {x y : List ℕ} (h : y.length = x.length) : kindOf y = kindOf x := by
  unfold kindOf
  rw [h]
  have : y = [] ↔ x = [] := by rw [← List.length_eq_zero_iff, ← List.length_eq_zero_iff, h]
  simp only [this]

/-- The caller D is the caller C before the similarity. -/
def Moved (z a : ℂ) (C D : UnroutedCaller) : Prop :=
  D.node.domain = bk z a C.node.domain ∧ C.kind = D.kind ∧ C.interiorSide = D.interiorSide

/-- **The callers correspond.** -/
theorem callers_mate (ha : a ≠ 0) (h : Ready ε u) (h' : Ready ε u') (m : Movable ε z a ha u) (A : Alike z a ha u u') :
    (∀ n, isPresent u.2 n → ∃ n', isPresent u'.2 n' ∧ Moved z a (callerOf u.2 n) (callerOf u'.2 n')) ∧
    ∀ n', isPresent u'.2 n' → ∃ n, isPresent u.2 n ∧ Moved z a (callerOf u.2 n) (callerOf u'.2 n') := by
  constructor
  · intro n hn
    obtain ⟨W, s, x, c1, c2, c3, c4, c5⟩ := slot h.typ hn
    obtain ⟨W', o', hm⟩ := A.mates.1 W c1.1
    obtain ⟨y, y1, y2, y3⟩ := (nodes_mate ha h h' m A c1.1 o' hm s).1 x c2
    obtain ⟨n', d1, d2, d3, d4⟩ := back h'.typ ((can_mate hm c1.1 o' A.root s).1 c1) y2
    exact ⟨n', d1, by rw [d2, c3]; exact y3, by rw [c4, d3, kindOf_len y1], by rw [c5, d4]⟩
  · intro n' hn
    obtain ⟨W', s, y, c1, c2, c3, c4, c5⟩ := slot h'.typ hn
    obtain ⟨W, o, hm⟩ := A.mates.2 W' c1.1
    obtain ⟨x, x1, x2, x3⟩ := (nodes_mate ha h h' m A o c1.1 hm s).2 y c2
    obtain ⟨n, d1, d2, d3, d4⟩ := back h.typ ((can_mate hm o c1.1 A.root s).2 c1) x2
    exact ⟨n, d1, by rw [d2, c3]; exact x3, by rw [c4, d3, kindOf_len x1], by rw [c5, d4]⟩

/-- Callers of kind 1 have no length. -/
theorem half_length (h : Typ u) {n : ℕ} (h1 : (callerOf u.2 n).kind = 1) (V : Window) : rimLength u.2 n V = 0 := by
  have e : ((P598.alone (idle u.2)).1.quantum 0 n).disk.2.2 = 0 := (h.tidy n ((P1896.half_iff _ _).1 h1)).2
  unfold rimLength localBoundaryMeasure
  rw [e]; simp

/-- **The boundary lengths** in a window where the real field is the moved one plus τ. -/
theorem length_mate (ha : a ≠ 0) (h : Typ u) (h' : Typ u') {n n' : ℕ} (hn : isPresent u.2 n) (hn' : isPresent u'.2 n')
    (hm : Moved z a (callerOf u.2 n) (callerOf u'.2 n')) {O : Window} (τ : ℝ)
    (hF : restrictField O u'.1.1.1 = restrictField O (shift (MoT.S03F1.comp ⊤ (af z a) u.1.1.1) (2 * Real.log ‖a‖ + τ))) :
    (rimLength u'.2 n' O).map (P1917.aff z a ha) =
      ENNReal.ofReal (Real.exp τ) • (((K13.quantum (idle u.2) n).disk.2.2 : Measure ℂ).map (K13.quantum (idle u.2) n).embed).restrict
        (P1917.aff z a ha '' onSphere O) := by
  by_cases h1 : (callerOf u.2 n).kind = 1
  · have e : ((P598.alone (idle u.2)).1.quantum 0 n).disk.2.2 = 0 := (h.tidy n ((P1896.half_iff _ _).1 h1)).2
    have e' : (K13.quantum (idle u.2) n).disk.2.2 = 0 := e
    rw [half_length h' (hm.2.1.symm.trans h1), e']; simp
  · have m1 : K13.Met (idle u.2) n := ⟨hn, h1⟩
    have m2 : K13.Met (idle u'.2) n' := ⟨hn', fun e => h1 (hm.2.1.trans e)⟩
    exact length_moved ha (P231.fits_slot (h.charts n m1)) (P231.fits_slot (h'.charts n' m2)) hm.1 τ (h.charts n m1).2.2 (h'.charts n' m2).2.2
      (show restrictField O u'.2.2.1 = restrictField O (shift (MoT.S03F1.comp ⊤ (af z a) u.2.2.1) _) by rw [h.real, h'.real]; exact hF)
      (h.disks n m1) (h'.disks n' m2)

end CriticalFK.P1897
#print axioms CriticalFK.P1897.alike_of
#print axioms CriticalFK.P1897.callers_mate
#print axioms CriticalFK.P1897.length_mate
