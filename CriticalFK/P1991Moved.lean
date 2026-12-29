import CriticalFK.P1897Pair
import CriticalFK.P1901Off
import CriticalFK.P1896Slots
import CriticalFK.P1992Rings
import CriticalFK.P1864Chart
import CriticalFK.P1991Frame

/-! P1991: **one caller of two explorations** (`node_moved`, `chart_moved`): the second signed field is the first one, seen through a similarity; two callers with corresponding regions and equal kind have
corresponding nodes, their charts differ by an automorphism of the disk, and the scalar fields in the disks differ by the same automorphism. The walls correspond by `P1992.Matched`, the nodes by the
sweep of P1897. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall Frame
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1991
open S10 S11 P1018
open K13 (Met caller quantum)
open P1853 (baseOf)
open P1832 (Tour)
open P1864 (signs)
open P1897 (bk mvP mvC Rel af)
open P1992 (Matched)
open P231 (swp ChartsVia mv)

/-- What is used of one exploration. -/
structure Known (r : Tour) : Prop where
  seen : P1864.Seen r
  shown : K13.Realizes r.1 r.2
  facts : P1901.Facts r

/-- What is used of one exploration and one similarity. -/
def Sweeps (z a : ℂ) (r : Tour) : Prop :=
  ∀ W, Occurs (walls false (signs r)) W → ∀ s x, (swp (signs r) W s x).present = true → P227.atNode (P1897.Same z a (0 : ℤ)) (swp (signs r) W s x)

variable {z a : ℂ} {r r' : Tour}

theorem centred_of (h : Known r) : ∃ R, comparisonWalls (signs r) r.2.1.1.2.2.1 = some R ∧ WallParity false R := by
  obtain ⟨R, h1, h2, -⟩ := h.shown.central; exact ⟨R, h1, h2⟩

/-- The root caller on a canonical side of a wall: chart and mean. -/
theorem root_slot (h : Known r) {i : ℕ} {t : Side} {W : S10.Wall} (hw : comparisonWalls (signs r) i = some W) (hp : WallParity false W)
    (hr : i = r.2.1.1.2.2.1 ∨ Disjoint (wallTrace (comparisonWalls (signs r)) r.2.1.1.2.2.1) (W.side t)) :
    ∃ q : QuantumChart, ∃ k : Fld dWin, P223.Fits q (sideWindow W t) ∧ q.Pulls 0 (restrictField (sideWindow W t) (liftAtWall (signs r) W)) k ∧
      P231.Tr (shift k (-(baseMean W t * heightGap))) := by
  obtain ⟨m, m1, m2⟩ := P1896.slot_of (d := K13.depth) (b := baseOf r.2) (s := 0) h.facts.fair (centred_of h) (C := callerFrom K13.depth (signs r) r.2.1.1.2.2.1 i t [])
    ⟨i, t, [], W, hw, hp, hr, rfl, rfl⟩
  have e : caller r.2.1 m = callerFrom K13.depth (signs r) r.2.1.1.2.2.1 i t [] := m2
  have hm : Met r.2.1 m := ⟨m1, by rw [e]; show (0 : Fin 3) ≠ 1; decide⟩
  have en : (caller r.2.1 m).node = swp (signs r) W t [] := by rw [e]; exact P231.caller_node hw
  obtain ⟨p1, p2⟩ := h.facts.read m hm
  have f := h.facts.fits m hm
  rw [en] at p1 p2 f
  exact ⟨_, _, f, p1, p2⟩

/-- **One node.** -/
theorem node_moved (ha : a ≠ 0) (h : Known r) (h' : Known r') (S : Sweeps z a r) (M : Matched (move z a ha).symm r r') (E : signs r' = P1915.pull z a (signs r)) {n n' : ℕ}
    (hn : Met r.2.1 n) (hn' : Met r'.2.1 n') (hk : (caller r'.2.1 n').kind = (caller r.2.1 n).kind) (hD : (caller r'.2.1 n').node.domain = bk z a (caller r.2.1 n).node.domain) :
    ∃ g : PlaneField, Rel z a 0 g (caller r.2.1 n).node (caller r'.2.1 n').node := by
  obtain ⟨t, x, W, cW, eW⟩ := h.facts.own n hn
  obtain ⟨t', x', W', cW', eW'⟩ := h'.facts.own n' hn'
  replace eW' : caller r'.2.1 n' = callerFrom K13.depth (signs r') r'.2.1.1.2.2.1 (callerIndex n').1 t' x' := eW'
  replace cW' : P223.CallerAt K13.depth (signs r') r'.2.1.1.2.2.1 (callerIndex n').1 t' x' W' := cW'
  have oW := P231.occurs_of h.facts.fair cW.wall cW.parity
  obtain ⟨X, oX, tX, sX⟩ := M.carry h.seen oW
  have back : ∀ A : Set Sph, P1917.aff z a ha '' ((move z a ha).symm '' A) = A := fun A => by
    show move z a ha '' _ = A
    rw [image_image]; simp
  have mate : P1897.Mate (P1917.aff z a ha) W X := ⟨by rw [tX, back], by rw [show X.left = _ from (sX .left).1, back]; rfl⟩
  have hv := h.seen.nice.valid false
  have hv' := h'.seen.nice.valid false
  have parX : WallParity false X := (hv'.1 X oX).2.1
  obtain ⟨i, hi, hri⟩ : ∃ i, comparisonWalls (signs r') i = some X ∧ (i = r'.2.1.1.2.2.1 ∨ Disjoint (wallTrace (comparisonWalls (signs r')) r'.2.1.1.2.2.1) (X.side t)) := by
    rcases cW.root with e | e
    · obtain ⟨R, h1, h2⟩ := centred_of h'
      have e1 : R.loop.trace = X.loop.trace := by
        have c1 : P1855.centreOf r' = R.loop.trace := by unfold P1855.centreOf wallTrace; rw [h1]
        have c2 : P1855.centreOf r = W.loop.trace := by
          unfold P1855.centreOf wallTrace
          rw [show comparisonWalls (signs r) r.2.1.1.2.2.1 = some W from by rw [← cW.wall]; exact congrArg _ e.symm]
        rw [← c1, tX, M.centre, c2]
      obtain rfl := P1992.wall_one h'.seen (P231.occurs_of h'.facts.fair h1 h2) oX e1
      exact ⟨_, h1, .inl rfl⟩
    · obtain ⟨j, hj⟩ := oX
      refine ⟨2 * j + 1, (P220.comparisonWalls_odd _ _).trans hj, .inr ?_⟩
      have := M.centre
      unfold P1855.centreOf at this
      rw [this, (sX t).1]
      exact (disjoint_image_iff (move z a ha).symm.injective).2 e
  obtain ⟨k, hkk⟩ := P1897.lift_mate (z := z) ha (J := signs r) (K := signs r') (j := 0) (by rw [E, Int.cast_zero, zero_mul, P1897.shift_nil]) (h.facts.lift W oW).1 (h'.facts.lift X oX).1
  replace hkk : liftAtWall (signs r') X = mvP z a k (liftAtWall (signs r) W) := hkk
  have win := P1897.mate_window ha mate (P202.valid_of hv oW) (P202.valid_of hv' oX) t
  have hb : baseMean X t = baseMean W t := by unfold baseMean; rw [(sX t).2]
  have k0 : (k : ℝ) = 0 := by
    obtain ⟨q, u, f1, f2, f3⟩ := root_slot h cW.wall cW.parity cW.root
    obtain ⟨q', u', f1', f2', f3'⟩ := root_slot h' hi parX hri
    rw [win] at f1' f2'
    rw [hkk] at f2'
    have := P1897.mean_moved ha f1 f1' f2 f2' f3 f3'
    linarith
  rw [k0] at hkk
  have e : ∀ y, swp (signs r') X t y = P214.from' (baseMean W t + 0) (bk z a (sideWindow W t)) (baseMean W t + 0)
      (restrictField (bk z a (sideWindow W t)) (mvP z a 0 (liftAtWall (signs r) W))) y := fun y => by
    show P214.from' (baseMean X t) (sideWindow X t) (baseMean X t) (restrictField (sideWindow X t) (liftAtWall (signs r') X)) y = _
    rw [hkk, hb, win, add_zero]
  have en : (caller r.2.1 n).node = swp (signs r) W t x := by rw [eW]; exact P231.caller_node cW.wall
  have hpx : (swp (signs r) W t x).present = true := by rw [← en]; exact hn.1.1.elim fun _ _ => by rw [eW]; exact cW.present
  obtain ⟨y, y1, y2⟩ := (P1897.sweep_rel (z := z) (k := 0) (c := baseMean W t) (d := baseMean W t) (h := liftAtWall (signs r) W) (V := sideWindow W t) ha
    fun x hx => by have := S W oW t x hx; rw [Int.cast_zero] at this; exact this).1 x hpx
  rw [← e] at y2
  have cX : P223.CallerAt K13.depth (signs r') r'.2.1.1.2.2.1 i t y X := ⟨hi, parX, hri, by rw [P231.caller_node hi]; exact y2.pres.trans hpx⟩
  have key := P1896.caller_eq (J := signs r') h'.facts.fair (centred_of h') cX cW' (by
    rw [← eW', hD, P231.caller_node hi, en]; exact y2.dom) (by
    rw [← eW', hk, eW]; exact P1897.kindOf_len y1)
  refine ⟨liftAtWall (signs r) W, ?_⟩
  have en' : (caller r'.2.1 n').node = swp (signs r') X t y := by rw [eW']; exact (congrArg UnroutedCaller.node key).symm.trans (P231.caller_node hi)
  rw [en, en']; exact y2

/-- **Two charts of one caller, and its field in both.** -/
theorem chart_moved (ha : a ≠ 0) (h : Known r) (h' : Known r') {n n' : ℕ} (hn : Met r.2.1 n) (hn' : Met r'.2.1 n') {g : PlaneField}
    (R : Rel z a 0 g (caller r.2.1 n).node (caller r'.2.1 n').node) :
    ∃ A : S04.DiskAut, ChartsVia A (mvC z ha (quantum r.2.1 n).disk (quantum r.2.1 n)).embed (quantum r'.2.1 n').embed ∧
      unitScalar K13.depth (baseOf r'.2) 0 n' = mv A (unitScalar K13.depth (baseOf r.2) 0 n) := by
  have f := h.facts.fits n hn
  have f' := h'.facts.fits n' hn'
  have p := (h.facts.read n hn).1
  have p' := (h'.facts.read n' hn').1
  rw [R.fld, ← P231.Q_nil] at p
  have e0 : mvP z a 0 g = MoT.S03F1.comp ⊤ (af z a) g := by unfold mvP; rw [zero_mul, P1897.shift_nil]
  rw [R.fld', e0, ← P231.Q_nil] at p'
  have p1 := P1897.mvC_pulls z ha (quantum r.2.1 n).disk f 0 0 ((P1897.pulls_res f 0).1 p)
  have p1' := (P1897.pulls_res f' 0).1 p'
  rw [P231.Q_nil, zero_mul, zero_add, P1897.shift_nil, P1897.shift_nil, ← P231.Q_nil] at p1
  have fm := P1897.mvC_fits z ha (quantum r.2.1 n).disk f
  rw [R.dom] at f'
  obtain ⟨A, hA⟩ := P231.exists_relative f' fm
  refine ⟨A, hA, ?_⟩
  have e := P231.reading_eq fm f' hA 0 le_top le_top (c := 0) p1 p1' (by rw [P1897.shift_nil])
  rw [e, P1897.shift_nil]
  unfold MoT.chg; rw [P231.corr_zero]

end CriticalFK.P1991
#print axioms CriticalFK.P1991.node_moved
#print axioms CriticalFK.P1991.chart_moved
