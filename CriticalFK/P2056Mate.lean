import CriticalFK.P1991Twin
import CriticalFK.P1990Bases
import CriticalFK.P1993Defs

/-! P2056, part 1: **callers of two explorations with one signed field, seen through a similarity.** Every caller of r has a caller of r' with the corresponding domain and the same kind
(`caller_moved`, the existence in `P1991.node_moved`); one chart region for one domain (`region_fits`, `region_moved`); a caller has the least number of its region (`names_of`). Deterministic. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall Frame
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2056
open S10 S11 P1018
open K13 (Met caller quantum Data)
open P1853 (baseOf)
open P1832 (Tour)
open P1864 (signs)
open P1897 (bk mvP mvC Rel af)
open P1992 (Matched)
open P1991 (Known Sweeps move move_coe move_apply centred_of root_slot MovedBase)
open P231 (swp)

variable {z a : ℂ} {r r' : Tour}

/-- **Every caller has a mate.** -/
theorem caller_moved (ha : a ≠ 0) (h : Known r) (h' : Known r') (S : Sweeps z a r) (M : Matched (move z a ha).symm r r') (E : signs r' = P1915.pull z a (signs r)) {n : ℕ}
    (hn : Met r.2.1 n) : ∃ n', Met r'.2.1 n' ∧ (caller r'.2.1 n').kind = (caller r.2.1 n).kind ∧ (caller r'.2.1 n').node.domain = bk z a (caller r.2.1 n).node.domain := by
  obtain ⟨t, x, W, cW, eW⟩ := h.facts.own n hn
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
  obtain ⟨m, m1, m2⟩ := P1896.slot_of (d := K13.depth) (b := baseOf r'.2) (s := 0) h'.facts.fair (centred_of h') (C := callerFrom K13.depth (signs r') r'.2.1.1.2.2.1 i t y)
    ⟨i, t, y, X, hi, parX, hri, rfl, by rw [P231.caller_node hi]; exact y2.pres.trans hpx⟩
  have em : caller r'.2.1 m = callerFrom K13.depth (signs r') r'.2.1.1.2.2.1 i t y := m2
  have hk : (caller r'.2.1 m).kind = (caller r.2.1 n).kind := by rw [em, eW]; exact P1897.kindOf_len y1
  refine ⟨m, ⟨m1, fun h1 => hn.2 (hk.symm.trans h1)⟩, hk, ?_⟩
  rw [em, P231.caller_node hi, en]; exact y2.dom

/-- One region for one domain. -/
theorem region_fits {q q' : QuantumChart} {D : Window} (f : P223.Fits q D) (f' : P223.Fits q' D) : q.embed '' IGBlueprint.D = q'.embed '' IGBlueprint.D := by
  obtain ⟨A,hA⟩ := P231.exists_relative f' f
  show q.embed '' Metric.ball 0 1 = q'.embed '' Metric.ball 0 1
  rw [image_congr fun z hz => hA.2.2 z (Metric.ball_subset_closedBall hz), ← P1853.ball_onto A, image_image, P1853.ball_onto A]

theorem region_moved (ha : a ≠ 0) {q q' : QuantumChart} {D : Window} (f : P223.Fits q D) (f' : P223.Fits q' (bk z a D)) :
    q'.embed '' IGBlueprint.D = P701.affineSphere z a ⁻¹' (q.embed '' IGBlueprint.D) := by
  rw [region_fits f' (P1897.mvC_fits z ha q.disk f), ← move_coe ha, ← Homeomorph.image_symm, image_image]
  rfl

/-- **A caller has the least number of its region.** -/
theorem names_of {D : Data} (hJ : P231.Fair D.1.1.1) (hR : P1896.Rooted D.1.1.1 D.1.1.2.2.1) (hc : ∀ n, Met D.1 n → ValidQuantumChart K13.depth (K13.alone D.1).1 0 n) {n : ℕ}
    (hn : Met D.1 n) : K13.Names D.1 (callerRegion (K13.alone D.1) 0 n) (decide ((caller D.1 n).kind = 0)) n := by
  refine ⟨⟨hn,by simp,rfl⟩,fun m hm ⟨h1,h2,h3⟩ => hm.ne ?_⟩
  have hk : (caller D.1 m).kind = (caller D.1 n).kind := by
    have k1 := h1.2; have k2 := hn.2
    simp only [decide_eq_true_eq] at h2
    revert k1 k2 h2
    generalize (caller D.1 m).kind = k
    generalize (caller D.1 n).kind = l
    revert k l; decide
  exact P1896.slot_unique (d := K13.depth) (b := (K13.alone D.1).1) (s := 0) hJ hR h1.1 hn.1 (P1864.domain_eq (hc m h1) (hc n hn) h3) hk

theorem aff_inv (ha : a ≠ 0) (w : Sph) : P701.affineSphere (-z / a) a⁻¹ (P701.affineSphere z a w) = w := by
  induction w using OnePoint.rec with
  | infty => rfl
  | coe w =>
    show pt (-z / a + a⁻¹ * (z + a * w)) = pt w
    congr 1; field_simp; ring

theorem aff_inv' (ha : a ≠ 0) (w : Sph) : P701.affineSphere z a (P701.affineSphere (-z / a) a⁻¹ w) = w := by
  have h := aff_inv (z := -z / a) (inv_ne_zero ha) w
  have e1 : -(-z / a) / a⁻¹ = z := by field_simp
  rwa [e1, inv_inv] at h

/-- The similarity backwards. -/
theorem base_back (ha : a ≠ 0) {D D' : Data} (E : MovedBase z a D D') : MovedBase (-z / a) a⁻¹ D' D := by
  refine ⟨?_,?_⟩
  · have e : D'.1.1.1 = P1990.zoomSign z a D.1.1.1 := E.field
    show D.1.1.1 = P1990.zoomSign (-z / a) a⁻¹ D'.1.1.1
    rw [e, P1990.zoomSign_forth ha]
  · rw [E.root, ← preimage_comp]
    have : P701.affineSphere z a ∘ P701.affineSphere (-z / a) a⁻¹ = id := funext (aff_inv' ha)
    rw [this, preimage_id]

/-- What is used of the second exploration (that of y): the walls and callers go back to the first one. -/
structure Second (z a : ℂ) (r' : Tour) : Prop where
  known : Known r'
  sweeps : Sweeps (-z / a) a⁻¹ r'
  walls : ∀ ha : a ≠ 0, SameSystem (mapSystem (move (-z / a) a⁻¹ (inv_ne_zero ha)).symm (S10.walls false (signs r'))) (S10.walls false (P1915.pull (-z / a) a⁻¹ (signs r')))
  ends : ∀ n, Met r'.2.1 n → ∀ k, K13.target r'.2.1 n k ∈ S04.boundaryCircle

/-- **Every caller of the second exploration is seen in the first.** -/
theorem caller_back (ha : a ≠ 0) (h : Known r) (h' : Second z a r') (E : MovedBase z a r.2 r'.2) {n : ℕ} (hn : Met r'.2.1 n) :
    ∃ k, Met r.2.1 k ∧ (caller r.2.1 k).kind = (caller r'.2.1 n).kind ∧ (caller r'.2.1 n).node.domain = bk z a (caller r.2.1 k).node.domain := by
  have E' := base_back ha E
  obtain ⟨k,h1,h2,h3⟩ := caller_moved (inv_ne_zero ha) h'.known h h'.sweeps (P1991.matched_base (inv_ne_zero ha) E' (h'.walls ha)) E'.field hn
  refine ⟨k,h1,h2,TopologicalSpace.Opens.ext (Set.ext fun w => ?_)⟩
  rw [h3]
  show w ∈ points _ ↔ af (-z / a) a⁻¹ (af z a w) ∈ points _
  have : af (-z / a) a⁻¹ (af z a w) = w := by unfold P1897.af; field_simp; ring
  rw [this]

end CriticalFK.P2056
#print axioms CriticalFK.P2056.caller_back
