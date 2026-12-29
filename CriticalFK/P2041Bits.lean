import CriticalFK.P2041Break
import CriticalFK.P2072

/-! P2041, part 7: **the bits of an address** (`bits`): a later address shows (false,false); a first address of its caller shows kind and side, only the red root shows the coin of the blue one.
And: callers inside O₁ which are the same are red roots together (`red_inner`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2041
open CriticalFK.I01
open K13 (Data)
open P1552 P1553
open P598 (kid)

/-- The number of the red root. -/
def red (D : Data) : ℕ := K13.rootCaller D.1 false

variable {w : Full} {V : Visits}

theorem life_pos (H : One w V) (b : S12.Address) : (0 : ℝ≥0∞) < life w.2 (V b).caller (V b).goal := by
  obtain ⟨f,S⟩ := exists_sep (met H ⟨b,rfl⟩)
  exact lt_of_le_of_lt zero_le (S.life (V b).goal ((V b).goal + 1) (by omega))

/-- A caller has only one first address. -/
theorem first_one (H : One w V) {a b : S12.Address} (ha : (V a).start = 0) (hb : (V b).start = 0) (e : (V a).caller = (V b).caller) : a = b := by
  have cov : ∀ c, (V c).start = 0 → Covers w.2 V (V c).caller 0 0 c := fun c hc => by
    obtain ⟨r,h1,h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (life_pos H c)
    have hg := start_goal H.good c hc
    refine ⟨rfl,hc.le,r,by exact_mod_cast h1,h2,by rw [hg] at h2; exact h2,?_⟩
    rw [hg]; exact agree_refl _ _ _ _
  exact H.good.coverings.unique _ _ _ _ _ (e ▸ cov a ha) (cov b hb)

/-- **The bits.** -/
theorem bits (H : One w V) (b : S12.Address) : ((V b).start ≠ 0 → (V b).positive = false ∧ (V b).up = false) ∧
    ((V b).start = 0 → (V b).positive = decide ((K13.caller w.2.1 (V b).caller).kind = 0) ∧
      (V b).up = (decide ((K13.caller w.2.1 (V b).caller).kind = 0) && xor (decide ((V b).caller = red w.2)) (K13.caller w.2.1 (V b).caller).interiorSide)) := by
  have T := H.good.tour.1
  have hb := T.roots true
  have hr := T.roots false
  have opp := K13.roots_opposite hb hr
  have hne : K13.rootCaller w.2.1 true ≠ red w.2 := fun e => by
    unfold red at e
    have h1 := hb.2.2.2.2 rfl
    rw [e] at h1
    exact absurd (hr.2.2.2.1 h1) (by decide)
  have hred : (V [0]).positive = decide ((K13.caller w.2.1 (V [0]).caller).kind = 0) ∧
      (V [0]).up = (decide ((K13.caller w.2.1 (V [0]).caller).kind = 0) && xor (decide ((V [0]).caller = red w.2)) (K13.caller w.2.1 (V [0]).caller).interiorSide) := by
    rw [T.red.caller, T.red.positive, T.red.up, hr.2.1, opp]
    simp [red]
  refine K13.address_cases (fun b => ((V b).start ≠ 0 → (V b).positive = false ∧ (V b).up = false) ∧ ((V b).start = 0 → (V b).positive = decide ((K13.caller w.2.1 (V b).caller).kind = 0) ∧
      (V b).up = (decide ((K13.caller w.2.1 (V b).caller).kind = 0) && xor (decide ((V b).caller = red w.2)) (K13.caller w.2.1 (V b).caller).interiorSide))) ?_ ?_ (fun a i _ => ?_) b
  · refine ⟨fun h => absurd T.blue.start h,fun _ => ?_⟩
    rw [T.blue.caller, T.blue.positive, T.blue.up, hb.2.1]
    simp [hne]
  · exact ⟨fun h => absurd T.red.start h,fun _ => hred⟩
  · -- a first address of the red root is [0]
    by_cases h0 : (V (K13.kid a i)).start = 0 ∧ (V (K13.kid a i)).caller = red w.2
    · have e : K13.kid a i = [0] := first_one H h0.1 T.red.start (h0.2.trans T.red.caller.symm)
      rw [e]; exact ⟨fun h => absurd T.red.start h,fun _ => hred⟩
    obtain ⟨j,hj,c,-,hW⟩ := T.children a i
    dsimp only at hW
    split_ifs at hW with h1 h2
    · obtain ⟨n,hn,hE⟩ := hW
      have hk : (K13.caller w.2.1 n).kind = 0 := hn.1.2.1.2 rfl
      refine ⟨fun h => absurd hE.start h,fun h => ?_⟩
      have hnr : n ≠ red w.2 := fun e => h0 ⟨h,hE.caller.trans e⟩
      rw [hE.caller, hE.positive, hE.up, hk]
      simp [hnr]
    · refine ⟨fun _ => by rw [hW]; exact ⟨rfl,rfl⟩,fun h => ?_⟩
      rw [hW] at h
      exact absurd h hj.1.1.1.ne'
    · obtain ⟨n,hn,hE⟩ := hW
      have hk : (K13.caller w.2.1 n).kind ≠ 0 := fun h => by have := hn.1.2.1.1 h; cases this
      refine ⟨fun h => absurd hE.start h,fun _ => ?_⟩
      rw [hE.caller, hE.positive, hE.up]
      simp [hk]

/-! ### Red roots inside a window -/

open P1853 (baseOf)
open P1901 (signs)
open P2072 (Room)
open S11 (comparisonWalls wallTrace)

theorem root_side {r : P1832.Tour} (R : Room r) {W : S10.Wall} (hW : comparisonWalls (signs r) ((baseOf r.2).roots 0) = some W) {b : Bool} {n : ℕ} (hn : K13.IsRoot r.2.1 b n) :
    ∃ t, (K13.caller r.2.1 n).node = P231.swp (signs r) W t [] := by
  obtain ⟨t,a,X,hC,e⟩ := R.facts.own n hn.1
  have hk := hn.2.1
  rw [e, P231.caller_kind] at hk
  have ha : a = [] := by
    by_contra h0
    rw [ite_eq_right h0] at hk
    split_ifs at hk <;> exact absurd hk (by decide)
  subst ha
  have hi : (S11.callerIndex n).1 = (baseOf r.2).roots 0 := hn.2.2.1
  have hX := hC.wall
  rw [hi] at hX
  obtain rfl : W = X := Option.some.inj (hW.symm.trans hX)
  exact ⟨t,by rw [e, P231.caller_node hC.wall]⟩

/-- Two walls with one loop have the same sides. -/
theorem same_sides {W X : S10.Wall} (hW : W.Valid) (hX : X.Valid) (h : W.loop.trace = X.loop.trace) (t : Side) : ∃ t', W.side t = X.side t' := by
  have c : ∀ {Y : S10.Wall} (_ : Y.Valid) (s : Side), IsPreconnected (Y.side s) ∧ (Y.side s).Nonempty := fun {Y} hY s => by
    obtain ⟨z,hz⟩ := P202.sideWindow_nonempty hY s
    rw [P209.points_sideWindow hY] at hz
    refine ⟨?_,⟨_,hz⟩⟩
    exact (P209.sides hY s).connA.isPreconnected
  obtain ⟨t',h1⟩ := P202.exists_side hX (c hW t).1 (h ▸ P202.side_disj hW t)
  obtain ⟨t'',h2⟩ := P202.exists_side hW (c hX t').1 (h ▸ P202.side_disj hX t')
  obtain ⟨z,hz⟩ := (c hW t).2
  have h3 : W.side t'' ⊆ W.side t := by
    refine P202.sub_side hW (c hW t'').1 (P202.side_disj hW t'') ⟨z,h2 (h1 hz),hz⟩
  exact ⟨t',h1.antisymm (h2.trans h3)⟩

/-- **The red root inside O.** The central loops are the same. -/
theorem red_inner {r r' : P1832.Tour} (R : Room r) (R' : Room r') (hV : ∀ b, K13.IsRoot r.2.1 b (K13.rootCaller r.2.1 b)) (hV' : ∀ b, K13.IsRoot r'.2.1 b (K13.rootCaller r'.2.1 b))
    {n m : ℕ} (hm : K13.Met r'.2.1 m) (hT : P1896.Twin (K13.caller r.2.1 n) (K13.caller r'.2.1 m)) {O : Window} (hc : IsCompact (closure (points O)))
    (hO : S11.InternalCaller (K13.caller r.2.1 n) (points O))
    (hs : wallTrace (comparisonWalls (signs r)) ((baseOf r.2).roots 0) ⊆ pt '' closure (points O) →
      wallTrace (comparisonWalls (signs r)) ((baseOf r.2).roots 0) = wallTrace (comparisonWalls (signs r')) ((baseOf r'.2).roots 0))
    (h : n = red r.2) : m = red r'.2 := by
  obtain ⟨W,w1,w2⟩ := P2072.rooted R.good
  obtain ⟨X,x1,x2⟩ := P2072.rooted R'.good
  have vW : W.Valid := P202.valid_of (R.facts.fair.good.valid false) (P231.occurs_of R.facts.fair w1 w2)
  have vX : X.Valid := P202.valid_of (R'.facts.fair.good.valid false) (P231.occurs_of R'.facts.fair x1 x2)
  have tW : wallTrace (comparisonWalls (signs r)) ((baseOf r.2).roots 0) = W.loop.trace := by unfold wallTrace; rw [show comparisonWalls (signs r) ((baseOf r.2).roots 0) = some W from w1]
  have tX : wallTrace (comparisonWalls (signs r')) ((baseOf r'.2).roots 0) = X.loop.trace := by unfold wallTrace; rw [show comparisonWalls (signs r') ((baseOf r'.2).roots 0) = some X from x1]
  have hn : K13.IsRoot r.2.1 false n := h ▸ hV false
  obtain ⟨t,ht⟩ := root_side R w1 hn
  obtain ⟨tb,hb⟩ := root_side R' x1 (hV' true)
  obtain ⟨tr,hr⟩ := root_side R' x1 (hV' false)
  -- one loop
  have hin : closure (points (S10.sideWindow W t)) ⊆ points O := by
    have := hO; unfold S11.InternalCaller at this; rwa [ht] at this
  have hsub := P1896.side_inside vW (hc.of_isClosed_subset isClosed_closure (hin.trans subset_closure)) hin
  have hcl : IsClosed (pt '' closure (points O)) := (hc.image OnePoint.continuous_coe).isClosed
  have e := hs (by rw [tW]; exact (P209.sides vW t).clA.trans (closure_minimal (hsub.trans (image_mono subset_closure)) hcl))
  rw [tW, tX] at e
  obtain ⟨t',ht'⟩ := same_sides vW vX e t
  have hdom : (K13.caller r'.2.1 m).node.domain = S10.sideWindow X t' := by
    rw [← hT.node, ht]
    refine TopologicalSpace.Opens.ext ?_
    show points (S10.sideWindow W t) = points (S10.sideWindow X t')
    rw [P209.points_sideWindow vW, P209.points_sideWindow vX, ht']
  have hkm : (K13.caller r'.2.1 m).kind = 0 := hT.kind.symm.trans hn.2.1
  have one : ∀ {b : Bool} {s : Side}, (K13.caller r'.2.1 (K13.rootCaller r'.2.1 b)).node = P231.swp (signs r') X s [] → t' = s → m = K13.rootCaller r'.2.1 b := fun {b s} h1 h2 =>
    P1896.slot_unique (b := baseOf r'.2) (s := 0) R'.facts.fair (P2072.rooted R'.good) hm.1 (hV' b).1.1
      (hdom.trans (by rw [h2]; exact (congrArg (fun N : S10.HalfNode => N.domain) h1).symm)) (hkm.trans (hV' b).2.1.symm)
  have hne : tb ≠ tr := fun h => by
    have h1 := (hV' true).2.2.2.2 rfl
    rw [hb, h, ← hr] at h1
    exact absurd ((hV' false).2.2.2.1 h1) (by decide)
  have hc3 : t' = tb ∨ t' = tr := by cases t' <;> cases tb <;> cases tr <;> simp_all
  rcases hc3 with h1 | h1
  · -- the blue root has another mean
    exfalso
    have h2 := one hb h1
    have h3 := (hV' true).2.2.2.2 rfl
    rw [← h2, ← hT.node] at h3
    exact absurd (hn.2.2.2.1 h3) (by decide)
  · exact one hr h1

end CriticalFK.P2041
#print axioms CriticalFK.P2041.bits
