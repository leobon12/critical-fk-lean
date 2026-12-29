import CriticalFK.P2252Limits
import CriticalFK.P2220

/-! P2252, part 2: **the outer side of a ring.** The step which cuts off the child is unique (`step_only`); its panels are a `RingRun` (`birth_run`); the slot number x of the caller on the ring lies over the outer base x or x + 1
(`P2220.ring_slot`), so the slots near r are near the point r / L of the ring (`near_outer`), and every number below L has a slot (`fill_outer`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2252
open I01 S03 S08 P598 P1867 P2067 P2137 P1645 P2114 P2185 P2232
open P2036 (nd)
open P1153 (path)
open P1798 (sg)
open P2178 (trace SlotAt)
open P2179 (OuterAt)

/-- **Two steps of one caller cut off different disks.** -/
theorem step_only {x : PalmSample} {a : S12.Address} {c : FanCaller (ST1.representative x.2.1.1.1)} {e e' : PeelEvent (ST1.representative x.2.1.1.1)} {I I' : ℕ} (hc : finiteCaller x a = some c)
    (h : (requestTrace x a)[I]? = some e) (h' : (requestTrace x a)[I']? = some e') (hd : detachedCaller x.2.1 c e = detachedCaller x.2.1 c e') (hp : 0 < e.child.filling.1) : I = I' := by
  have hd' : e.child = e'.child := by
    have := congrArg FanCaller.disk hd
    rwa [P505.detachedCaller_disk, P505.detachedCaller_disk] at this
  have key : (callerTrace x.2.1 c).Pairwise fun a b => Disjoint (P913.rg a.child) (P913.rg b.child) := by
    cases ht : c.target x.2.1 with
    | none => simp [callerTrace, ht]
    | some t => simp only [callerTrace, ht, routeTrace]; exact (P913.trace_split _ _).1
  rw [P1480.trace_eq hc] at h h'
  obtain ⟨l, rfl⟩ := List.getElem?_eq_some_iff.1 h
  obtain ⟨l', rfl⟩ := List.getElem?_eq_some_iff.1 h'
  have hk := List.pairwise_iff_getElem.1 key
  have ne : (P913.rg ((callerTrace x.2.1 c)[I]).child).Nonempty := ⟨_, P656.slotDart _ hp 0, rfl⟩
  rcases lt_trichotomy I I' with g | g | g
  · have := hk I I' l l' g
    rw [← hd', disjoint_self] at this
    exact absurd this ne.ne_empty
  · exact g
  · have := hk I' I l' l g
    rw [← hd', disjoint_self] at this
    exact absurd this ne.ne_empty

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {ω : Ω} {D : K13.Data} {V : S12.Address → K13.Visit}

/-- One size of the step I j of b, which cuts off the positive child n on the side s. -/
def Step (x : RawSurfaceData Ω) (ω : Ω) (b : S12.Address) (n : ℕ) (s : F14.Side) (I : ℕ → ℕ) (j : ℕ) : Prop :=
  ∃ c z e runs, finiteCaller (x.primary.finite j ω) b = some c ∧ requestState (x.primary.finite j ω) b (I j) = some z ∧ (requestTrace (x.primary.finite j ω) b)[I j]? = some e ∧ e.step = .face s runs ∧
    finiteCaller (x.primary.finite j ω) (kid b n) = some (detachedCaller (x.primary.finite j ω).2.1 c e) ∧ ringAt x ω b I j = facePanel (x.primary.finite j ω).2.1 z e ∧ (ringAt x ω b I j).outer = runs.length ∧
    0 < e.child.filling.1 ∧ IsPeelEvent (x.primary.finite j ω).2.1 z e ∧ P872.Exact z.disk

/-- **The ring of a birth.** (The proof is part of the one of `P2232.whole_sits`.) -/
theorem birth_run (S : P1860.Fit x ω) (S' : Seen x.primary ω) (T : Toured (surfaceInput x ω) D V) {b : S12.Address} {n : ℕ} {s : F14.Side} {τ : ℝ≥0} {L : ℝ} (h : Kid (surfaceInput x ω) b n s τ true L) :
    ∃ I : ℕ → ℕ, RingRun x.primary ω (kid b n) (turned (surfaceInput x ω) (kid b n)) L (ringAt x ω b I) ∧ ∀ᶠ j in atTop, Step x ω b n s I j := by
  have F := P2036.facts_of S
  have hs := side_bit (P2066.facts_of S) h
  obtain ⟨hB, q, q1, q2, q3⟩ := id h
  have hL : 0 < L := (alive_of hB.choose_spec.choose_spec.1 h).2.2
  have ek : kid b n = P873.child b n := P1860.kid_child b n
  obtain ⟨⟨I, -, hk⟩, -⟩ := step_of_born S (ready S T) hB
  obtain ⟨⟨Fl, F1, F2⟩, eL⟩ := rim_length S q1
  rw [q3] at F1 eL
  obtain ⟨w, hw, hbit⟩ := S'.bits (kid b n)
  have hw' : w = nd (surfaceInput x ω) (P873.child b n) := by
    have := F.node (P873.child b n)
    rw [ek] at hw
    exact Sum.inr.inj (hw.symm.trans this)
  have hqw : q = w := by
    have : nodeAt (surfaceInput x ω) (kid b n) = some w := by unfold nodeAt; rw [show (surfaceInput x ω).1 (kid b n) = .inr w from hw]
    exact Option.some.inj (q1.symm.trans this)
  have hP := S'.typ.base.scale
  have key : ∀ᶠ j in atTop, Step x ω b n s I j := by
    filter_upwards [hk, hbit, F1.eventually_const_lt hL] with j ⟨e, a, e1, e2, e3⟩ ⟨a', c1, c2, c3⟩ hl
    obtain ⟨z, z1, z2, z3, -⟩ := P1479.state_before e2 e1
    rw [← ek] at e3
    cases e3.symm.trans c1
    rw [← hqw, q2] at c2
    cases hst : e.step with
    | bridge s' k =>
      exfalso
      unfold detachedCaller at c2
      rw [hst] at c2
      dsimp only at c2
      split_ifs at c2; all_goals cases c2
    | face s' runs =>
      have hdet : detachedCaller (x.primary.finite j ω).2.1 a e = freshCaller (x.primary.finite j ω).2.1 e.child true := by simp [detachedCaller, hst]
      have e4 := e3
      rw [hdet] at e4 c3
      have hpos : 0 < e.child.filling.1 := by
        refine Nat.pos_of_ne_zero fun h => ?_
        rw [F2 j _ e4, show (freshCaller (x.primary.finite j ω).2.1 e.child true).disk.filling.1 = e.child.filling.1 from rfl, h, Nat.cast_zero, zero_div] at hl
        exact lt_irrefl _ hl
      have hR : ringAt x ω b I j = facePanel (x.primary.finite j ω).2.1 z e := by unfold ringAt; rw [z1, e1]
      have hss : s' = s := by
        change (true && physicalDirection (x.primary.finite j ω).2.1 e.child.outerFlag) = _ at c3
        rw [Bool.true_and] at c3
        rw [P1480.face_side z3 z2 hst hpos, hs, ← hw', c3]
      subst hss
      exact ⟨a, z, e, runs, e2, z1, e1, hst, e3, hR, by rw [hR]; exact P1481.panel_outer z2 hst, hpos, z2, z3⟩
  have ht : turned (surfaceInput x ω) (kid b n) = leftBit (x.primary.limit ω).tree (kid b n) := by
    unfold P2067.turned
    rw [ite_eq_right (by rw [ek]; exact (P1696.child_ne b n).1)]; rfl
  have det : ∀ {j : ℕ} {c e s runs}, e.step = .face s runs → detachedCaller (x.primary.finite j ω).2.1 c e = freshCaller (x.primary.finite j ω).2.1 e.child true := fun h => by simp [detachedCaller, h]
  have hR : Tendsto (fun j => ((ringAt x ω b I j).outer : ℝ) / x.primary.scale j) atTop (𝓝 L) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [key, S'.typ.base.ring b (ε / 2) (half_pos hε), hP.eventually_gt_atTop 0, Metric.tendsto_nhds.1 F1 (ε / 2) (half_pos hε)] with j ⟨c, z, e, runs, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ j2 j3 j4
    have k := j2 e (List.mem_of_getElem? a2) _ runs a3
    rw [(P1172.event_face a8 a3).2.1] at k
    rw [det a3] at a4
    rw [F2 j _ a4, show (freshCaller (x.primary.finite j ω).2.1 e.child true).disk.filling.1 = e.child.filling.1 from rfl, Real.dist_eq] at j4
    have k' : |(runs.length : ℝ) / x.primary.scale j - e.child.filling.1 / x.primary.scale j| < ε / 2 := by
      rw [← sub_div, abs_div, abs_of_pos j3, div_lt_iff₀ j3]; exact k
    rw [a6, Real.dist_eq]
    rw [abs_lt] at k' j4 ⊢
    constructor <;> linarith [k'.1, k'.2, j4.1, j4.2]
  have run := S'.face_run (A := b) hL hR (key.mono fun j ⟨c, z, e, runs, a0, a1, a2, a3, a4, a5, a6, a7, _⟩ => ⟨I j, z, e, s, runs, a1, a2, a3, by rw [a4, det a3], a5, a6, a7⟩)
  rw [← ht] at run
  exact ⟨I, run, key⟩

/-- `OuterAt` at a late stage speaks of the step I j. -/
theorem outer_step {b : S12.Address} {n : ℕ} {s : F14.Side} {I : ℕ → ℕ} {j : ℕ} (h : Step x ω b n s I j) {m ℓ : ℕ} (hO : OuterAt x ω j b n m ℓ) :
    ∃ o < (ringAt x ω b I j).outer, m ≤ o ∧ o ≤ m + 1 ∧ P1312.Lies _ ((ringAt x ω b I j).slice o (o + 1)) ℓ := by
  obtain ⟨c, z, e, runs, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h
  obtain ⟨c', e', I', k, runs', b0, b1, b2, b3, b4, b5, z', b6, b7⟩ := hO
  cases a0.symm.trans b0
  obtain rfl := step_only a0 a2 b1 (Option.some.inj (a4.symm.trans b2)) a7
  cases a2.symm.trans b1
  cases b6.symm.trans (P1798.state_next a2)
  have hl := P2220.face_len a8 (i := k) b3
  have h1 : m ≤ (e.after.frame.sideList (sg k)).length := by omega
  have h2 := P2217.label_back _ _ b4 h1 b7
  obtain ⟨o, o1, o2, o3, o4⟩ := P2220.ring_slot a9 a8 (i := k) b3 (H := (e.after.frame.sideList (sg k)).length - m) (by omega) h2
  have hr : runs' = runs := by rw [a3] at b3; injection b3 with _ h; exact h.symm
  rw [a5]
  refine ⟨o, by rw [← a5, a6, ← hr]; exact o1, by omega, by omega, o4⟩

/-- **The outer slots near r are near the point r / L of the ring.** -/
theorem near_outer (S : P1860.Fit x ω) (T : Toured (surfaceInput x ω) D V) {b : S12.Address} {n : ℕ} {s : F14.Side} {L : ℝ} {I : ℕ → ℕ}
    (H : RingRun x.primary ω (kid b n) (turned (surfaceInput x ω) (kid b n)) L (ringAt x ω b I)) (hI : ∀ᶠ j in atTop, Step x ω b n s I j) (hφ : Continuous (ringPath (surfaceInput x ω) D V (kid b n))) (r : ℝ) :
    Near x ω (fun j m ℓ => OuterAt x ω j b n m ℓ) r (ringPath (surfaceInput x ω) D V (kid b n) (r / L)) := by
  intro ε hε
  obtain ⟨δ, hδ, h1⟩ := run_close S T H hφ (r / L) hε
  have hL := H.pos
  have hq : Tendsto (fun j => (r : ℝ) / (((ringAt x ω b I j).outer : ℝ) / x.primary.scale j)) atTop (𝓝 (r / L)) := tendsto_const_nhds.div H.outer hL.ne'
  refine ⟨δ * L / 8, by positivity, ?_⟩
  filter_upwards [h1, hI, Metric.tendsto_nhds.1 hq (δ / 4) (by positivity), H.outer.eventually_const_lt (half_lt_self hL), H.scale.eventually_gt_atTop 0, H.scale.eventually_gt_atTop (8 / (δ * L))]
    with j j1 j2 j3 j4 hP j6 m ℓ hO hm p hp
  obtain ⟨o, o1, o2, o3, o4⟩ := outer_step j2 hO
  obtain ⟨p', hp', rfl⟩ := hp
  obtain ⟨t, t1, t2⟩ := mem_iUnion₂.1 hp'
  refine j1 o o1 ?_ ℓ o4 t t1 p' t2
  rw [Real.dist_eq] at j3
  set P := x.primary.scale j
  set Q := ((ringAt x ω b I j).outer : ℝ) / P with hQ
  have hQ0 : 0 < Q := by linarith
  have e1 : (o : ℝ) / (ringAt x ω b I j).outer = (o : ℝ) / P / Q := by rw [hQ, div_div_div_cancel_right₀ hP.ne']
  have o2' : (m : ℝ) ≤ o := by exact_mod_cast o2
  have o3' : (o : ℝ) ≤ m + 1 := by exact_mod_cast o3
  have e2 : |(o : ℝ) / P - r| < δ * L / 4 := by
    rw [div_lt_iff₀ (by positivity)] at j6
    have k1 : 1 / P < δ * L / 8 := by rw [div_lt_iff₀ hP]; linarith
    have k2 : (m : ℝ) / P ≤ o / P := div_le_div_of_nonneg_right o2' hP.le
    have k3 : (o : ℝ) / P ≤ m / P + 1 / P := by rw [← add_div]; exact div_le_div_of_nonneg_right o3' hP.le
    rw [abs_lt] at hm ⊢
    constructor <;> linarith [hm.1, hm.2]
  have e3 : |(o : ℝ) / P / Q - r / Q| < δ / 2 := by
    rw [← sub_div, abs_div, abs_of_pos hQ0, div_lt_iff₀ hQ0]
    have := mul_lt_mul_of_pos_left j4 hδ
    linarith
  rw [e1]
  rw [abs_lt] at e3 j3 ⊢
  constructor <;> linarith [e3.1, e3.2, j3.1, j3.2]

/-- Every number below the length of the ring has an outer slot. -/
theorem fill_outer {b : S12.Address} {n : ℕ} {s : F14.Side} {L : ℝ} {I : ℕ → ℕ} {k : Fin 2} (hk : s = sg k)
    (H : RingRun x.primary ω (kid b n) (turned (surfaceInput x ω) (kid b n)) L (ringAt x ω b I)) (hI : ∀ᶠ j in atTop, Step x ω b n s I j) {u w : ℝ} (hu : 0 < u) (hw : w < L) :
    Filled x ω (fun j m ℓ => OuterAt x ω j b n m ℓ) u w := by
  subst hk
  filter_upwards [hI, H.outer.eventually_const_lt (show (w + L) / 2 < L by linarith), H.scale.eventually_gt_atTop 0, H.scale.eventually_gt_atTop (2 / (L - w))] with j ⟨c, z, e, runs, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ j1 hP j2 m m1 m2
  rw [a6, lt_div_iff₀ hP] at j1
  rw [div_lt_iff₀ (by linarith)] at j2
  have h0 : 0 < m := by exact_mod_cast (mul_pos hu hP).trans_le m1
  have h1 : m + 1 < runs.length := by
    have : (m : ℝ) + 1 < runs.length := by linarith
    exact_mod_cast this
  have hl := P2220.face_len a8 (i := k) a3
  have hlt : (e.after.frame.sideList (sg k)).length - m < (e.after.frame.sideList (sg k)).length := by omega
  have h2 := List.getElem?_eq_getElem hlt
  exact ⟨_, ⟨c, e, I j, k, runs, a0, a2, a4, a3, h0, h1, e.after, P1798.state_next a2, P2217.label_at _ _ h0 (by omega) h2⟩, (P2220.edg_some a8.2.1 (P2220.side_slots h2)).image _⟩

end CriticalFK.P2252
