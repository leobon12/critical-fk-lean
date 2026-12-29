import CriticalFK.P2185Plan
import CriticalFK.P1649Child
import CriticalFK.P1644Steps

/-! P2235: **`P2185.Gap7`**: the rim of a bridge child is a piece of the side. The side s of the parent has a_j slots before the step and b_j after it, a_j/scale → S(τ-), b_j/scale → S(τ). As it becomes shorter by more than 2, the step is a bridge on the side s
(no sign is needed), it cuts off k = a_j - b_j - 2 slots, and the place i of the rim of the child is the slot of height a_j - 1 - i (left) or b_j + 2 + i (right). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2235
open I01 S08 P598 P2067 P1645 P2114 P2185 P1374
open P1153 (path G T T_atTop)
open P2036 (nd)

/-- The sides of a state are the side lengths of the caller. -/
theorem state_len {x : PalmSample} {a : S12.Address} {i : ℕ} {z} (h : requestState x a i = some z) (s : F14.Side) :
    (z.frame.sideList s).length = P1311.sd (P1311.fs x a i) (ix s) := by
  have e : z.frame.lengths = P1311.fs x a i := by
    unfold requestState at h
    obtain ⟨c, hc, h'⟩ := Option.bind_eq_some_iff.mp h
    clear h
    rw [P1311.fs_some hc]
    unfold P661.callerSides
    split_ifs at h' with h0
    · subst h0
      obtain rfl := Option.some.inj h'
      simp [S48.callerSplit]
    · obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h'
      obtain ⟨i, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
      rw [Nat.add_sub_cancel] at he
      have hlt := (List.getElem?_eq_some_iff.mp he).1
      simp only [List.length_cons, List.length_map, Nat.add_sub_cancel]
      rw [min_eq_left (by omega), List.getElem?_cons_succ, List.getElem?_map, he]
      rfl
  rw [← e]
  cases s <;> rfl

theorem detached_disk {k : ℕ} (x : FiniteSample k) (c : FanCaller (ST1.representative x.1.1)) (e : PeelEvent (ST1.representative x.1.1)) : (detachedCaller x c e).disk = e.child := by
  unfold detachedCaller
  cases e.step with
  | face => rfl
  | bridge => dsimp only; split_ifs <;> rfl

/-- **A step which makes the side s shorter by more than 2** is a bridge on s; the rim of the child in heights of s. -/
theorem rim_get {x : PalmSample} {z : PeelState (ST1.representative x.2.1.1.1)} {e : PeelEvent (ST1.representative x.2.1.1.1)} (hv : IsPeelEvent x.2.1 z e) {s : F14.Side}
    (h : (e.after.frame.sideList s).length + 2 < (z.frame.sideList s).length) {i v : ℕ} (hi : e.child.boundary[i]? = some v) :
    ∃ g : ℕ, (z.frame.sideList s)[g]? = some v ∧ (s = .left → g + 1 + i = (z.frame.sideList s).length) ∧ (s = .right → g = (e.after.frame.sideList s).length + 2 + i) := by
  obtain ⟨k, hs⟩ : ∃ k, e.step = .bridge s k := by
    cases hs : e.step with
    | bridge σ k =>
      by_cases hσ : s = σ
      · exact ⟨k, by rw [hσ]⟩
      · have := (P1649.bridge_frame hv hs).2.2.1 s hσ
        rw [this] at h; omega
    | face σ runs =>
      exfalso
      have hl : lengthStep z.frame.lengths e.step = some e.after.frame.lengths := hv.2.2.2.1
      rw [hs] at hl
      simp only [lengthStep] at hl
      split_ifs at hl with h1
      have hl := Option.some.inj hl
      have hL := congrArg SideLengths.left hl
      have hR := congrArg SideLengths.right hl
      cases s <;> cases σ <;> simp [SideLengths.set, SideLengths.get, SlotFrame.lengths, SlotFrame.sideList] at h h1 hL hR <;> omega
  obtain ⟨h1, h2, -⟩ := P1649.bridge_frame hv hs
  have hb := P799.bridgeBoundaries_of _ x.2.1 z e hv s k hs
  rw [hb, P1649.bridgeList_get _ (by omega)] at hi
  split_ifs at hi with h3 h4
  · exact ⟨_, hi, fun _ => by omega, fun h5 => by rw [h4] at h5; cases h5⟩
  · exact ⟨_, hi, fun h5 => absurd h5 h4, fun _ => by omega⟩

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {ω : Ω}

/-- **The step of a birth** (`P2137.step_of_born` without an exploration). -/
theorem step_of (S : P1860.Fit x ω) {a : S12.Address} {n : ℕ} {k : Fin 2} {τ : ℝ≥0} (h : BornAt (surfaceInput x ω) a n k τ) :
    ∃ I : ℕ → ℕ, At x.primary ω a (nd (surfaceInput x ω) a) I τ ∧ ∀ᶠ j in atTop, ∃ e c, (requestTrace (x.primary.finite j ω) a)[I j]? = some e ∧
      finiteCaller (x.primary.finite j ω) a = some c ∧ finiteCaller (x.primary.finite j ω) (P873.child a n) = some (detachedCaller (x.primary.finite j ω).2.1 c e) := by
  have F := P2066.facts_of S
  have H := S.sam.fine
  have hv := F.tree.node a
  obtain ⟨h0, h1⟩ := F.jump_of h
  obtain ⟨I, m, hI, hm⟩ := P1374.jump_kid H.base hv (P2066.top_life (F.tree.top a) (F.tree.last a τ h0)) h0
  obtain rfl : m = n := (P1860.kids_anti H S.apart a).injective ((P1848.kid_perim H hv hI hm).symm.trans h1.symm)
  exact ⟨I, hI, hm⟩

/-- **`Births` on one good sample.** -/
theorem births (S : P1860.Fit x ω) : Births x ω := by
  intro b p n s τ L H q hp hn hH h1 h2 ε hε
  have F := P2066.facts_of S
  have g := S.sam.fine.base
  cases (F.node_at b).symm.trans hp
  have hv := F.tree.node b
  have h0 := (F.jump_of hn.1).1
  have hl := F.tree.last b τ h0
  obtain ⟨I, hI, hk⟩ := step_of S hn.1
  obtain ⟨δ, hδ, hδ'⟩ := hH I hI ε hε
  have t1 := P1374.at_tendsto g hv hI
  have t2 : Tendsto (fun j => ((I j + 1 : ℕ) : ℝ) / T x.primary j) atTop (𝓝 τ) := by
    have h3 := t1.add ((tendsto_const_nhds (x := (1:ℝ))).div_atTop (T_atTop g.scale))
    rw [add_zero] at h3
    exact h3.congr fun j => by push_cast; rw [add_div]
  have lA := P1644.lim_before g hv hl h0 hI le_rfl t1 (.of_forall fun _ => le_rfl) (ix s)
  have lB := P1644.lim_after g hv hl h0 hI le_rfl t2 (.of_forall fun j => Nat.lt_succ_self _) (ix s)
  have eA : Function.leftLim (P1644.sw (nd (surfaceInput x ω) b) (ix s)) τ = valAt (path (nd (surfaceInput x ω) b)) s (τ,false) := by
    simp only [valAt, Bool.false_eq_true, ite_false]; rfl
  have eB : P1644.sw (nd (surfaceInput x ω) b) (ix s) τ = sideVal (path (nd (surfaceInput x ω) b)) s τ := rfl
  rw [eA] at lA
  rw [eB] at lB
  set A := valAt (path (nd (surfaceInput x ω) b)) s (τ,false)
  set B := sideVal (path (nd (surfaceInput x ω) b)) s τ
  have l2 : Tendsto (fun j => 2 / x.primary.scale j) atTop (𝓝 0) := tendsto_const_nhds.div_atTop g.scale
  have hAB : 0 < A - B := by linarith
  refine ⟨δ / 2, half_pos hδ, ?_⟩
  filter_upwards [hδ', hk, Metric.tendsto_nhds.1 lA (min (δ / 8) ((A - B) / 8)) (by positivity), Metric.tendsto_nhds.1 lB (min (δ / 8) ((A - B) / 8)) (by positivity),
    l2.eventually_lt_const (show 0 < min (δ / 8) ((A - B) / 8) by positivity), g.scale.eventually_gt_atTop 0] with j a1 ⟨e, c, e1, e2, e3⟩ a2 a3 a4 hP d hd i v hi hr
  obtain ⟨z, z1, z2, -, z3⟩ := P1479.state_before e2 e1
  rw [show P598.kid b n = P873.child b n from P1860.kid_child b n, e3] at hd
  cases Option.some.inj hd
  rw [detached_disk] at hi
  rw [Real.dist_eq, P1644.len, ← state_len z1 s] at a2
  rw [Real.dist_eq, P1644.len, ← state_len z3 s] at a3
  obtain ⟨a5, a6⟩ := lt_min_iff.1 a2
  obtain ⟨b5, b6⟩ := lt_min_iff.1 a3
  obtain ⟨c5, c6⟩ := lt_min_iff.1 a4
  rw [abs_lt] at a5 a6 b5 b6 hr
  have hlt : (e.after.frame.sideList s).length + 2 < (z.frame.sideList s).length := by
    have : (((e.after.frame.sideList s).length : ℝ) + 2) / x.primary.scale j < (z.frame.sideList s).length / x.primary.scale j := by
      rw [add_div]; linarith [a6.1, b6.2]
    exact_mod_cast (div_lt_div_iff_of_pos_right hP).1 this
  obtain ⟨g', g1, g2, g3⟩ := rim_get z2 hlt hi
  refine a1 z z1 g' v g1 ?_
  have hP' : 0 < 1 / x.primary.scale j := by positivity
  have e2 : 2 / x.primary.scale j = 2 * (1 / x.primary.scale j) := by ring
  rw [e2] at c5
  cases s with
  | left =>
    have q : (g' : ℝ) + 1 + i = (z.frame.sideList .left).length := by exact_mod_cast g2 rfl
    have q' : (g' : ℝ) / x.primary.scale j = (z.frame.sideList .left).length / x.primary.scale j - 1 / x.primary.scale j - i / x.primary.scale j := by rw [← q]; ring
    rw [q', abs_lt]
    simp only [onKid] at hr
    constructor <;> linarith [hr.1, hr.2, a5.1, a5.2]
  | right =>
    have q : (g' : ℝ) = (e.after.frame.sideList .right).length + 2 + i := by exact_mod_cast g3 rfl
    have q' : (g' : ℝ) / x.primary.scale j = (e.after.frame.sideList .right).length / x.primary.scale j + 2 * (1 / x.primary.scale j) + i / x.primary.scale j := by rw [q]; ring
    rw [q', abs_lt]
    simp only [onKid] at hr
    constructor <;> linarith [hr.1, hr.2, b5.1, b5.2]

/-- **`P2185.Gap7`.** -/
theorem Gap7_of (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) : CriticalFK.P2185.Gap7 := by
  intro κ Ω _ x hx _
  filter_upwards [P1860.fit_ae hT hF hx] with ω h
  exact births h.1

end CriticalFK.P2235
#print axioms CriticalFK.P2235.Gap7_of
#check (CriticalFK.P2235.Gap7_of : CriticalFK.S48.TreeExists → CriticalFK.S48.FanTheorem → CriticalFK.P2185.Gap7)
