import CriticalFK.P227Records
import CriticalFK.P227IntervalOf

/-! P227: **U6.targetIntervals.** One finite list of interval records for all crossing callers. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped ENNReal Classical
namespace CriticalFK.P227
open S11

variable {K : Set ℂ} {U : Window} {d : DepthReader} {w : ComparisonSample} {Z : Wins K U} {m : ℕ} {A : Balls (closure (points Z.V')) U Z.δ m} {O : Fin m → Window}
  {L : List DirectedPortion} {s n s' n' : ℕ}

/-- The interval clause for anchors whose end is in the caller. -/
theorem anchor_intervals' (h44 : S04.L4_4_limit) (h65 : S10.L6_5_crosscuts) {p q : Sph} {P : Measure ComparisonBase}
    (hP : ComparisonLaw d K U p q P) {Q : Measure ComparisonSample} (hQ : FreshEndpointCoupling P Q) :
    ∀ᵐ w ∂Q, ∀ s n, Present d w.1 s n → ∀ a : DirectedPortion, a.finish ∈ callerRegion w s n →
      (∃ j, UsesAnchor (fanPortion d w s n (targetPoint w s n j)) a) →
      ∃ I, anchorInterval d w s n a = some I ∧ AnchorIntervalSpec d w s n a I := by
  refine ae_all_iff.2 fun s => ae_all_iff.2 fun n => ?_
  filter_upwards [ae_base hQ hP.2.2.2.1, sampled_dense h44 hP hQ s n, sampled_fan h44 h65 hP hQ s n,
    sampled h44 fresh_nearMiss hP hQ s n, sampled_extra h44 (fresh_fan h65) hP hQ s n]
    with w h1 h2 h3 h4 h5 hp a ha hu
  obtain ⟨hc, hd⟩ := h2 hp
  have h0 := (hd.1.2.2 0).1
  have hex := anchor_spec (h1.2.2 s n hp) hc hd (h3 hp h0) (h4 hp h0) (h5 hp) ha hu
  exact ⟨hex.choose, dite_eq_left hex, hex.choose_spec⟩

def Ivs (d : DepthReader) (w : ComparisonSample) : Prop := ∀ s n, Present d w.1 s n → ∀ a : DirectedPortion, a.finish ∈ callerRegion w s n →
  (∃ j, UsesAnchor (fanPortion d w s n (targetPoint w s n j)) a) → ∃ I, anchorInterval d w s n a = some I ∧ AnchorIntervalSpec d w s n a I

theorem used_finish (N : Marks d w Z A L) (hp : Present d w.1 s n) {a : Curve} (ha : a ∈ L)
    (h : ∃ j, UsesAnchor (fanPortion d w s n (targetPoint w s n j)) a) : a.finish ∈ callerRegion w s n := by
  obtain ⟨j, u, v, h0, h1, h2, e⟩ := h
  refine N.fin s n hp a ha j ?_
  have hS := N.ok s n hp
  have e1 : (slotFan ∅ d w s n).P (targetPoint w s n j) = fanPortion d w s n (targetPoint w s n j) := slot_path hS (slot_test hS j)
  rw [e1, ← e, N31_6.finish_part]
  exact mem_image_of_mem _ ⟨h0.trans h1.le, h2⟩

theorem ivs_all (hI : Ivs d w) (N : Marks d w Z A L) (hp : Present d w.1 s n) {a : Curve} (ha : a ∈ L)
    (h : ∃ j, UsesAnchor (fanPortion d w s n (targetPoint w s n j)) a) : ∃ I, anchorInterval d w s n a = some I ∧ AnchorIntervalSpec d w s n a I :=
  hI s n hp a (used_finish N hp ha h) h

theorem same_ends (H : World d w Z A O) (N : Marks d w Z A L) (hI : Ivs d w) (hp : Present d w.1 s n) (hb : A.Big (slotCaller d w.1 s n)) (hp' : Present d w.1 s' n')
    (hb' : A.Big (slotCaller d w.1 s' n')) (h : cls d w Z A O L (s, n) = cls d w Z A O L (s', n')) :
    (jointIntervalRecord d w s n (pt '' K) Z.V U L []).endpoints = (jointIntervalRecord d w s' n' (pt '' K) Z.V U L []).endpoints := by
  have hf := cls_full h
  have h4 : kap4 _ _ _ L (onSphere Z.V') = kap4 _ _ _ L (onSphere Z.V') := congrArg (fun c => c.1.2.2) hf
  have h5 : kap5 _ _ L Z.V = kap5 _ _ L Z.V := congrArg (fun c => c.2.2) hf
  have ex : ∀ {s n}, Present d w.1 s n → ∀ a ∈ L, Used (slotFan (Mk L) d w s n) (tests w s n) a → ∃ I, AnchorIntervalSpec d w s n a I := fun hp a ha hu => by
    obtain ⟨I, -, hh⟩ := ivs_all hI N hp ha ((slot_used (N.ok _ _ hp) a).1 hu); exact ⟨I, hh⟩
  funext j
  rw [read_ends (N.ok s n hp) (N.one hp hb) (ex hp), read_ends (N.ok s' n' hp') (N.one hp' hb') (ex hp'), h4, h5]

abbrev jr (d : DepthReader) (w : ComparisonSample) (Z : Wins K U) (L : List DirectedPortion) (x : ℕ × ℕ) : JointIntervalRecord Sph := jointIntervalRecord d w x.1 x.2 (pt '' K) Z.V U L []

/-- The record of a class. -/
def recOf (d : DepthReader) (w : ComparisonSample) (Z : Wins K U) {m : ℕ} (A : Balls (closure (points Z.V')) U Z.δ m) (O : Fin m → Window) (L : List DirectedPortion)
    (c : (Pic m × Prop) × Full L) : JointIntervalRecord Sph :=
  let r := if h : (ofCls d w Z A O L c).Nonempty then h.choose else (0, 0)
  { endpoints := (jr d w Z L r).endpoints
    toAnchor := (jr d w Z L r).toAnchor
    anchorOrder := fun y => if h : ∃ x ∈ ofCls d w Z A O L c, y ∈ (slotFan (Mk L) d w x.1 x.2).Y then (jr d w Z L h.choose).anchorOrder y else [] }

theorem rec_same {c : (Pic m × Prop) × Full L} (H : World d w Z A O) (N : Marks d w Z A L) (hI : Ivs d w) {x : ℕ × ℕ} (hx : x ∈ ofCls d w Z A O L c) :
    SameIntervalRecord w x.1 x.2 Z.V (jr d w Z L x) (recOf d w Z A O L c) := by
  have hne : (ofCls d w Z A O L c).Nonempty := ⟨_, hx⟩
  have hr := hne.choose_spec
  have hcl : cls d w Z A O L x = cls d w Z A O L hne.choose := hx.2.trans hr.2.symm
  have ho : ∀ y ∈ (slotFan (Mk L) d w x.1 x.2).Y, (jr d w Z L x).anchorOrder y = (recOf d w Z A O L c).anchorOrder y := fun y hy => by
    have h : ∃ x ∈ ofCls d w Z A O L c, y ∈ (slotFan (Mk L) d w x.1 x.2).Y := ⟨x, hx, hy⟩
    have e : (recOf d w Z A O L c).anchorOrder y = (jr d w Z L h.choose).anchorOrder y := dite_eq_left h
    rw [e]
    have hc := h.choose_spec
    exact order_of H N hx.1.1 hx.1.2 hc.1.1.1 hc.1.1.2 (hx.2.trans hc.1.2.symm) hy hc.2
  have Nk := N.ok x.1 x.2 hx.1.1
  refine ⟨?_, ?_, fun j => ho _ (slot_test Nk j), ?_⟩
  · have e : (recOf d w Z A O L c).endpoints = (jr d w Z L hne.choose).endpoints := by unfold recOf; rw [dite_eq_left hne]
    rw [e]; exact same_ends H N hI hx.1.1 hx.1.2 hr.1.1 hr.1.2 hcl
  · have e : (recOf d w Z A O L c).toAnchor = (jr d w Z L hne.choose).toAnchor := by unfold recOf; rw [dite_eq_left hne]
    rw [e]
    funext j
    exact congrFun (congrFun (prefix_of H N hx.1.1 hx.1.2 hr.1.1 hr.1.2 hcl U) j) j
  · filter_upwards [ae_restrict_of_ae (own Nk)] with y hy using ho y hy

/-- The assumptions of the task are named statements. -/
theorem U6_targetIntervals_inp (I : Inp) : CriticalFK.S11.U6_targetIntervals := by
  intro d hd K U p q P hP
  have := hP.1
  obtain ⟨Z⟩ := exists_wins hP.2.1.1 hP.2.1.2.1
  obtain ⟨m, ⟨A⟩⟩ := exists_balls Z.comp Z.c4 Z.pos
  obtain ⟨Q, hQp, hQ, hc⟩ := exists_coupling I hP Z.le'
  refine ⟨Z.V, Z.k0, Z.c0.trans (Z.s1.trans (Z.s2.trans (Z.s3.trans Z.s4))), Q, hQp, hQ, ?_⟩
  filter_upwards [world_ae I hd hP Z A hQ hc, anchor_intervals' I.li I.cr hP hQ] with w h1 hI
  obtain ⟨O, H⟩ := h1
  obtain ⟨L, N⟩ := H.marks
  refine ⟨locally_coupled H, Z.V₁, margin, L, fun _ _ => [], ((cls_finite H N).toFinset.toList.map (recOf d w Z A O L)), anchors_complete H N, ?_, ?_, ?_⟩
  · intro s n h
    exact ⟨_, List.mem_map.2 ⟨_, Finset.mem_toList.2 ((cls_finite H N).mem_toFinset.2 ⟨(s, n), ⟨h.1, crossing_big h⟩, rfl⟩), rfl⟩,
      rec_same (x := (s, n)) H N hI ⟨⟨h.1, crossing_big h⟩, rfl⟩⟩
  · intro s n a hp ha hu
    exact ivs_all hI N hp ha hu
  · intro s n j h t u hpas
    have Nk := N.ok s n h.1
    rw [← slot_path Nk (slot_test Nk j)] at hpas ⊢
    exact passage_marker (cross_every H N h.1 (slot_test Nk j)).2 (Z.hK.image OnePoint.continuous_coe).isClosed.frontier_subset (frontier_out Z.V) hpas

end CriticalFK.P227
#print axioms CriticalFK.P227.U6_targetIntervals_inp
