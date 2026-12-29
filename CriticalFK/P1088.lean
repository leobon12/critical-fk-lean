import CriticalFK.P1088Nest
import CriticalFK.P1015Plan
import CriticalFK.P208Geometry
import CriticalFK.P38HeightTree
import IGBlueprint.Lib.N4_1CorrH
import IGBlueprint.Lib.N25_2Plane

/-! Marks of a shared portion. Near a common boundary point the first
children of both systems are common walls; their outer means are the means of
the two parents. Hence the side means agree on every common side piece.
Boundary coverage is not needed, and no two charts are compared on an arc. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open IGBlueprint hiding Wall
open scoped Classical ENNReal
namespace CriticalFK.P1088
open S10 P801 P202

/-- Side means move by the common shift when the boundary lies in the region
where the two real fields differ by that constant. -/
theorem mean_shift {O : Window} {h k : PlaneField} {d : ℝ}
    (hk : restrictField O k = P38.fieldHeightEquiv O d (restrictField O h))
    {W V : Wall} (hW : W.Valid) (hO : W.loop.trace ⊆ onSphere O)
    (hh : IsActualLevel h W (actualLevel h W)) (hv : IsActualLevel k V (actualLevel k V))
    {s t : Side} (he : W.side s = V.side t) :
    realSideMean h W s + d = realSideMean k V t := by
  have hc : sideChart W s = sideChart V t := by simp only [sideChart, he]
  have hf := (P205.sideChart_spec hW s).1
  have hN : restrictField O (k - shift h d) = 0 := by
    rw [Lib.N4_1.restrictField_sub le_top, hk, ← P38.restrict_fieldHeightEquiv le_top]
    exact sub_self _
  have H := hv.2 t
  rw [← hc] at H
  have H2 := P206.angularTrace_sub_of_restrict hf
    (by rwa [(P209.sides hW s).frontierA]) hN H
  rw [sub_sub_cancel] at H2
  exact P205.trace_unique (P205.trace_shift hf (hh.2 s) d) H2

/-- Walls which pass close to a point, but not through it, are small. -/
theorem small_near {p : Bool} {S : WallSystem} (hS : ValidSystem p S) {z : Sph}
    {G : Set Sph} (hG : IsOpen G) (hz : z ∈ G) :
    ∀ᶠ y in 𝓝 z, ∀ Z, Occurs S Z → z ∉ Z.loop.trace → y ∈ Z.loop.trace →
      Z.loop.trace ⊆ G := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hG z hz
  have hfin := hS.2.2.1 (ε / 2) (half_pos hε)
  have h1 : ∀ᶠ y in 𝓝 z, ∀ n ∈ {n | ∃ W, S n = some W ∧ ε / 2 ≤ W.loop.diameter},
      ∀ Z, S n = some Z → z ∉ Z.loop.trace → y ∉ Z.loop.trace := by
    rw [eventually_all_finite hfin]
    rintro n ⟨W, hW, -⟩
    by_cases hw : z ∈ W.loop.trace
    · refine Eventually.of_forall fun y Z hZ hzZ => ?_
      rw [hW] at hZ
      exact (hzZ (Option.some.inj hZ ▸ hw)).elim
    · filter_upwards [(P208.loop_trace_closed W).isOpen_compl.mem_nhds hw] with y hy Z hZ _
      rw [hW] at hZ
      exact Option.some.inj hZ ▸ hy
  filter_upwards [h1, Metric.ball_mem_nhds z (half_pos hε)] with y hy hyb Z hZ hzZ hyZ x hx
  obtain ⟨n, hn⟩ := hZ
  have hd : Z.loop.diameter < ε / 2 := by
    by_contra hd
    exact hy n ⟨Z, hn, not_lt.1 hd⟩ Z hn hzZ hyZ
  have h2 : dist x y ≤ Z.loop.diameter :=
    Metric.dist_le_diam_of_mem (P208.loop_trace_closed Z).isCompact.isBounded hx hyZ
  apply hb
  rw [Metric.mem_ball] at hyb ⊢
  linarith [dist_triangle x y z]

/-- A connected set which meets a side and has a point off it meets the loop. -/
theorem meets_trace {Z : Wall} (hZ : Z.Valid) {r : Side} {N : Set Sph} (hN : IsPreconnected N)
    {y z : Sph} (hy : y ∈ N) (hyZ : y ∈ Z.side r) (hz : z ∈ N) (hzZ : z ∉ Z.side r) :
    ∃ x ∈ N, x ∈ Z.loop.trace := by
  by_contra hc
  push Not at hc
  exact hzZ (sub_side hZ hN (disjoint_left.2 hc) ⟨y, hy, hyZ⟩ hz)

/-- **Side means agree on common side pieces near a common boundary point.** -/
theorem means_near {p : Bool} {h k : PlaneField} {S T : WallSystem} {O : Region}
    (H : P1015.ArcData p h k S T O) {d : ℝ}
    (hk : restrictField (win (pt ⁻¹' O)) k =
      P38.fieldHeightEquiv (win (pt ⁻¹' O)) d (restrictField (win (pt ⁻¹' O)) h))
    {W V : Wall} (hW : Occurs S W) (hV : Occurs T V) {z : Sph} (hzO : z ∈ O)
    (hzW : z ∈ W.loop.trace) (hzV : z ∈ V.loop.trace) :
    ∃ N : Region, IsOpen N ∧ z ∈ N ∧ N ⊆ O ∧ ∀ s t,
      (N ∩ W.side s ∩ V.side t).Nonempty → realSideMean h W s + d = realSideMean k V t := by
  have hWv := valid_of H.valid_left hW
  have hVv := valid_of H.valid_right hV
  let G : Set Sph := O ∩ (({pole} : Set Sph) \ {z})ᶜ
  have hG : IsOpen G := H.isOpen.inter ((finite_singleton pole).sdiff.isClosed.isOpen_compl)
  have hzG : z ∈ G := ⟨hzO, fun hx => hx.2 rfl⟩
  have hev := (small_near H.valid_left hG hzG).and
    ((small_near H.valid_right hG hzG).and (hG.mem_nhds hzG))
  obtain ⟨N, hNsub, hN, hzN, hNc⟩ :=
    locallyConnectedSpace_iff_subsets_isOpen_isConnected.1
      (inferInstance : LocallyConnectedSpace Sph) z _ hev
  refine ⟨N, hN, hzN, fun y hy => (hNsub hy).2.2.1, ?_⟩
  rintro s t ⟨y, ⟨hyN, hyW⟩, hyV⟩
  have hzWs : ∀ s, z ∉ W.side s := fun s hx => (side_disj hWv s).le_bot ⟨hx, hzW⟩
  have hzVt : ∀ t, z ∉ V.side t := fun t hx => (side_disj hVv t).le_bot ⟨hx, hzV⟩
  obtain ⟨D, hD, -, hDs⟩ := H.hierarchy_left.2 W hW s
  obtain ⟨E, hE, -, hEs⟩ := H.hierarchy_right.2 V hV t
  -- a first child of the left system in the common piece
  have hd := D.dense_children [] D.root_active
  rw [hD.1] at hd
  obtain ⟨y', ⟨⟨hyN', hyW'⟩, hyV'⟩, hy'⟩ := mem_closure_iff.1 (hd hyW) (N ∩ W.side s ∩ V.side t)
    ((hN.inter (P209.sides hWv s).openA).inter (P209.sides hVv t).openA) ⟨⟨hyN, hyW⟩, hyV⟩
  simp only [mem_iUnion, exists_prop] at hy'
  obtain ⟨i, hi, hyi⟩ := hy'
  obtain ⟨X, u, hX, hXe, -⟩ := hD.2.2.1 [i] (by simp) hi
  have hXv := valid_of H.valid_left hX
  have hyX : y' ∈ X.side u := hXe ▸ hyi
  have hclX : closure (X.side u) ⊆ W.side s := by
    rw [hXe, ← hD.1]; exact D.tree.child_closure i [] hi
  have hzX : z ∉ X.side u := fun hx => hzWs s (hclX (subset_closure hx))
  have hzXt : z ∉ X.loop.trace := fun hx => hzWs s (hclX ((P209.sides hXv u).clA hx))
  obtain ⟨x, hxN, hxX⟩ := meets_trace hXv hNc.isPreconnected hyN' hyX hzN hzX
  have hXG : X.loop.trace ⊆ G := (hNsub hxN).1 X hX hzXt hxX
  obtain ⟨X', hX', hXX⟩ := H.contained.1 X hX (hXG.trans inter_subset_left)
  have hXv' := valid_of H.valid_right hX'
  have hsd : ∀ s, X.side s = X'.side s := P208.sameWall_side hXX
  -- it lies in the side of the right wall
  have hzX' : z ∉ X'.loop.trace := hXX.1 ▸ hzXt
  have hVX : Disjoint V.loop.trace X'.loop.trace := by
    refine disj_of H.valid_right hV hX' fun e => hzX' (e ▸ hzV)
  have hzo : z ∈ X'.side u.opp :=
    ((P209.sides hXv' u).union ▸ hzX' : z ∈ X'.side u ∪ X'.side u.opp).resolve_left
      (hsd u ▸ hzX)
  have hVo : V.loop.trace ⊆ X'.side u.opp :=
    sub_side hXv' (P202.trace_connected hVv).isPreconnected hVX ⟨z, hzV, hzo⟩
  have hclX' : closure (X'.side u) ⊆ V.side t := by
    refine sub_side hVv (P209.sides hXv' u).connA.closure.isPreconnected ?_
      ⟨y', subset_closure (hsd u ▸ hyX), hyV'⟩
    refine Disjoint.mono_right hVo ?_
    rw [cl_side hXv', disjoint_union_left]
    exact ⟨(P209.sides hXv' u).disj, (side_disj hXv' _).symm⟩
  obtain ⟨a, ha, haa, hae⟩ := in_tree hVv hE hX' hXv'
    ((P209.sides hXv' u).clA.trans hclX') (r := u) hzV (hsd u ▸ hzX)
  obtain ⟨i', b, rfl⟩ := List.exists_cons_of_ne_nil ha
  have hb : b = [] := by
    by_contra hb
    obtain ⟨Z, r, hZ, hZX, hZV⟩ := parent_wall hE hb haa
    rw [← hae, ← hsd u] at hZX
    have hZv := valid_of H.valid_right hZ
    have hzZ : z ∉ Z.side r := fun hx => hzVt t (hZV (subset_closure hx))
    have hzZt : z ∉ Z.loop.trace := fun hx => hzVt t (hZV ((P209.sides hZv r).clA hx))
    have hyZ : y' ∈ Z.side r := hZX (subset_closure hyX)
    obtain ⟨x, hxN, hxZ⟩ := meets_trace hZv hNc.isPreconnected hyN' hyZ hzN hzZ
    have hZG : Z.loop.trace ⊆ G := (hNsub hxN).2.1 Z hZ hzZt hxZ
    obtain ⟨Z', hZ', hZZ⟩ := H.contained.2 Z hZ (hZG.trans inter_subset_left)
    have hZv' := valid_of H.valid_left hZ'
    have hse : Z'.side r = Z.side r := P208.sameWall_side hZZ r
    rw [← hse] at hZX hyZ hzZ
    have hzZ' : z ∉ Z'.loop.trace := hZZ.1 ▸ hzZt
    have hWZ : Disjoint W.loop.trace Z'.loop.trace :=
      disj_of H.valid_left hW hZ' fun e => hzZ' (e ▸ hzW)
    have hzo : z ∈ Z'.side r.opp :=
      ((P209.sides hZv' r).union ▸ hzZ' : z ∈ Z'.side r ∪ Z'.side r.opp).resolve_left hzZ
    have hWo : W.loop.trace ⊆ Z'.side r.opp :=
      sub_side hZv' (P202.trace_connected hWv).isPreconnected hWZ ⟨z, hzW, hzo⟩
    have hclZ : closure (Z'.side r) ⊆ W.side s := by
      refine sub_side hWv (P209.sides hZv' r).connA.closure.isPreconnected ?_
        ⟨y', subset_closure hyZ, hyW'⟩
      refine Disjoint.mono_right hWo ?_
      rw [cl_side hZv', disjoint_union_left]
      exact ⟨(P209.sides hZv' r).disj, (side_disj hZv' _).symm⟩
    obtain ⟨a', ha', haa', hae'⟩ := in_tree hWv hD hZ' hZv'
      ((P209.sides hZv' r).clA.trans hclZ) (r := r) hzW hzZ
    refine no_between D.tree ha' haa' hi ?_ ?_
    · rw [← hXe, (P209.sides hXv u).frontierA]; exact (P202.trace_connected hXv).nonempty
    · rw [← hXe, ← hae']; exact hZX
  subst hb
  have h1 := outer_mean H.valid_left H.hierarchy_left hW hD (hDs [] D.root_active) hi hX hXe
  have h2 := outer_mean H.valid_right H.hierarchy_right hV hE (hEs [] E.root_active) haa hX' hae
  have hXO : X.loop.trace ⊆ onSphere (win (pt ⁻¹' O)) := by
    have ho : IsOpen (pt ⁻¹' O) := H.isOpen.preimage OnePoint.continuous_coe
    intro x hx
    have hxG := hXG hx
    cases x using OnePoint.rec with
    | infty =>
      exact (hxG.2 ⟨rfl, fun e => hzXt (by rw [mem_singleton_iff] at e; exact e ▸ hx)⟩).elim
    | coe w =>
      refine ⟨w, ?_, rfl⟩
      show w ∈ interior (pt ⁻¹' O)
      rw [ho.interior_eq]; exact hxG.1
  have h3 := mean_shift hk hXv hXO (H.hierarchy_left.1 X hX) (H.hierarchy_right.1 X' hX')
    (hsd u.opp)
  rw [← h1, ← h2, h3]

/-- An open piece of a side meets a side of any other wall. -/
theorem piece_meets {W V : Wall} (hW : W.Valid) (hV : V.Valid) {N : Region} (hN : IsOpen N)
    {s : Side} {y : Sph} (hy : y ∈ N ∩ W.side s) (hyV : y ∈ V.loop.trace) (t : Side) :
    (N ∩ W.side s ∩ V.side t).Nonempty :=
  mem_closure_iff.1 ((P209.sides hV t).clA hyV) _ (hN.inter (P209.sides hW s).openA) hy

theorem exists_piece {W V : Wall} (hW : W.Valid) (hV : V.Valid) {N : Region} (hN : IsOpen N)
    {z : Sph} (hz : z ∈ N) (hzW : z ∈ W.loop.trace) (s : Side) :
    ∃ t, (N ∩ W.side s ∩ V.side t).Nonempty := by
  obtain ⟨y, hy⟩ := mem_closure_iff.1 ((P209.sides hW s).clA hzW) N hN hz
  by_cases hyV : y ∈ V.loop.trace
  · exact ⟨.left, piece_meets hW hV hN hy hyV .left⟩
  · rcases ((P209.sides hV .left).union ▸ hyV : y ∈ V.side .left ∪ V.side .right) with h | h
    · exact ⟨.left, y, hy, h⟩
    · exact ⟨.right, y, hy, h⟩

/-- Level and left side at one common boundary point in `O`. -/
theorem marks_at {p : Bool} {h k : PlaneField} {S T : WallSystem} {O : Region}
    (H : P1015.ArcData p h k S T O) {W V : Wall} (hW : Occurs S W) (hV : Occurs T V)
    {z : Sph} (hzO : z ∈ O) (hzW : z ∈ W.loop.trace) (hzV : z ∈ V.loop.trace) :
    W.level = V.level ∧
      ∃ N : Region, IsOpen N ∧ z ∈ N ∧ N ⊆ O ∧ W.left ∩ N = V.left ∩ N := by
  obtain ⟨j, hj⟩ := H.aligned
  obtain ⟨N, hN, hzN, hNO, hm⟩ := means_near H hj hW hV hzO hzW hzV
  have hWv := valid_of H.valid_left hW
  have hVv := valid_of H.valid_right hV
  have hg := heightGap_pos
  obtain ⟨t1, ht1⟩ := exists_piece hWv hVv hN hzN hzW .left
  obtain ⟨t2, ht2⟩ := exists_piece hWv hVv hN hzN hzW .right
  have e1 := hm _ _ ht1
  have e2 := hm _ _ ht2
  have hc : actualLevel h W + (j : ℝ) * commonPeriod = actualLevel k V := by
    cases t1 <;> cases t2 <;> simp only [realSideMean, sideHeight, Side.sign] at e1 e2 <;>
      linarith
  have hlr : ¬ (N ∩ W.side .left ∩ V.side .right).Nonempty := fun hx => by
    have := hm _ _ hx
    simp only [realSideMean, sideHeight, Side.sign] at this
    linarith
  have hrl : ¬ (N ∩ W.side .right ∩ V.side .left).Nonempty := fun hx => by
    have := hm _ _ hx
    simp only [realSideMean, sideHeight, Side.sign] at this
    linarith
  refine ⟨?_, N, hN, hzN, hNO, ?_⟩
  · obtain ⟨m, hm'⟩ := (H.hierarchy_left.1 W hW).1
    obtain ⟨n, hn⟩ := (H.hierarchy_right.1 V hV).1
    have hl := (H.valid_left.1 W hW).2.2
    have hl' := (H.valid_right.1 V hV).2.2
    have hr : ((W.level : ℝ) + 4 * (m + j - n) - V.level) * heightGap = 0 := by
      rw [hm', hn] at hc
      simp only [integerHeight, commonPeriod] at hc
      linear_combination hc
    have hz := (mul_eq_zero.mp hr).resolve_right hg.ne'
    have : W.level + 4 * (m + j - n) = V.level := by
      exact_mod_cast (show (W.level : ℝ) + 4 * (m + j - n) = V.level by linarith)
    omega
  · ext y
    constructor
    · rintro ⟨hy, hyN⟩
      refine ⟨?_, hyN⟩
      by_contra hyV
      by_cases ht : y ∈ V.loop.trace
      · exact hlr (piece_meets hWv hVv hN (s := .left) ⟨hyN, hy⟩ ht .right)
      · exact hlr ⟨y, ⟨hyN, hy⟩, ht, hyV⟩
    · rintro ⟨hy, hyN⟩
      refine ⟨?_, hyN⟩
      by_contra hyW
      by_cases ht : y ∈ W.loop.trace
      · obtain ⟨x, ⟨hxN, hxV⟩, hxW⟩ :=
          piece_meets hVv hWv hN (s := .left) ⟨hyN, hy⟩ ht .right
        exact hrl ⟨x, ⟨hxN, hxW⟩, hxV⟩
      · exact hrl ⟨y, ⟨hyN, ht, hyW⟩, hy⟩

theorem Gap2_of : CriticalFK.P1015.Gap2 := by
  intro p h k S T O H _ W V a hW hV _ haO haW haV
  have hsub : a.openTrace ⊆ a.trace := image_mono Ioo_subset_Icc_self
  have key := fun z (hz : z ∈ a.openTrace) =>
    marks_at H hW hV (haO hz) (haW (hsub hz)) (haV (hsub hz))
  exact ⟨(key (a.run (1 / 2)) ⟨1 / 2, by norm_num, rfl⟩).1, fun z hz => (key z hz).2⟩

end CriticalFK.P1088
