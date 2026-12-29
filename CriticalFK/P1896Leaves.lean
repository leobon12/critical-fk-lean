import CriticalFK.P221Final
import CriticalFK.P220Shield
import CriticalFK.P223Shrink

/-! P1896: `S11.P6_11` for central rings which only LEAVE a small ball around every point. `S11.P6_11` asks for two fixed points outside of the window which are
separated by the rings of all copies; a random ring outside of the window would need infinitely many pairs of points, and one ring inside of the window has no pair at all.
The proof of P220 uses only that the ring is not contained in a small ball. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open IGBlueprint hiding Wall
open IGBlueprint.Lib
open scoped ENNReal Classical
namespace CriticalFK.P1896
open S11 S10 P209 P202 P220

/-- The slot `root` holds a wall of the central kind which is not contained in U. -/
def RingLeaves (J : AuxiliaryField) (root : ℕ) (U : Window) : Prop :=
  ∃ R, comparisonWalls J root = some R ∧ WallParity false R ∧ ¬ R.loop.trace ⊆ onSphere U

theorem leaves_disjoint {S : WallSystem} (hS : ValidSystem false S) {U : Window} {R W : Wall} {s : Side} (hR : Occurs S R)
    (hW : Occurs S W) (hU : W.side s ⊆ onSphere U) (hl : ¬ R.loop.trace ⊆ onSphere U) : Disjoint R.loop.trace (W.side s) := by
  have hRv := valid_of hS hR
  have hWv := valid_of hS hW
  by_cases he : R.loop = W.loop
  · rw [he]; exact (side_disj hWv s).symm
  rcases (opp_sides hWv s).side_of (trace_connected hRv).isPreconnected (disj_of hS hR hW he) with h | h
  · exact absurd (h.trans hU) hl
  · exact ((opp_sides hWv s).disj.mono_right h).symm

/-- **The common internal hierarchy**: a disk inside `U` around `z`. -/
theorem commonInternal_leaves {U : Window} {J : ExtensionArray} (hJ : Sample U J) (hN : ∀ t, P220.Nice (J t))
    (d : DepthReader) {roots : ℕ → ℕ}
    (hr : ∀ t, RingLeaves (J t) (roots t) U) {W : Wall} {s : Side}
    (hW : IsDisk (walls false (J 0)) W s) (hU : disk W s ⊆ points U) {z : ℂ}
    (hz : pt z ∈ W.side s) : CommonInternalAt d J roots U z := by
  obtain ⟨n, Y, hY⟩ := hJ.copies hN hW hU
  have hWv := valid_of (hJ.valid 0 false) hW.1
  have hcl : closure (points (sideWindow W s)) ⊆ disk W s := by
    rw [points_sideWindow hWv s]
    refine closure_minimal (fun w hw => Or.inl hw) ?_
    exact (disk_compact hWv ((hN 0).noPole false _ hW.1) hW.2).isClosed
  have hsw : ∀ t, sideWindow (Y t) s = sideWindow W s := fun t => by
    unfold sideWindow; rw [sameWall_side (hY t).2.1]
  have hdat : ∀ t, (Y t).datum s = W.datum s := fun t => by
    unfold Wall.datum; rw [(hY t).2.1.2.2]
  have hsel : ∀ t, selectedWall (comparisonWalls (J t)) (2 * n t + 1) = Y t := fun t => by
    unfold selectedWall; rw [comparisonWalls_odd, (hY t).1]; rfl
  let M : HalfNode := rootNode (sideWindow W s) (W.datum s / heightGap)
    (restrictField (sideWindow W s) (liftAtWall (J 0) W))
  have hroot : ∀ t, (callerFrom d (J t) (roots t) (2 * n t + 1) s []).root = M := fun t => by
    show rootNode (sideWindow (selectedWall (comparisonWalls (J t)) (2 * n t + 1)) s)
      ((selectedWall (comparisonWalls (J t)) (2 * n t + 1)).datum s / heightGap)
      (restrictField (sideWindow (selectedWall (comparisonWalls (J t)) (2 * n t + 1)) s)
        (liftAtWall (J t) (selectedWall (comparisonWalls (J t)) (2 * n t + 1)))) = M
    rw [hsel, hdat, hsw, (hY t).2.2 _ (subset_closure.trans (hcl.trans hU))]
  have hnode : ∀ t, (callerFrom d (J t) (roots t) (2 * n t + 1) s []).node = M := fun t => by
    unfold UnroutedCaller.node; rw [hroot]; rfl
  refine ⟨fun t => callerFrom d (J t) (roots t) (2 * n t + 1) s [], fun t => ⟨⟨2 * n t + 1, s, [],
    Y t, (comparisonWalls_odd _ _).trans (hY t).1, ((hJ.valid t false).1 _ ⟨_, (hY t).1⟩).2.1,
    Or.inr ?_, rfl, by rw [hnode]; rfl⟩, ?_, ?_⟩, fun t => ?_⟩
  · obtain ⟨R, hR, hpar, hsep⟩ := hr t
    rw [trace_of_slot' hR]
    refine leaves_disjoint (hJ.valid t false) (root_occurs (hJ.valid t) hR hpar) ⟨_, (hY t).1⟩
      ?_ hsep
    rw [sameWall_side (hY t).2.1]
    exact (disk_sub_sphere hW ((hN 0).noPole false _ hW.1) hU).1
  · rw [hnode]
    show z ∈ points (sideWindow W s)
    rw [points_sideWindow hWv s]; exact hz
  · unfold InternalCaller
    rw [hnode]; exact hcl.trans hU
  · have key : ∀ C D : UnroutedCaller, C.node = D.node → SameInternalHierarchy C D := fun C D h => by
      unfold SameInternalHierarchy
      rw [h]; exact ⟨rfl, rfl, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩
    exact key _ _ ((hnode t).trans (hnode 0).symm)

/-- **The shared shield** of a point which is in no disk inside `U`. -/
theorem exists_shield_leaves {U : Window} {J : ExtensionArray} (hJ : Sample U J) (hN : ∀ t, P220.Nice (J t))
    {d : DepthReader} (hd : IsGraphDepth d) {roots : ℕ → ℕ}
    (hr : ∀ t, RingLeaves (J t) (roots t) U) {z : ℂ}
    (hz : z ∈ points U)
    (hno : ∀ W s, IsDisk (walls false (J 0)) W s → pt z ∈ W.side s → ¬ disk W s ⊆ points U) :
    ∃ V B shields, ShieldAt d J roots U z V B shields ∧
      ∀ H ∈ shields, ∀ s i, (comparisonWalls (J s) i).isSome →
        d (comparisonWalls (J s)) (roots s) i < ⊤ := by
  have hfin : ∀ s i, (comparisonWalls (J s) i).isSome →
      d (comparisonWalls (J s)) (roots s) i < ⊤ := fun s i hi => by
    obtain ⟨R, hR, -⟩ := hr s
    exact depth_finite (hN s) hd (by rw [hR]; rfl) hi
  obtain ⟨R, hR, hRU⟩ := Metric.isOpen_iff.1 U.isOpen z hz
  obtain ⟨W, s, hW, hzW, hzc⟩ := exists_home (hN 0) U.isOpen hz hno
  have h4 : (0 : ℝ) < R / 4 := by linarith
  obtain ⟨γ, n, hn, hT, hγ⟩ := exists_arcLoop (hN 0) hW hzW hzc h4
  -- the inner ball
  obtain ⟨r, hr0, hrnear⟩ := Metric.eventually_nhds_iff_ball.1
    (hT.near γ.cont.continuousOn γ.closed)
  set r' := min r (R / 4) with hr'
  have hr'0 : 0 < r' := lt_min hr0 h4
  have hr'R : r' ≤ R / 4 := min_le_right _ _
  have hturn : ∀ x ∈ ball z r', Turns γ.path x n := fun x hx =>
    hrnear x (ball_subset_ball (min_le_left _ _) hx)
  have hBU : closedBall z (R / 4) ⊆ ball z (R / 2) := closedBall_subset_ball (by linarith)
  have hclU : closedBall z (R / 2) ⊆ points U := (closedBall_subset_ball (by linarith)).trans hRU
  have hBsub : ball z (R / 2) ⊆ points U := ball_subset_closedBall.trans hclU
  -- the arcs and their walls in every copy
  let arc : ℕ → Curve := fun i => Curve.ofRaw (pieceRaw γ i)
  have harcB : ∀ i < γ.N, (arc i).trace ⊆ pt '' closedBall z (R / 4) := fun i hi => by
    rw [piece_trace]
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨_, (hγ t (piece_unit γ hi ht)).le, rfl⟩
  have hvert : ∀ t i, ∃ j, i < γ.N → (arc i).trace ⊆ wallTrace (comparisonWalls (J t)) j :=
    fun t i => by
      by_cases hi : i < γ.N
      · obtain ⟨j, -, hj⟩ := (hJ.follows 0 t).move (arc i) (γ.v i)
          (by rw [piece_trace]; rintro _ ⟨u, hu, rfl⟩; exact γ.on i hi u hu)
          ((harcB i hi).trans (image_mono (hBU.trans hBsub)))
        exact ⟨j, fun _ => hj⟩
      · exact ⟨0, fun h => (hi h).elim⟩
  choose v hv using hvert
  let γ' : ∀ t, ArcLoop (comparisonWalls (J t)) := fun t =>
    ⟨γ.path, γ.cont, γ.closed, γ.N, γ.pos, v t, fun i hi u hu => hv t i hi (by
      rw [piece_trace]; exact ⟨u, hu, rfl⟩)⟩
  obtain ⟨m, hm⟩ : ∃ m, γ.N = m + 1 := ⟨γ.N - 1, by have := γ.pos; omega⟩
  let H : SharedShield := ⟨m, fun i => arc i, fun t i => v t i,
    fun i => pt (γ.path ((i : ℕ) / γ.N)), pt '' closedBall z (R / 4), pt '' ball z r', fun _ => none⟩
  have hlt : ∀ i : Fin (m + 1), (i : ℕ) < γ.N := fun i => by rw [hm]; exact i.2
  have hin : H.inside ⊆ H.comparison := image_mono
    ((ball_subset_ball hr'R).trans ball_subset_closedBall)
  have hN0 : (0 : ℝ) < γ.N := by exact_mod_cast γ.pos
  have hgeo : ShieldGeometry J H := by
    refine ⟨fun t => ⟨hin, fun i => ⟨⟨hv t i (hlt i), harcB i (hlt i)⟩, ?_⟩⟩, ?_⟩
    · show pt (γ.path ((i : ℕ) / γ.N)) ∈ (arc i).trace
      rw [piece_trace]
      exact ⟨_, ⟨le_rfl, div_le_div_of_nonneg_right (by linarith) hN0.le⟩, rfl⟩
    · let g : RawCurve := ⟨fun u => pt (γ.path u), pt_cont.comp (γ.cont.comp continuous_subtype_val)⟩
      have hg : (Curve.ofRaw g).trace = (fun t => pt (γ.path t)) '' Icc 0 1 := by
        rw [N19_2.trace_ofRaw]
        ext x
        exact ⟨by rintro ⟨u, rfl⟩; exact ⟨u, u.2, rfl⟩, by rintro ⟨t, ht, rfl⟩; exact ⟨⟨t, ht⟩, rfl⟩⟩
      refine ⟨Curve.ofRaw g, ?_, ?_, ?_⟩
      · rw [N4_3Rep.start_ofRaw, N4_3Rep.finish_ofRaw]
        exact congrArg pt γ.closed
      · rw [hg]
        ext x
        simp only [mem_iUnion]
        constructor
        · rintro ⟨t, ht, rfl⟩
          obtain ⟨i, hi, hti⟩ := γ.piece ht
          refine ⟨⟨i, by rw [← hm]; exact hi⟩, ?_⟩
          show _ ∈ (arc i).trace
          rw [piece_trace]; exact ⟨t, hti, rfl⟩
        · rintro ⟨i, hx⟩
          have hx' : x ∈ (arc i).trace := hx
          rw [piece_trace] at hx'
          obtain ⟨t, ht, rfl⟩ := hx'
          exact ⟨t, piece_unit γ (hlt i) ht, rfl⟩
      · rintro _ ⟨x, hx, rfl⟩ w hw hwc
        have hTx := hturn x hx
        have hoff : pt x ∈ (Curve.ofRaw g).traceᶜ := by
          rw [hg]; rintro ⟨t, ht, he⟩; exact hTx.off ht (P220.pt_inj he)
        obtain ⟨y, hy, he⟩ := hTx.separates hn γ.cont.continuousOn γ.closed (c := z) (r := R / 4)
          (fun t ht => by rw [← dist_eq_norm]; exact hγ t ht)
          (isPreconnected_connectedComponentIn (x := pt x) (F := (Curve.ofRaw g).traceᶜ))
          (fun t ht h => connectedComponentIn_subset _ _ h (by rw [hg]; exact ⟨t, ht, rfl⟩))
          (mem_connectedComponentIn hoff) hwc
        exact hw ⟨y, ball_subset_closedBall hy, he⟩
  -- a small wall off the inner ball
  have hgas : CommonSideGasket J (ballW z (R / 2)) H.inside := by
    obtain ⟨L, s₁, hL, hLO⟩ := exists_small (hN 0) (O := ball z (R / 2) \ closedBall z (R / 4))
      (isOpen_ball.sdiff isClosed_closedBall) ⟨z + ((3 * R / 8 : ℝ) : ℂ), by
        have e : dist (z + ((3 * R / 8 : ℝ) : ℂ)) z = 3 * R / 8 := by
          rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (by linarith)]
        refine ⟨?_, fun h => ?_⟩
        · rw [mem_ball, e]; linarith
        · rw [mem_closedBall, e] at h; linarith⟩
    obtain ⟨k, Y, hY⟩ := hJ.copies hN hL (hLO.trans (sdiff_subset.trans hBsub))
    have hempty : ∀ t, sideCarpet (walls false (J t)) (Y t) s₁ ∩ H.inside = ∅ := fun t => by
      refine eq_empty_of_forall_notMem ?_
      rintro _ ⟨hx, y, hy, rfl⟩
      have h1 := (mem_gasket.1 hx).1
      rw [closure_side (valid_of (hJ.valid t false) ⟨_, (hY t).1⟩), sameWall_side (hY t).2.1,
        ← (hY t).2.1.1] at h1
      exact (hLO h1).2 (ball_subset_closedBall (ball_subset_ball hr'R hy))
    refine ⟨Y, fun _ => s₁, fun t => ⟨_, (hY t).1⟩, fun t => by rw [hempty, hempty], fun t => ?_⟩
    have hdat : ∀ t, (Y t).datum s₁ = L.datum s₁ := fun t => by
      unfold Wall.datum; rw [(hY t).2.1.2.2]
    rw [N25_2.restrictField_shift, N25_2.restrictField_shift, (hY t).2.2 (ballW z (R / 2)) hBsub,
      (hY 0).2.2 (ballW z (R / 2)) hBsub, hdat, hdat]
  refine ⟨ballW z r', ballW z (R / 2), [H], ⟨mem_ball_self hr'0, ?_, ?_, ?_, by simp, ?_, ?_, ?_,
    hfin⟩, fun _ _ => hfin⟩
  · exact (isCompact_closedBall z (R / 2)).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall
  · exact closure_ball_subset_closedBall.trans ((closedBall_subset_closedBall hr'R).trans hBU)
  · exact closure_ball_subset_closedBall.trans hclU
  · intro H' hH'
    obtain rfl := List.mem_singleton.1 hH'
    exact ⟨image_mono hBU, hgeo, hgas⟩
  · intro t i x hx
    simp only [mem_iUnion]
    exact ⟨H, List.mem_singleton.2 rfl, hx.2⟩
  · intro H' hH' t w hw
    obtain rfl := List.mem_singleton.1 hH'
    obtain ⟨⟨x, hx, hxw⟩, hwt⟩ := hw
    obtain ⟨T, hT', hpar, hsep⟩ := hr t
    obtain ⟨i, hi, u, hu, hle⟩ := interception (γ' t)
      (planar_comparison (hJ.valid t) (hJ.even_odd t) (hJ.odd_even t)) hn (hturn x hx) (c₀ := z)
      (ρ := R / 4) (fun u hu => by rw [← dist_eq_norm]; exact hγ u hu) hxw.symm hwt hd (roots t)
      (by
        rw [trace_of_slot hT']
        exact fun h => hsep (h.trans (image_mono (hBU.trans hBsub))))
      (hfin t w.1 (by
        obtain ⟨X, hX, -⟩ := wallTrace_some hwt
        rw [hX]; rfl))
    have hi' : i < m + 1 := by rw [← hm]; exact hi
    refine ⟨⟨i, hi'⟩, le_trans ?_ hle⟩
    refine add_le_add le_rfl ?_
    have hmem : pt (γ.path u) ∈ (arc i).trace := by rw [piece_trace]; exact ⟨u, hu, rfl⟩
    exact iInf_le (fun y : {y : Sph // y ∈ (arc i).trace} =>
      localWallDistance (comparisonWalls (J t)) (pt '' closedBall z (R / 4)) (v t i, y.val) w)
      ⟨_, hmem⟩

theorem sample_mono {U U' : Window} (h : U' ≤ U) {J : ExtensionArray} (hJ : Sample U J) : Sample U' J :=
  ⟨hJ.valid, hJ.even_odd, hJ.odd_even, fun s t p => P221.sameLocalWalls_mono (P209.isOpen_onSphere U') (image_mono h) (hJ.same s t p),
    fun s t => P223.localField_le h (hJ.field s t)⟩

theorem shieldAt_mono {d : DepthReader} {J : ExtensionArray} {roots : ℕ → ℕ} {U U' V B : Window} {z : ℂ} {A : List SharedShield} (h : U' ≤ U)
    (H : ShieldAt d J roots U' z V B A) : ShieldAt d J roots U z V B A := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := H
  exact ⟨h1, h2, h3, h4.trans h, h5⟩

theorem commonInternal_mono {d : DepthReader} {J : ExtensionArray} {roots : ℕ → ℕ} {U U' : Window} {z : ℂ} (h : U' ≤ U)
    (H : CommonInternalAt d J roots U' z) : CommonInternalAt d J roots U z := by
  obtain ⟨C, h1, h2⟩ := H
  exact ⟨C, fun s => ⟨(h1 s).1, (h1 s).2.1, (h1 s).2.2.trans h⟩, h2⟩

/-- **L6.10 for rings which leave a small ball around every point.** -/
theorem localShields {U : Window} {J : ExtensionArray} (hJ : Sample U J) (hN : ∀ t, P220.Nice (J t)) {d : DepthReader} (hd : IsGraphDepth d)
    {roots : ℕ → ℕ} {K : Set ℂ} (hr : ∀ z ∈ K, ∃ U' : Window, U' ≤ U ∧ z ∈ points U' ∧ ∀ t, RingLeaves (J t) (roots t) U') :
    LocalShields d J roots K U := by
  intro z hz
  obtain ⟨U', hU, hzU, hr⟩ := hr z hz
  have hJ' := sample_mono hU hJ
  by_cases hin : ∃ W s, IsDisk (walls false (J 0)) W s ∧ pt z ∈ W.side s ∧ disk W s ⊆ points U'
  · obtain ⟨W, s, hW, hzW, hU'⟩ := hin
    exact Or.inl (commonInternal_mono hU (commonInternal_leaves hJ' hN d hr hW hU' hzW))
  · push Not at hin
    obtain ⟨V, B, A, hA, -⟩ := exists_shield_leaves hJ' hN hd hr hzU hin
    refine Or.inr ⟨V, B, A, shieldAt_mono hU hA, fun H hH => ⟨?_, depthFormula_of_shieldAt hd hA hH⟩⟩
    refine relativeArrays_of_follows hd J roots H (hA.2.2.2.2.2.1 H hH).2.1 (U := onSphere U') ?_ hJ'.follows
      (hA.2.2.2.2.2.2.2.1 H hH) hA.2.2.2.2.2.2.2.2
    exact (hA.2.2.2.2.2.1 H hH).1.trans (image_mono (subset_closure.trans hA.2.2.2.1))

/-- What is used of one field. -/
structure Good (J : AuxiliaryField) : Prop where
  geo : P221.PlanGeometry J
  read : P221.PlanSideReaders J
  ball : P221.OrdinarySideBalls J
  mesh : ∀ d, IsGraphDepth d → P221.GraphLocalMesh d J
  charts : P221.GraphComponentCharts J
  null : P221.GraphComponentNull J
  nice : P220.Nice J

theorem good_ae (h0 : S02.CLE4SphereLaw) (h1 : S10.P6_1) (hm : S10.L6_8) : ∀ᵐ J ∂auxiliaryLaw, Good J := by
  filter_upwards [P734.Gap1_of h0 h1 hm, P735.Gap2_of h1.1 h1.2.1, P737.Gap4_of h1, P738.Gap5_of h1 P736.Gap3_of, P739.Gap6_of h0 h1 hm,
    P740.Gap7_of h1.1 h1.2.1, P741.Gap8_of h1.2.1 hm, P220.ae_nice h0 P201.U6_1a_new h1 (P215.L6_9_of_geometry P201.U6_1a_new h1 hm)]
    with J hg hr hb he hmesh hc hn hN
  have hball : P221.OrdinarySideBalls J := by
    intro base W hW hp s
    by_cases hD : IsJordanWindow (sideWindow W s)
    · exact hb base W hW hp s hD
    · exact he base W hW hp s hD
  exact ⟨hg, hr, hball, hmesh, hc hball, hn hball, hN⟩

/-- **P6.11 for rings which leave a small ball around every point.** -/
theorem patterns (h0 : S02.CLE4SphereLaw) (h1 : S10.P6_1) (hm : S10.L6_8) {d : DepthReader} (hd : IsGraphDepth d) {K : Set ℂ} (hK : IsCompact K)
    (U : Window) (κ : Kernel (LocalAuxiliaryField U) ExtensionArray) (hκ : ConditionalMarginals U κ) :
    ∀ᵐ x ∂auxiliaryLaw.map (localField U), ∀ᵐ J ∂κ x, ∀ roots : ℕ → ℕ,
      (∀ z ∈ K, ∃ U' : Window, U' ≤ U ∧ z ∈ points U' ∧ ∀ t, RingLeaves (J t) (roots t) U') →
      (∀ t, ∃ R, comparisonWalls (J t) (roots t) = some R ∧ WallParity false R) → FiniteCallerPatterns d J roots K U := by
  filter_upwards [ae_sample h1 U κ hκ, P221.ae_all_extensions (good_ae h0 h1 hm) U κ hκ] with x hx hg
  filter_upwards [hx, hg] with J hJ hgood
  intro roots hroots hocc'
  have hocc (s : ℕ) : (comparisonWalls (J s) (roots s)).isSome := by
    obtain ⟨W, hW, _⟩ := hocc' s
    rw [hW]; rfl
  have hcaller (s : ℕ) (C : UnroutedCaller) (hc : CanonicalCaller d (J s) (roots s) C) :=
    P221.plan_caller_readout (hgood s).geo (hgood s).read (hgood s).ball hd (hocc s) hc
  apply P221.finiteCallerPatterns_of_graph_readouts hd hK (localShields hJ (fun t => (hgood t).nice) hd hroots) hJ.follows
    (fun s => P221.comparisonWalls_null (J s) (hgood s).geo.valid) (fun s => (hgood s).mesh d hd) hocc
  · intro s
    obtain ⟨W, hW, hp⟩ := hocc' s
    exact P221.plan_graph_passages (hgood s).charts (hgood s).null hW hp
  · exact fun s C hc => (hcaller s C hc).1
  · exact fun s C hc => (hcaller s C hc).2
  · exact hJ.field

end CriticalFK.P1896
#print axioms CriticalFK.P1896.patterns
