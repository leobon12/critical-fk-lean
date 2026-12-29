import CriticalFK.P220Near
import CriticalFK.P220Lift
import CriticalFK.P220Interception
import CriticalFK.P221Comparison

/-! L6.10, the shields: one closed path of wall arcs about the point, common to all copies. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open IGBlueprint hiding Wall
open IGBlueprint.Lib
open scoped Classical
namespace CriticalFK.P220
open S11 S10 P209 P202

/-- The open ball as a window. -/
def ballW (z : ℂ) (r : ℝ) : Window := ⟨ball z r, isOpen_ball⟩

theorem points_ballW (z : ℂ) (r : ℝ) : points (ballW z r) = ball z r := rfl

/-- The part of a closed path in the time from `i / N` to `(i+1) / N`. -/
def pieceRaw {S : WallSystem} (γ : ArcLoop S) (i : ℕ) : RawCurve :=
  ⟨fun u => pt (γ.path ((i + (u : ℝ)) / γ.N)), pt_cont.comp (γ.cont.comp (by fun_prop))⟩

theorem piece_trace {S : WallSystem} (γ : ArcLoop S) (i : ℕ) :
    (Curve.ofRaw (pieceRaw γ i)).trace =
      (fun t => pt (γ.path t)) '' Icc ((i : ℝ) / γ.N) ((i + 1 : ℝ) / γ.N) := by
  have hN : (0 : ℝ) < γ.N := by exact_mod_cast γ.pos
  rw [N19_2.trace_ofRaw]
  ext x
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨_, ⟨div_le_div_of_nonneg_right (by linarith [u.2.1]) hN.le,
      div_le_div_of_nonneg_right (by linarith [u.2.2]) hN.le⟩, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    have h1 := (div_le_iff₀ hN).1 ht.1
    have h2 := (le_div_iff₀ hN).1 ht.2
    refine ⟨⟨t * γ.N - i, by linarith, by linarith⟩, ?_⟩
    show pt (γ.path (((i : ℝ) + (t * γ.N - i)) / γ.N)) = _
    rw [add_sub_cancel, mul_div_cancel_right₀ _ hN.ne']

theorem piece_unit {S : WallSystem} (γ : ArcLoop S) {i : ℕ} (hi : i < γ.N) {t : ℝ}
    (ht : t ∈ Icc ((i : ℝ) / γ.N) ((i + 1 : ℝ) / γ.N)) : t ∈ Icc (0 : ℝ) 1 := by
  have h1 := γ.junction i hi.le
  have h2 := γ.junction (i + 1) hi
  push_cast at h2
  exact ⟨h1.1.trans ht.1, ht.2.trans h2.2⟩

/-- A wall which separates two points outside `U` is not in a ball inside `U`. -/
theorem root_leaves {R : Wall} (hR : R.Valid) {U : Window} {p q : Sph} (hp : p ∉ onSphere U)
    (hq : q ∉ onSphere U) (hsep : (p ∈ R.left ∧ q ∈ R.right) ∨ (q ∈ R.left ∧ p ∈ R.right)) {z : ℂ}
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hU : closedBall z ρ ⊆ points U) :
    ¬ R.loop.trace ⊆ pt '' closedBall z ρ := by
  intro h
  have hs : pt '' closedBall z ρ ⊆ onSphere U := image_mono hU
  have key : ∀ {a b : Sph}, a ∉ onSphere U → b ∉ onSphere U → a ∈ R.left → b ∈ R.right → False :=
    fun {a b} ha hb h1 h2 => h2.2 (sub_side (s := .left) hR (compl_ball_connected z hρ)
      (disjoint_compl_left.mono_right h) ⟨a, fun h => ha (hs h), h1⟩ fun h => hb (hs h))
  exact hsep.elim (fun h => key hp hq h.1 h.2) fun h => key hq hp h.1 h.2

/-- **The shared shield** of a point which is in no disk inside `U`. -/
theorem exists_shield {U : Window} {J : ExtensionArray} (hJ : Sample U J) (hN : ∀ t, Nice (J t))
    {d : DepthReader} (hd : IsGraphDepth d) {roots : ℕ → ℕ} {p q : Sph} (hp : p ∉ onSphere U)
    (hq : q ∉ onSphere U) (hr : ∀ t, RingSeparates (J t) (roots t) p q) {z : ℂ}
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
          rw [hg]; rintro ⟨t, ht, he⟩; exact hTx.off ht (pt_inj he)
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
    have hTv := valid_of (hJ.valid t false) (root_occurs (hJ.valid t) hT' hpar)
    obtain ⟨i, hi, u, hu, hle⟩ := interception (γ' t)
      (planar_comparison (hJ.valid t) (hJ.even_odd t) (hJ.odd_even t)) hn (hturn x hx) (c₀ := z)
      (ρ := R / 4) (fun u hu => by rw [← dist_eq_norm]; exact hγ u hu) hxw.symm hwt hd (roots t)
      (by
        rw [trace_of_slot hT']
        exact root_leaves hTv hp hq hsep h4.le (hBU.trans hBsub))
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

/-- **L6.10, the shields.** -/
theorem L6_10_shields_repaired_of (h0 : S02.CLE4SphereLaw) (h1 : S10.U6_1a) (h2 : S10.P6_1)
    (h3 : S10.L6_9) : S11.L6_10_shields_repaired := by
  intro d hd K U p q hb κ hκ
  filter_upwards [ae_sample h2 U κ hκ, P221.ae_all_extensions (ae_nice h0 h1 h2 h3) U κ hκ]
    with x hx hy
  filter_upwards [hx, hy] with J hJ hN
  intro roots hr z hz
  by_cases hin : ∃ W s, IsDisk (walls false (J 0)) W s ∧ pt z ∈ W.side s ∧ disk W s ⊆ points U
  · obtain ⟨W, s, hW, hzW, hU⟩ := hin
    exact Or.inl (commonInternal hJ hN d hb.2.2.2.1 hb.2.2.2.2 hr hW hU hzW)
  · push Not at hin
    exact Or.inr (exists_shield hJ hN hd hb.2.2.2.1 hb.2.2.2.2 hr (hb.2.1 hz) hin)

/-- **L6.10**, assembled. -/
theorem L6_10_of_walls (h0 : S02.CLE4SphereLaw) (h1 : S10.U6_1a) (h2 : S10.P6_1)
    (h3 : S10.L6_9) : S11.L6_10 :=
  L6_10_of (L6_10_shields_repaired_of h0 h1 h2 h3) (L6_10_relative_of h2)

end CriticalFK.P220
