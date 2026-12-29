import CriticalFK.P212StableAe
import CriticalFK.P212CollarSmall
import CriticalFK.P212Tours
import IGBlueprint.Lib.N78_2Trim

/-! P212: the untouched pockets which reach the circle are small; `S10.P6_7_stabilization` from the level-line trunk. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint Metric
open scoped Classical
namespace CriticalFK.P212
open S10 P211

variable {h : Fld dWin} {c : ℝ}

/-- Connected sets off the test traces which reach the circle are small. -/
theorem mesh_of (G : Gen (rootNode dWin c h))
    (hW : ∀ j i, CellIndex dWin (halfLayer dWin c h) j →
      CellIndex (ch (rootNode dWin c h) j).domain (HL (ch (rootNode dWin c h) j)) i →
        closure (points (ch (ch (rootNode dWin c h) j) i).domain) ⊆ D)
    {T : ℕ → Set ℂ} (hmono : Monotone T)
    (hst : ∀ K : Set ℂ, IsCompact K → K ⊆ D → ∃ N : ℕ, ∀ n ≥ N, T n ∩ K = drawnHalfLayers dWin c h 2 ∩ K)
    (hT : ∀ u ∈ sphere (0 : ℂ) 1, ∀ r > 0, ∃ k, ∃ A ⊆ T k, IsPreconnected A ∧ A ⊆ ball u r ∧
      (A ∩ ball 0 1).Nonempty ∧ (A ∩ sphere 0 1).Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ V ⊆ D, IsPathConnected V → Disjoint V (T n) → (closure V ∩ sphere 0 1).Nonempty →
      diam (closure V) < ε := by
  obtain ⟨ρ, hρ0, hρ1, M, hM⟩ := collar_small (half_pos hε) hT
  let S : Set (ℕ × ℕ) := {q | CellIndex dWin (halfLayer dWin c h) q.1 ∧
    CellIndex (ch (rootNode dWin c h) q.1).domain (HL (ch (rootNode dWin c h) q.1)) q.2 ∧
    (1 - ρ) / 2 ≤ diam (closure (points (ch (ch (rootNode dWin c h) q.1) q.2).domain))}
  have hd : 0 < (1 - ρ) / 2 := by linarith
  have hS : S.Finite := by
    have h1 := G.null _ hd
    refine (h1.biUnion (t := fun j => (fun i => (j, i)) '' {i | CellIndex (ch (rootNode dWin c h) j).domain
      (HL (ch (rootNode dWin c h) j)) i ∧ (1 - ρ) / 2 ≤ diam (closure (points (cell (ch (rootNode dWin c h) j).domain
        (HL (ch (rootNode dWin c h) j)) i)))}) fun j hj => ((G.child j hj.1).2 _ hd).image _).subset ?_
    rintro ⟨j, i⟩ ⟨a1, a2, a4⟩
    refine mem_iUnion₂.2 ⟨j, ⟨a1, a4.trans ?_⟩, i, ⟨a2, a4⟩, rfl⟩
    exact diam_mono (closure_mono (P202.cell_le' _ _ _)) (G.bdd.subset (P202.cell_le' _ _ _)).closure
  have hbW : ∀ j i, Bornology.IsBounded (closure (points (ch (ch (rootNode dWin c h) j) i).domain)) := fun j i =>
    ((G.bdd.subset (P202.cell_le' _ _ _)).subset (P202.cell_le' _ _ _)).closure
  let K : Set ℂ := closedBall 0 ((1 + ρ) / 2) ∪ ⋃ q ∈ S, closure (points (ch (ch (rootNode dWin c h) q.1) q.2).domain)
  have hK : IsCompact K := (isCompact_closedBall _ _).union (hS.isCompact_biUnion fun q _ =>
    Metric.isCompact_of_isClosed_isBounded isClosed_closure (hbW q.1 q.2))
  have hKD : K ⊆ D := union_subset (closedBall_subset_ball (by linarith))
    (iUnion₂_subset fun q hq => hW q.1 q.2 hq.1 hq.2.1)
  obtain ⟨N, hN⟩ := hst K hK hKD
  refine ⟨max N M, fun n hn V hVD hVp hVT hVc => ?_⟩
  have hTK := hN n ((le_max_left _ _).trans hn)
  have hdraw := drawn_two G.nice.1
  -- the set stays in the collar
  have hcol : Disjoint V (closedBall 0 ρ) := by
    refine disjoint_left.2 fun v hv hvρ => ?_
    have hvK : v ∈ K := Or.inl (closedBall_subset_closedBall (by linarith) hvρ)
    have hvd : v ∉ drawnHalfLayers dWin c h 2 := fun h1 =>
      disjoint_left.1 hVT hv (hTK.symm ▸ (⟨h1, hvK⟩ : v ∈ drawnHalfLayers dWin c h 2 ∩ K) : v ∈ T n ∩ K).1
    rw [hdraw] at hvd
    obtain ⟨j, hj⟩ := P202.exists_cell (V := dWin) (A := halfLayer dWin c h) (z := v)
      ⟨pD ▸ hVD hv, fun h1 => hvd (subset_closure (Or.inr (Or.inl h1)))⟩
    have hj' := P202.index_of_mem hj
    obtain ⟨i, hi⟩ := P202.exists_cell (V := (ch (rootNode dWin c h) j).domain) (A := HL (ch (rootNode dWin c h) j))
      (z := v) ⟨hj, fun h1 => hvd (subset_closure (Or.inr (Or.inr (mem_iUnion₂.2 ⟨j, hj', h1⟩))))⟩
    have hi' := P202.index_of_mem hi
    set W := (ch (ch (rootNode dWin c h) j) i).domain with hWd
    have hvW : v ∈ points W := hi
    have hWK : closure (points W) ⊆ K := by
      by_cases hq : (j, i) ∈ S
      · exact fun z hz => Or.inr (mem_iUnion₂.2 ⟨(j, i), hq, hz⟩)
      · refine fun z hz => Or.inl ?_
        have h1 : diam (closure (points W)) < (1 - ρ) / 2 := not_le.1 fun h2 => hq ⟨hj', hi', h2⟩
        have h2 := dist_le_diam_of_mem (hbW j i) hz (subset_closure hvW)
        have h3 := dist_triangle z v 0
        have h4 : dist v 0 ≤ ρ := hvρ
        rw [mem_closedBall]; linarith
    have hfr : frontier (points W) ⊆ T n := fun z hz => by
      have h1 : z ∈ drawnHalfLayers dWin c h 2 := by
        rw [hdraw]
        exact subset_closure (Or.inr (Or.inr (mem_iUnion₂.2 ⟨j, hj', frontier_cell (G.child j hj').1.1.A.frontier i hz⟩)))
      exact (hTK.symm ▸ (⟨h1, hWK (frontier_subset_closure hz)⟩ : z ∈ drawnHalfLayers dWin c h 2 ∩ K) : z ∈ T n ∩ K).1
    have hVW : V ⊆ points W := by
      intro z hz
      by_contra hzW
      obtain ⟨u, hu, hu'⟩ := P211.meets_frontier hVp.isConnected.isPreconnected W.isOpen ⟨v, hv, hvW⟩ ⟨z, hz, hzW⟩
      exact disjoint_left.1 hVT hu (hfr hu')
    obtain ⟨u, hu, hu'⟩ := hVc
    have h1 : ‖u‖ < 1 := mem_ball_zero_iff.1 (hKD (hWK (closure_mono hVW hu)))
    rw [mem_sphere_zero_iff_norm.1 hu'] at h1
    exact lt_irrefl _ h1
  have hsm := hM V hVD hVp hcol fun k hk =>
    hVT.mono_right (hmono (hk.le.trans ((le_max_right _ _).trans hn)))
  rw [diam_closure]
  exact lt_of_le_of_lt (diam_le_of_forall_dist_le (half_pos hε).le fun p hp q hq => (hsm p hp q hq).le) (half_lt_self hε)

/-- The closures of the cells of the second generation stay in the disk. -/
theorem grand_inside (G : Gen (rootNode dWin c h)) (hR : ReturnContainment dWin c h) {j i : ℕ}
    (hj : CellIndex dWin (halfLayer dWin c h) j)
    (hi : CellIndex (ch (rootNode dWin c h) j).domain (HL (ch (rootNode dWin c h) j)) i) :
    closure (points (ch (ch (rootNode dWin c h) j) i).domain) ⊆ D := by
  by_cases hm : (ch (ch (rootNode dWin c h) j) i).mean = c
  · have hmj : (ch (rootNode dWin c h) j).mean = c - 1 ∨ (ch (rootNode dWin c h) j).mean = c + 1 := child_mean G.nice.1 hj
    have e1 : nextHalf c (rootNode dWin c h) j = ch (rootNode dWin c h) j :=
      next_ch rfl rfl hj (by rcases hmj with e | e <;> rw [e] <;> intro h <;> linarith)
        (by rcases hmj with e | e <;> rw [e] <;> intro h <;> linarith)
    have e2 : nextHalf c (ch (rootNode dWin c h) j) i = ch (ch (rootNode dWin c h) j) i :=
      next_ch rfl rfl hi (by rw [hm]; intro h; linarith) (by rw [hm]; intro h; linarith)
    have e : sweepNode dWin c h ([] ++ [j, i]) = ch (ch (rootNode dWin c h) j) i := by
      show nextHalf c (nextHalf c (rootNode dWin c h) j) i = _
      rw [e1, e2]
    have := hR [] ⟨0, rfl⟩ rfl rfl j i (by rw [e]; rfl) (by rw [e]; exact hm)
    rw [e] at this
    exact this.trans pD.subset
  · obtain ⟨n, hn, e⟩ := term_cell G.nice.5 G.two' hj hi hm
    rw [e]
    exact (G.nice.2 n hn).trans pD.subset

/-- Small pieces of the lines at every point of the circle. -/
theorem small_pieces {x : Sph} {y : ℕ → Sph} (hD : DenseBoundaryCrosscuts dWin (fan dWin c x y h)) {u : ℂ}
    (hu : u ∈ sphere (0 : ℂ) 1) {r : ℝ} (hr : 0 < r) :
    ∃ k, ∃ A ⊆ {z | pt z ∈ (branch dWin c x (y k) h).trace}, IsPreconnected A ∧ A ⊆ ball u r ∧
      (A ∩ ball 0 1).Nonempty ∧ (A ∩ sphere 0 1).Nonempty := by
  have ho : IsOpenEmbedding (pt : ℂ → Sph) := OnePoint.isOpenEmbedding_coe
  obtain ⟨δ, hδ, hs⟩ := Lib.N78_2Trim.sBall_sub_of_open (ho.isOpenMap _ (isOpen_ball : IsOpen (ball u r)))
    (mem_image_of_mem pt (mem_ball_self hr))
  obtain ⟨a, ⟨k, s, t, hs0, hst, ht1, rfl, h1, -, h3⟩, ha⟩ := hD (pt u) (by rw [frontier_onSphere]; exact ⟨u, hu, rfl⟩) δ hδ
  set a := ((fan dWin c x y h) k).part s t with had
  have hab : a.trace ⊆ pt '' ball u r := ha.trans hs
  refine ⟨k, pt ⁻¹' a.trace, fun z hz => ?_, ?_, fun z hz => ?_, ?_, ?_⟩
  · have h4 : pt z ∈ a.trace := hz
    rw [had, Lib.N15_1.trace_part _ hs0 hst.le ht1] at h4
    exact image_mono (Icc_subset_Icc hs0 ht1) h4
  · exact IsPreconnected.preimage_of_isOpenMap
      (isPreconnected_Icc.image _ (Lib.N17_2Window.continuous_run a).continuousOn) ho.injective ho.isOpenMap
      (hab.trans (image_subset_range _ _))
  · obtain ⟨w, hw, e⟩ := hab hz
    exact P202.pt_inj e ▸ hw
  · have hm : a.run (1 / 2) ∈ a.openTrace := ⟨1 / 2, by norm_num, rfl⟩
    obtain ⟨w, hw, e⟩ := h3 hm
    rw [pD] at hw
    exact ⟨w, by show pt w ∈ a.trace; rw [e]; exact openTrace_subset a hm, hw⟩
  · rw [frontier_onSphere] at h1
    obtain ⟨w, hw, e⟩ := h1
    exact ⟨w, by show pt w ∈ a.trace; rw [e]; exact start_mem a, hw⟩

/-- The domain of an offspring is path connected. -/
theorem childDomain_path {γ : ℝ} {d : S05.MarkedD} {g : S05.Geometry} {n : ℕ} {b : S05.PinchDisk S05.D}
    (hb : (S05.pinchRun γ d g).offspring n = some b) : IsPathConnected (childDomain b) := by
  obtain ⟨s, U, -, hc⟩ := P103.offspring_spec hb
  have hp : IsPathConnected (ball (0 : ℂ) 1) := (convex_ball (0 : ℂ) 1).isPathConnected ⟨0, mem_ball_self one_pos⟩
  have hcont : ContinuousOn b.chart (ball (0 : ℂ) 1) := by
    rw [hc]
    unfold S05.componentChart
    split_ifs with hf
    · exact hf.choose_spec.1.1.continuousOn.congr fun z hz => P103.radial_inside hz
    · exact continuousOn_const
  exact hp.image' hcont

/-- **P6.7, stabilization.** -/
theorem P6_7_stabilization_of_trunk (h1 : U6_1a) (h2 : U6_2a) (h3 : L6_5) (h4 : LevelLineTrunk) :
    P6_7_stabilization := by
  intro P hP c
  have := hP.1
  have := prob_gff (c * heightGap)
  filter_upwards [compact_stabilization h1 h2 h3 h4 hP c, fan_marks h3 hP c, trunk_marks h4 hP c,
    Measure.quasiMeasurePreserving_snd.ae (ae_gen h1 h2 h3 round_isJordanWindow c),
    Measure.quasiMeasurePreserving_snd.ae (E6_1_of h1 h2 h3 dWin round_isJordanWindow c),
    Measure.quasiMeasurePreserving_fst.ae hP.2] with w hS hF hT hG hR hm
  refine ⟨hS, fun ε hε => ?_⟩
  obtain ⟨⟨d, x, y⟩, h⟩ := w
  dsimp only at hS hF hT hG hR hm ⊢
  have hmono : Monotone (testedFullTrace d c x y h) := fun n m hnm =>
    closure_mono (union_subset_union_right _ (iUnion₂_subset fun k hk => subset_iUnion₂_of_subset k
      (Finset.mem_range.2 (lt_of_lt_of_le (Finset.mem_range.1 hk) hnm)) Subset.rfl))
  obtain ⟨N, hN⟩ := mesh_of hG (fun j i hj hi => grand_inside hG hR hj hi) hmono hS (fun u hu r hr => by
    obtain ⟨k, A, hA, h5⟩ := small_pieces hF.2.2.1 hu hr
    refine ⟨k + 1, A, fun z hz => subset_closure ?_, h5⟩
    have h6 : z ∈ range (fullFanBranch d c x (y k) h).exploration.geometry.full ∪ frontier D := by
      rw [found_eq (hT k) d]; exact Or.inl (Or.inl (hA hz))
    rcases h6 with h6 | h6
    · exact Or.inr (mem_iUnion₂.2 ⟨k, Finset.self_mem_range_succ k, h6⟩)
    · exact Or.inl h6) hε
  refine ⟨N, fun n hn j _ i b hb hu ⟨z, a, a', ha, haa, ha', hz, hsub⟩ => ?_⟩
  refine hN n hn _ (childDomain_subset hb) (childDomain_path hb) hu.2 ⟨z, frontier_subset_closure (hsub hz), ?_⟩
  obtain ⟨t, -, rfl⟩ := hz
  have hx : ‖x‖ = 1 := (ordinary_marks hm 0).1
  rw [mem_sphere_zero_iff_norm]
  unfold S04.circleFrom
  rw [norm_mul, hx, one_mul]
  exact Complex.norm_exp_ofReal_mul_I _

/-- **`S10.P6_7_stabilization`** from named statements. -/
theorem P6_7_stabilization_of (h1 : CriticalFK.S10.U6_1a) (h2 : CriticalFK.S10.U6_2a) (h3 : CriticalFK.S10.L6_5)
    (h4 : CriticalFK.S10.P5_7_line) : CriticalFK.S10.P6_7_stabilization :=
  P6_7_stabilization_of_trunk h1 h2 h3 (levelLineTrunk_of h4)

end CriticalFK.P212
#print axioms CriticalFK.P212.P6_7_stabilization_of
