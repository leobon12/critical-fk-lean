import CriticalFK.P1087Geometry

/-! P1087: finitely many parents, hence one parent on each side of the wall. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric IGBlueprint
open scoped Classical
namespace CriticalFK.P1087
open S10 P801 P202 P209 P1015

variable {p : Bool} {h k : PlaneField} {S T : WallSystem} {O : Region}

/-- Children of a side of `W` in arbitrarily small balls around a point of `W`. -/
theorem small_children (hS : ValidSystem p S) {W : S10.Wall} (hW : Occurs S W) {s : Side}
    {D : JordanHierarchy} (hD : SideTree h S W s D) {x : ST3.Sphere} (hx : x ∈ W.loop.trace)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ j, D.tree.active [j] ∧ D.tree.domain [j] ⊆ ball x ε := by
  have hWv := valid_of hS hW
  obtain ⟨δ, hδ, hsm⟩ := small_side (side_nontrivial hWv s.opp) (half_pos hε)
  have hx' : x ∈ frontier (D.tree.domain []) := by
    rw [hD.1, (sides hWv s).frontierA]; exact hx
  have hc := childCluster_of_frontier (D.dense_children [] D.root_active) hx'
  have hfin : {j : ℕ | [j] ≠ [] ∧ D.tree.active [j] ∧
      δ ≤ diam (frontier (D.tree.domain [j]))}.Finite :=
    (D.finite_large δ hδ).preimage (f := fun j : ℕ => [j])
      (fun a _ b _ hab => (List.cons.inj hab).1)
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.1 (hc hfin.toFinset) (ε / 2) (half_pos hε)
  simp only [mem_iUnion] at hy
  obtain ⟨j, hj, hja, hyj⟩ := hy
  refine ⟨j, hja, fun z hz => ?_⟩
  obtain ⟨X, u, hX, he, -, hf, -, hs⟩ := node_wall hS hD (by simp) hja
  have hd : X.loop.diameter < δ := by
    by_contra hn
    refine hj (hfin.mem_toFinset.2 ⟨by simp, hja, ?_⟩)
    rw [← hf]; exact not_lt.1 hn
  have h1 := hsm X (valid_of hS hX) hd u ((sides hWv s).disj.symm.mono_right hs)
    z (he ▸ hz) y (he ▸ hyj)
  rw [mem_ball]
  have h2 := dist_triangle z y x
  rw [dist_comm x y] at hxy
  linarith

/-- A parent of a common small child cannot itself be small: it would be a
wall of the first system between the child and `W`. -/
theorem parent_not_small (hS : ValidSystem p S) (hT : ValidSystem p T)
    (hTS : ∀ V, Occurs T V → V.loop.trace ⊆ O → ∃ W, Occurs S W ∧ SameWall W V)
    {W V : S10.Wall} (hW : Occurs S W) {s t : Side} {D E : JordanHierarchy}
    (hD : SideTree h S W s D) (hE : SideTree k T V t E) {B : Set ST3.Sphere}
    (hB : IsClosed B) (hBO : B ⊆ O) (hWB : ¬ W.loop.trace ⊆ B)
    {i j : ℕ} {b : List ℕ} (hb : b ≠ []) (hib : E.tree.active (i :: b))
    (hj : D.tree.active [j]) (he : E.tree.domain (i :: b) = D.tree.domain [j])
    (hbB : E.tree.domain b ⊆ B) : False := by
  have hWv := valid_of hS hW
  obtain ⟨X, u, hX, hXe, -, hXf, -, -⟩ := node_wall hT hE hb (E.tree.parent_active i b hib)
  have hXv := valid_of hT hX
  have hXB : X.loop.trace ⊆ B := by
    rw [hXf]
    exact frontier_subset_closure.trans (closure_minimal hbB hB)
  obtain ⟨Y, hY, hYX⟩ := hTS X hX (hXB.trans hBO)
  have hYv := valid_of hS hY
  have hYu : Y.side u = E.tree.domain b := (side_eq_of_same hYX u).trans hXe
  have hYB : Y.loop.trace ⊆ B := by rw [hYX.1]; exact hXB
  have hne : W.loop ≠ Y.loop := fun hh => hWB (by rw [hh]; exact hYB)
  have hdis := disj_of hS hW hY hne
  -- `W` is outside the parent
  have hout : Disjoint (Y.side u) W.loop.trace := by
    rcases (sides hYv u).side_of (trace_connected hWv).isPreconnected hdis with hh | hh
    · exact (hWB (hh.trans (hYu ▸ hbB))).elim
    · exact (sides hYv u).disj.mono_right hh
  -- the common child is not empty
  obtain ⟨Z, w, hZ, hZe, -, -, -, hZs⟩ := node_wall hS hD (by simp) hj
  obtain ⟨z, hz⟩ := (sides (valid_of hS hZ) w).connA.nonempty
  have hchild : closure (D.tree.domain [j]) ⊆ Y.side u := by
    rw [hYu, ← he]; exact E.tree.child_closure i b hib
  have hzY : z ∈ Y.side u := hchild (subset_closure (hZe ▸ hz))
  have hYW : Y.side u ⊆ W.side s :=
    sub_side hWv (sides hYv u).connA.isPreconnected hout ⟨z, hzY, hZs hz⟩
  have hYtW : Y.loop.trace ⊆ W.side s := by
    intro y hy
    have h1 := closure_mono hYW ((sides hYv u).clA hy)
    rw [(sides hWv s).closureA] at h1
    exact h1.resolve_right fun h2 => hdis.le_bot ⟨h2, hy⟩
  obtain ⟨a, ha, haa, hYa, -⟩ := wall_node hS hW hD hY hYtW hYW
  -- the parent is a descendant of a child of `W`, and contains the child `j`
  rcases List.eq_nil_or_concat' a with h0 | ⟨a, j', rfl⟩
  · exact ha h0
  have hj' : D.tree.active [j'] := D.tree.active_suffix a [j'] haa
  have h1 : D.tree.domain (a ++ [j']) ⊆ D.tree.domain [j'] := D.tree.domain_suffix a [j'] haa
  have h2 : z ∈ D.tree.domain [j] := hZe ▸ hz
  by_cases hjj : j = j'
  · subst hjj
    have h3 : closure (Y.side u) ⊆ Y.side u := by
      refine (closure_mono ?_).trans hchild
      rw [hYa]; exact h1
    obtain ⟨y, hy⟩ := (trace_connected hYv).nonempty
    exact (side_disj hYv u).le_bot ⟨h3 ((sides hYv u).clA hy), hy⟩
  · exact (D.tree.siblings [] j j' hj hj' hjj).le_bot
      ⟨subset_closure h2, subset_closure (h1 (hYa ▸ hzY))⟩

/-- Pigeonhole for a property which passes to larger scales. -/
theorem exists_common {ι : Type*} {F : Set ι} (hF : F.Finite) {P : ℝ → ι → Prop}
    (hmono : ∀ b ε ε', ε ≤ ε' → P ε b → P ε' b) {r : ℝ} (hr : 0 < r)
    (hP : ∀ ε, 0 < ε → ε ≤ r → ∃ b ∈ F, P ε b) : ∃ b, ∀ ε > 0, P ε b := by
  by_contra hn
  push Not at hn
  choose e he hne using hn
  obtain ⟨ε, hε, hεr, hεF⟩ : ∃ ε, 0 < ε ∧ ε ≤ r ∧ ∀ b ∈ F, ε ≤ e b := by
    induction F, hF using Set.Finite.induction_on with
    | empty => exact ⟨r, hr, le_rfl, by simp⟩
    | @insert a F _ _ ih =>
      by_cases hh : ∀ ε, 0 < ε → ε ≤ r → ∃ b ∈ F, P ε b
      · obtain ⟨ε, h1, h2, h3⟩ := ih hh
        refine ⟨min ε (e a), lt_min h1 (he a), (min_le_left _ _).trans h2, ?_⟩
        rintro b (rfl | hb)
        · exact min_le_right _ _
        · exact (min_le_left _ _).trans (h3 b hb)
      · push Not at hh
        obtain ⟨ε, h1, h2, h3⟩ := hh
        obtain ⟨b, hb, hPb⟩ := hP (min ε (e a)) (lt_min h1 (he a)) ((min_le_left _ _).trans h2)
        rcases hb with rfl | hb
        · exact (hne b (hmono b _ _ (min_le_right _ _) hPb)).elim
        · exact (h3 b hb (hmono b _ _ (min_le_left _ _) hPb)).elim
  obtain ⟨b, hb, hPb⟩ := hP ε hε hεr
  exact hne b (hmono b _ _ (hεF b hb) hPb)

/-- Children inside arbitrarily small balls accumulate, also after the
removal of finitely many of them. -/
theorem childCluster_of_small (hT : ValidSystem p T) {V : S10.Wall} {t : Side}
    {E : JordanHierarchy} (hE : SideTree k T V t E) {b : List ℕ} {x : ST3.Sphere}
    (hsm : ∀ ε > 0, ∃ i, E.tree.active (i :: b) ∧ E.tree.domain (i :: b) ⊆ ball x ε) :
    ChildCluster E.tree b x := by
  have hnt : ∀ i, E.tree.active (i :: b) → (E.tree.domain (i :: b)).Nontrivial := by
    intro i hi
    obtain ⟨X, u, hX, he, -⟩ := node_wall hT hE (by simp) hi
    exact he ▸ side_nontrivial (valid_of hT hX) u
  intro F
  have hF : ∃ r > 0, ∀ i ∈ F, E.tree.active (i :: b) → ¬ E.tree.domain (i :: b) ⊆ ball x r := by
    induction F using Finset.induction_on with
    | empty => exact ⟨1, one_pos, by simp⟩
    | insert a F _ ih =>
      obtain ⟨r, hr, hrF⟩ := ih
      by_cases ha : E.tree.active (a :: b)
      · obtain ⟨y, hy, hyx⟩ := (hnt a ha).exists_ne x
        refine ⟨min r (dist y x), lt_min hr (dist_pos.2 hyx), fun i hi hia hs => ?_⟩
        rcases Finset.mem_insert.1 hi with rfl | hi
        · exact lt_irrefl _ ((mem_ball.1 (hs hy)).trans_le (min_le_right _ _))
        · exact hrF i hi hia (hs.trans (ball_subset_ball (min_le_left _ _)))
      · refine ⟨r, hr, fun i hi hia => ?_⟩
        rcases Finset.mem_insert.1 hi with rfl | hi
        · exact (ha hia).elim
        · exact hrF i hi hia
  obtain ⟨r, hr, hrF⟩ := hF
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨i, hi, hs⟩ := hsm (min r ε) (lt_min hr hε)
  obtain ⟨y, hy⟩ := (hnt i hi).nonempty
  refine ⟨y, ?_, ?_⟩
  · simp only [mem_iUnion]
    exact ⟨i, fun hiF => hrF i hiF hi (hs.trans (ball_subset_ball (min_le_left _ _))), hi, hy⟩
  · rw [dist_comm]
    exact (mem_ball.1 (hs hy)).trans_le (min_le_right _ _)

/-- **One receiving parent for each side of `W`**, with the height class of
that side. -/
theorem exists_parent_cluster (hS : ValidSystem p S) (hT : ValidSystem p T)
    (hSl : ∀ W, Occurs S W → IsActualLevel h W (actualLevel h W))
    (hTl : ∀ W, Occurs T W → IsActualLevel k W (actualLevel k W))
    (hO : IsOpen O)
    (hST : ∀ W, Occurs S W → W.loop.trace ⊆ O → ∃ V, Occurs T V ∧ SameWall W V)
    (hTS : ∀ V, Occurs T V → V.loop.trace ⊆ O → ∃ W, Occurs S W ∧ SameWall W V)
    {W V : S10.Wall} (hW : Occurs S W) (hV : Occurs T V) {s t : Side} {D E : JordanHierarchy}
    (hD : SideTree h S W s D) (hE : SideTree k T V t E)
    {x : ST3.Sphere} (hx : x ∈ W.loop.trace) (hxO : x ∈ O) (hxV : x ∈ V.side t) :
    ∃ b, E.tree.active b ∧ ChildCluster E.tree b x ∧ Cong (E.height b) (W.datum s) := by
  have hWv := valid_of hS hW
  have hVv := valid_of hT hV
  obtain ⟨y, hy, hyx⟩ := (simple_trace_nontrivial hWv.1).exists_ne x
  obtain ⟨r, hr, hrs⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((hO.inter (sides hVv t).openA).mem_nhds ⟨hxO, hxV⟩)
  let ρ := min r (dist y x / 2)
  have hdy : 0 < dist y x := dist_pos.2 hyx
  have hρ : 0 < ρ := lt_min hr (half_pos hdy)
  have hρs : closedBall x ρ ⊆ O ∩ V.side t :=
    (closedBall_subset_closedBall (min_le_left _ _)).trans hrs
  have hWB : ¬ W.loop.trace ⊆ closedBall x ρ := fun hh => by
    have h1 := mem_closedBall.1 (hh hy)
    have h2 : ρ ≤ dist y x / 2 := min_le_right _ _
    linarith
  obtain ⟨δ, hδ, hsm⟩ := small_side (side_nontrivial hVv t.opp) (half_pos hρ)
  have hfin := (E.finite_large δ hδ).union (finite_singleton [])
  have key : ∀ ε, 0 < ε → ε ≤ ρ / 2 → ∃ b ∈ {a | a ≠ [] ∧ E.tree.active a ∧
      δ ≤ diam (frontier (E.tree.domain a))} ∪ {[]}, ∃ i, E.tree.active (i :: b) ∧
        E.tree.domain (i :: b) ⊆ ball x ε ∧ Cong (E.height b) (W.datum s) := by
    intro ε hε hερ
    obtain ⟨j, hj, hjx⟩ := small_children hS hW hD hx hε
    obtain ⟨X, u, hX, hXe, hXh, hXf, -, -⟩ := node_wall hS hD (by simp) hj
    have hball : ball x ε ⊆ closedBall x ρ :=
      ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
    have hXtr : X.loop.trace ⊆ closedBall x ρ := by
      rw [hXf]
      exact frontier_subset_closure.trans (closure_minimal (hjx.trans hball) isClosed_closedBall)
    obtain ⟨Y, hY, hXY⟩ := hST X hX fun z hz => (hρs (hXtr hz)).1
    have hYe : Y.side u = D.tree.domain [j] := (side_eq_of_same hXY u).symm.trans hXe
    obtain ⟨a, ha, haa, hYa, hYh⟩ := wall_node hT hV hE hY
      (fun z hz => (hρs (hXtr (hXY.1 ▸ hz))).2)
      (fun z hz => (hρs (hball (hjx (hYe ▸ hz)))).2)
    obtain _ | ⟨i, b⟩ := a
    · exact (ha rfl).elim
    have hdom : E.tree.domain (i :: b) = D.tree.domain [j] := hYa.symm.trans hYe
    refine ⟨b, ?_, i, haa, hdom ▸ hjx, ?_⟩
    · by_contra hb
      simp only [mem_union, mem_ofPred_eq, mem_singleton_iff, not_or, not_and, not_le] at hb
      have hba := E.tree.parent_active i b haa
      obtain ⟨Z, w, hZ, hZe, -, hZf, -, hZs⟩ := node_wall hT hE hb.2 hba
      have hZd : Z.loop.diameter < δ := by
        have := hb.1 hb.2 hba
        rwa [← hZf] at this
      obtain ⟨z, hz⟩ := (sides (valid_of hT hY) u).connA.nonempty
      have hzb : z ∈ E.tree.domain b :=
        E.tree.child_closure i b haa (subset_closure (hYa ▸ hz))
      refine parent_not_small hS hT hTS hW hD hE isClosed_closedBall
        (fun z hz => (hρs hz).1) hWB hb.2 haa hj hdom fun q hq => ?_
      have h1 := hsm Z (valid_of hT hZ) hZd w ((sides hVv t).disj.symm.mono_right hZs)
        q (hZe ▸ hq) z (hZe ▸ hzb)
      have h2 := mem_ball.1 (hjx (hYe ▸ hz))
      rw [mem_closedBall]
      linarith [dist_triangle q z x]
    · -- the classes of the heights
      have h1 : Cong (E.height (i :: b)) (D.height [j]) := by
        rw [← hYh, ← hXh]
        have h2 := mean_cong (hTl Y hY) u
        have h3 := mean_cong (hSl X hX) u
        have h4 : Y.datum u = X.datum u := by unfold S10.Wall.datum; rw [hXY.2.2]
        rw [h4] at h2
        exact h2.trans h3.symm
      have h2 := (step_cong E haa).symm.trans (h1.trans (step_cong D hj))
      rw [hD.2.1] at h2
      obtain ⟨m, hm⟩ := h2
      exact Cong.trans ⟨m, by linarith⟩ (mean_cong (hSl W hW) s)
  obtain ⟨b, hb⟩ := exists_common hfin (P := fun ε b => ∃ i, E.tree.active (i :: b) ∧
      E.tree.domain (i :: b) ⊆ ball x ε ∧ Cong (E.height b) (W.datum s))
    (fun b ε ε' hh ⟨i, h1, h2, h3⟩ => ⟨i, h1, h2.trans (ball_subset_ball hh), h3⟩)
    (half_pos hρ) key
  obtain ⟨i, hi, -, hc⟩ := hb 1 one_pos
  exact ⟨b, E.tree.parent_active i b hi, childCluster_of_small hT hE fun ε hε => by
    obtain ⟨i, h1, h2, -⟩ := hb ε hε
    exact ⟨i, h1, h2⟩, hc⟩

/-- The certificate in one direction. -/
theorem certificate (hS : ValidSystem p S) (hT : ValidSystem p T)
    (hs : SphericalHierarchy h S) (ht : SphericalHierarchy k T) (hO : IsOpen O)
    (hST : ∀ W, Occurs S W → W.loop.trace ⊆ O → ∃ V, Occurs T V ∧ SameWall W V)
    (hTS : ∀ V, Occurs T V → V.loop.trace ⊆ O → ∃ W, Occurs S W ∧ SameWall W V)
    {W : S10.Wall} (hW : Occurs S W) {x : ST3.Sphere} (hx : x ∈ W.loop.trace ∩ O) :
    BoundaryCertificate k T x := by
  by_cases hdir : ∃ V, Occurs T V ∧ x ∈ V.loop.trace
  · exact Or.inl hdir
  refine Or.inr ?_
  obtain ⟨D, hD, -⟩ := hs.2 W hW .left
  obtain ⟨D', hD', -⟩ := hs.2 W hW .right
  -- one common wall in `O`
  obtain ⟨r, hr, hrO⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hO.mem_nhds hx.2)
  obtain ⟨j, hj, hjx⟩ := small_children hS hW hD hx.1 hr
  obtain ⟨X, u, hX, -, -, hXf, -, -⟩ := node_wall hS hD (by simp) hj
  obtain ⟨V, hV, -⟩ := hST X hX (by
    rw [hXf]
    exact (frontier_subset_closure.trans
      (closure_minimal (hjx.trans ball_subset_closedBall) isClosed_closedBall)).trans hrO)
  obtain ⟨t, hxt⟩ : ∃ t, x ∈ V.side t := by
    rcases univ_of_side (valid_of hT hV) .left x with hh | hh | hh
    · exact ⟨_, hh⟩
    · exact ⟨_, hh⟩
    · exact (hdir ⟨V, hV, hh⟩).elim
  obtain ⟨E, hE, -⟩ := ht.2 V hV t
  obtain ⟨a, ha, hax, hac⟩ := exists_parent_cluster hS hT hs.1 ht.1 hO hST hTS hW hV hD hE
    hx.1 hx.2 hxt
  obtain ⟨b, hb, hbx, hbc⟩ := exists_parent_cluster hS hT hs.1 ht.1 hO hST hTS hW hV hD' hE
    hx.1 hx.2 hxt
  refine ⟨V, t, E, hV, hE, a, b, ha, hb, ?_, hax, hbx⟩
  rintro rfl
  exact datum_not_cong W (hac.symm.trans hbc)

end CriticalFK.P1087
