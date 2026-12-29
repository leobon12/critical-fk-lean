import CriticalFK.P212Capture
import CriticalFK.P472Curve
import CriticalFK.P472Ends

/-! P1905, part 3: one line. The exploration leaves the circle in every interval of times; its visits of the circle are visits of the trunk; a piece which
another line enters contains the disk near the end of this line. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint Metric
open scoped Classical NNReal ENNReal
namespace CriticalFK.P1905
open P212 P211
open S10 hiding rationalPoint
open S05 hiding D
open P112 (Marks)

section run
variable {d : MarkedD} {g : Geometry}

/-- The exploration is in the open disk at some time of every interval. -/
theorem leaves (hd : Marks d) (hg : P106.Gen g) {s u : ℝ≥0} (hsu : s < u) : ∃ r ∈ Ioc s u, parentTrace d g r ∈ D := by
  by_contra k
  push Not at k
  have h1 : targetComponent d g s = targetComponent d g u := by
    refine Subset.antisymm ?_ (P103.target_antitone d g hsu.le)
    obtain ⟨e, he, -⟩ := target_close hd hg.tame u one_pos
    refine target_grow hd hg.tame u (P112.comp_conn (P112.target_spec hd hg.tame s).1) (fun z hz => ?_) ⟨e, P103.target_antitone d g hsu.le he, he⟩
    have h2 := target_off hd hg.tame s hz
    refine ⟨h2.1, ?_⟩
    rintro ⟨r, hr, rfl⟩
    rcases le_or_gt r s with h | h
    · exact h2.2 ⟨r, ⟨zero_le, h⟩, rfl⟩
    · exact k r ⟨h, hr.2⟩ h2.1
  rw [P114.target_ma hd hg, P114.target_ma hd hg] at h1
  have hH : ∀ r, P106.dom g r ⊆ {z : ℂ | 0 ≤ z.im} := fun r z hz => (show 0 < z.im from hz.1).le
  exact dom_ne hg hsu ((P114.ma_inj hd).image_eq_image_iff (hH s) (hH u) |>.1 h1)

/-- A visit of the circle is a visit of the trunk, if all loops are in the open disk. -/
theorem on_trunk {H : HField} (S : P472.Smp H d g) (hl : ∀ n a b, g.excursion n = some (a, b) → ∀ r ∈ Icc a b, parentTrace d g r ∈ D) {s : ℝ≥0}
    (hs : parentTrace d g s ∉ D) : ∃ t : ℝ≥0, (t : ℝ≥0∞) < (S07.branchPath (S07.cutReadout 2 (d, g))).1 ∧
      S07.completedTrunk (S07.cutReadout 2 (d, g)) t = parentTrace d g s := by
  have hq : ∀ r, s < r → quantumClock 2 d g s < quantumClock 2 d g r := by
    intro r hr
    refine lt_of_le_of_ne (S.mono hr.le) fun k => ?_
    obtain ⟨j, a, b, e, h1, h2⟩ := S.crit.tour.pause s r hr ((S.eq_iff s r).1 k)
    exact hs (hl j a b e s ⟨h1, hr.le.trans h2⟩)
  refine ⟨(quantumClock 2 d g s).toNNReal, S.lt_dur s, ?_⟩
  rw [S.comp_trunk (S.lt_dur s)]
  congr 1
  unfold completeAt
  rw [S.coe]
  apply le_antisymm
  · exact le_of_forall_gt_imp_ge_of_dense fun r hr => csInf_le (OrderBot.bddBelow _) (hq r hr)
  · refine le_csInf ⟨s + 1, hq _ (lt_add_of_pos_right _ one_pos)⟩ fun r hr => ?_
    by_contra k
    exact absurd (S.mono (not_le.1 k).le) (not_le.2 hr)

end run

variable {c : ℝ} {h : Fld dWin} {y : ℂ} {g : S05.Geometry} {β : ℝ≥0 → ℂ} {q : Curve}

/-- **A piece which another line enters contains the disk near the end of this line.** (The proof of `P212.Tour.enter`, with the point.) -/
theorem enter_at (T : Tour c h y g β q) (H : Loops c h) {p : Curve} (hp : OnLayer c h p) (hq : OnLayer c h q)
    (hs : TargetSeparation dWin p q) (hi : p.Simple) {y' : ℂ} (hy' : ‖y'‖ = 1) (hf : p.finish = pt y')
    {z₀ : ℂ} (hne : ¬ Disjoint (piece (P212.found c h q) z₀) (P212.found c h p)) :
    ∃ r > 0, ball y' r ∩ D ⊆ piece (P212.found c h q) z₀ ∧ Disjoint (ball y' r) (P212.found c h q) := by
  set U := piece (P212.found c h q) z₀ with hU
  have hFc := T.found_closed
  have hUo : IsOpen U := (isOpen_ball.sdiff hFc).connectedComponentIn
  have hUD : U ⊆ D \ P212.found c h q := piece_sub _ _
  have grow : ∀ {C : Set ℂ}, IsPreconnected C → C ⊆ D \ P212.found c h q → (C ∩ U).Nonempty → C ⊆ U := by
    rintro C hC hCs ⟨x, hx, hxU⟩
    rw [hU, piece, connectedComponentIn_eq hxU]
    exact hC.subset_connectedComponentIn hx hCs
  obtain ⟨z, hzU, hzp⟩ := not_disjoint_iff.1 hne
  -- a point of the line itself
  obtain ⟨w₀, hw₀U, hw₀p⟩ : ∃ w ∈ U, pt w ∈ p.trace := by
    rcases hzp with k | k
    · exact ⟨z, hzU, k⟩
    · obtain ⟨n, hn, hzn⟩ := mem_iUnion₂.1 k
      have hnq : n ∉ metLoops dWin (fullLayer dWin c h) q.trace := fun k =>
        (hUD hzU).2 (Or.inr (mem_iUnion₂.2 ⟨n, k, hzn⟩))
      obtain ⟨hn1, _, ⟨w, hw, rfl⟩, hwp⟩ := hn
      exact ⟨w, grow (P211.cell_preconn _ _ _).closure (loop_free hq H hn1 hnq) ⟨z, frontier_subset_closure hzn, hzU⟩
        (frontier_subset_closure hw), hwp⟩
  obtain ⟨t₀, ht₀, e₀⟩ := hw₀p
  have hrun := Lib.N17_2Window.continuous_run p
  have hUb : IsCompact (closure U) :=
    ((isBounded_ball : Bornology.IsBounded (ball (0 : ℂ) 1)).subset (hUD.trans sdiff_subset)).isCompact_closure
  -- the last visit
  have hTc : IsCompact (Icc t₀ 1 ∩ p.run ⁻¹' (pt '' closure U)) :=
    isCompact_Icc.inter_right ((hUb.image cont_pt).isClosed.preimage hrun)
  obtain ⟨t₁, ⟨ht₁, v, hv, ev⟩, hmax⟩ := hTc.exists_isGreatest
    ⟨t₀, ⟨le_rfl, ht₀.2⟩, w₀, subset_closure hw₀U, e₀.symm⟩
  have hvq : pt v ∉ q.trace := by
    rw [ev]
    refine tail_off hp.1 hs hi ht₀.1 ht₁.1 ht₁.2 ?_
    rw [e₀]; exact fun k => (hUD hw₀U).2 (Or.inl k)
  have hvn : ‖v‖ ≤ 1 := norm_le_of_mem hp.1 (by rw [ev]; exact ⟨t₁, ⟨ht₀.1.trans ht₁.1, ht₁.2⟩, rfl⟩)
  -- off the found set the disk near `v` belongs to the piece
  have hoff : v ∉ P212.found c h q → ∃ r > 0, ball v r ∩ D ⊆ U ∧ Disjoint (ball v r) (P212.found c h q) := by
    intro hvF
    obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 hFc.isOpen_compl v hvF
    refine ⟨r, hr, grow ((convex_ball v r).inter (convex_ball 0 1)).isPreconnected (fun x hx => ⟨hx.2, hb hx.1⟩) ?_, disjoint_left.2 fun w hw k => hb hw k⟩
    obtain ⟨x, hx, hxU⟩ := mem_closure_iff.1 hv _ isOpen_ball (mem_ball_self hr)
    exact ⟨x, ⟨hx, (hUD hxU).1⟩, hxU⟩
  have hlater : t₁ < 1 → ∀ O : Set ℂ, IsOpen O → v ∈ O → ∃ t, t₁ < t ∧ t ≤ 1 ∧ p.run t ∈ pt '' O := by
    intro ht₁1 O hO hvO
    have h1 : p.run ⁻¹' (pt '' O) ∈ 𝓝 t₁ := hrun.continuousAt.preimage_mem_nhds
      ((P103.pt_emb.isOpenMap _ hO).mem_nhds ⟨v, hvO, ev⟩)
    obtain ⟨t, ht, ht'⟩ := (((eventually_nhdsWithin_of_eventually_nhds h1).and
      (Ioo_mem_nhdsGT ht₁1)).exists : ∃ t, t ∈ p.run ⁻¹' (pt '' O) ∧ t ∈ Ioo t₁ 1)
    exact ⟨t, ht'.1, ht'.2.le, ht⟩
  have hno : ∀ t, t₁ < t → t ≤ 1 → p.run t ∉ pt '' closure U := fun t h1 h2 h3 =>
    absurd (hmax ⟨⟨ht₁.1.trans h1.le, h2⟩, h3⟩) (not_le.2 h1)
  rcases hvn.lt_or_eq with hlt | heq
  swap
  · have hvF : v ∉ P212.found c h q := by
      rintro (k | k)
      · exact hvq k
      · obtain ⟨n, hn, k⟩ := mem_iUnion₂.1 k
        have := mem_ball_zero_iff.1 (H.ins n hn.1 (frontier_subset_closure k))
        linarith
    obtain ⟨r, hr, h1, h2⟩ := hoff hvF
    have ht : t₁ = 1 := by
      by_contra k
      obtain ⟨t, t1, t2, w, hw, ew⟩ := hlater (lt_of_le_of_ne ht₁.2 k) _ isOpen_ball (mem_ball_self hr)
      refine hno t t1 t2 ⟨w, closure_mono h1 (isOpen_ball.inter_closure ⟨hw, ?_⟩), ew⟩
      show w ∈ closure (ball (0 : ℂ) 1)
      rw [closure_ball _ one_ne_zero]
      exact mem_closedBall_zero_iff.2 (norm_le_of_mem hp.1 (by rw [ew]; exact ⟨t, ⟨ht₀.1.trans (ht₁.1.trans t1.le), t2⟩, rfl⟩))
    have e : v = y' := inj_pt (ev.trans (by rw [ht]; exact hf))
    rw [e] at h1 h2
    exact ⟨r, hr, h1, h2⟩
  exfalso
  have hvD : v ∈ D := mem_ball_zero_iff.2 hlt
  have ht₁1 : t₁ < 1 := by
    refine lt_of_le_of_ne ht₁.2 ?_
    rintro rfl
    have : v = y' := inj_pt (ev.trans hf)
    rw [this, hy'] at hlt; exact lt_irrefl _ hlt
  replace hlater := hlater ht₁1
  have hvF : v ∈ P212.found c h q := by
    by_contra k
    obtain ⟨r, hr, hb, -⟩ := hoff k
    obtain ⟨t, h1, h2, h3⟩ := hlater (ball v r ∩ D) (isOpen_ball.inter isOpen_ball) ⟨mem_ball_self hr, hvD⟩
    exact hno t h1 h2 (image_mono (hb.trans subset_closure) h3)
  obtain ⟨n, hn, hvn'⟩ := mem_iUnion₂.1 (hvF.resolve_left hvq)
  obtain ⟨O, hO, hvO, hOF⟩ := T.near H hn hvn' hvq
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (hO.inter (isOpen_ball : IsOpen (ball (0 : ℂ) 1))) v ⟨hvO, hvD⟩
  obtain ⟨e, he1, he2⟩ := T.jordan hn H
  obtain ⟨O', hO', E, hE, hEb, hEd, hEo, hEc⟩ := outside_near e he1 he2 hvn' hε
  obtain ⟨O₁, hO₁s, hO₁, hvO₁⟩ := _root_.mem_nhds_iff.1 hO'
  -- the piece is not the inside of the loop
  have hUn : Disjoint U (points (cell dWin (fullLayer dWin c h) n)) := by
    refine disjoint_left.2 fun x hx hx' => ?_
    have hsub : U ⊆ points (cell dWin (fullLayer dWin c h) n) := by
      intro w hw
      by_contra k
      obtain ⟨u, hu, hu'⟩ := meets_frontier (piece_conn (P212.found c h q) z₀)
        (cell dWin (fullLayer dWin c h) n).isOpen ⟨x, hx, hx'⟩ ⟨w, hw, k⟩
      exact (hUD hu).2 (Or.inr (mem_iUnion₂.2 ⟨n, hn, hu'⟩))
    exact (P214.cell_subset _ _ _ (hsub hw₀U)).2 (hp.2 w₀ (hUD hw₀U).1 ⟨t₀, ht₀, e₀⟩)
  have hEU : E ⊆ U := by
    refine grow hE (fun x hx => ⟨(hb (hEb hx)).2, fun k =>
      disjoint_left.1 hEd hx (Or.inr (hOF ⟨(hb (hEb hx)).1, k⟩))⟩) ?_
    obtain ⟨x, hx, hxU⟩ := mem_closure_iff.1 hv _ hO₁ hvO₁
    refine ⟨x, hEo ⟨hO₁s hx, ?_⟩, hxU⟩
    rintro (k | k)
    · exact disjoint_left.1 hUn hxU k
    · exact (hUD hxU).2 (Or.inr (mem_iUnion₂.2 ⟨n, hn, k⟩))
  obtain ⟨t, h1, h2, w, hw, ew⟩ := hlater (O₁ ∩ ball v ε) (hO₁.inter isOpen_ball) ⟨hvO₁, mem_ball_self hε⟩
  refine hno t h1 h2 ⟨w, ?_, ew⟩
  by_cases k : w ∈ points (cell dWin (fullLayer dWin c h) n) ∪ frontier (points (cell dWin (fullLayer dWin c h) n))
  · rcases k with k | k
    · refine absurd (hp.2 w (hb hw.2).2 ?_) (P214.cell_subset _ _ _ k).2
      rw [ew]; exact ⟨t, ⟨ht₀.1.trans (ht₁.1.trans h1.le), h2⟩, rfl⟩
    · exact closure_mono hEU (hEc ⟨hO₁s hw.1, k⟩)
  · exact subset_closure (hEU (hEo ⟨hO₁s hw.1, k⟩))

end CriticalFK.P1905
