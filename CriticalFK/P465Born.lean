import CriticalFK.P465Null
import CriticalFK.P212Birth
import CriticalFK.P100Flip

/-! P465: **a region which has been cut off is a cell of the revealed layer at every later time, with the label `cutConst`.** Deterministic. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P465
open S44 S10
open S07 (geometricMarks CompletedPositive)
open S05 (parentTrace targetComponent birthTime bornRegion firstProbe componentChart rawCut isPositiveBirth birthSide)

variable {h : HField} {g : S05.Geometry} {x y : ℂ} {a b s T : ℝ≥0} {i : ℕ} {ch : S05.PinchDisk S05.D}

/-! ## Loops in the disk -/

/-- A loop traced on `[a,b]`, with its inside `V`, seen in the disk. -/
structure Lp (β : ℝ≥0 → ℂ) (a b : ℝ≥0) (V : Set ℂ) : Prop where
  lt : a < b
  closed : β a = β b
  inj : InjOn β (Ico a b)
  rim : frontier V = β '' Icc a b
  isOpen : IsOpen V
  conn : IsPreconnected V
  ne : V.Nonempty
  inside : closure V ⊆ IGBlueprint.D
  fresh : ∀ t < a, β t ∉ closure V
  outside : IsPreconnected (closure V)ᶜ

theorem Good.lp (G : Good h g) (hd : GoodMarks x y) {j : ℕ} (hj : g.excursion j = some (a, b)) :
    ∃ V, Lp (parentTrace (geometricMarks x y) g) a b V := by
  set β := parentTrace (geometricMarks x y) g with hβ
  obtain ⟨n, hn, T⟩ := G.tour.tours j a b hj
  set M := P110.Mo x (P101.mid x y) with hM
  have hm := P101.mid_im hd.1 hd.2.1 hd.2.2
  have hm1 := P101.mid_norm x y
  have hβM : ∀ t, β t = M (g.full t) := fun t => trace_mo hd G.tame t
  have hc : Continuous β := P103.parentTrace_continuous _ G.tame
  have hcl := (G.nice.clos hn.1).1
  have hbd := (G.nice.clos hn.1).2
  have hin := G.nice.inside n hn.1
  have hH : closure (filling h n) ⊆ {z | 0 < z.im} := by
    rw [hcl]; rintro _ ⟨w, hw, rfl⟩
    exact toHalf_conf.2.mapsTo (by rw [pts]; exact hin hw)
  have hinj : InjOn M {z | 0 ≤ z.im} := P110.mo_inj hd.1 hm1 hm
  have hF0 : filling h n ⊆ {z | 0 < z.im} := subset_closure.trans hH
  have hpos : ∀ {z : ℂ}, 0 < z.im → 0 ≤ z.im := fun h => h.le
  have hFo : IsOpen (filling h n) := open_half (TopologicalSpace.Opens.isOpen _) (subset_closure.trans hin)
  have hcont : ContinuousOn M (closure (filling h n)) := fun z hz =>
    (P110.mo_cont hm (hH hz).le).continuousAt.continuousWithinAt
  have hK : IsCompact (closure (filling h n)) := hbd.isCompact_closure
  set V := M '' filling h n with hV
  have hVo : IsOpen V := by
    refine QuantumZipper.CA.isOpen_image_of_injOn hFo ?_ ?_ ?_ ?_
    · exact fun z hz => (P110.mo_cont hm (hF0 hz).le).differentiableWithinAt
    · exact hinj.mono fun z (hz : z ∈ filling h n) => (show 0 ≤ z.im from (hF0 hz).le)
    · exact hFo
    · exact Subset.rfl
  have hVcl : closure V = M '' closure (filling h n) := by
    refine Subset.antisymm (closure_minimal (image_mono subset_closure) (hK.image_of_continuousOn hcont).isClosed) ?_
    exact hcont.image_closure
  have hsd : M '' closure (filling h n) \ M '' filling h n = M '' (closure (filling h n) \ filling h n) := by
    refine ((hinj.mono fun z (hz : z ∈ closure (filling h n)) => (show 0 ≤ z.im from (hH hz).le)).image_sdiff_subset subset_closure).symm
  have hrim : frontier V = β '' Icc a b := by
    rw [hVo.frontier_eq, hVcl, hsd]
    have e : closure (filling h n) \ filling h n = ring h n := hFo.frontier_eq.symm
    rw [e, ← T.onto, image_image]
    exact image_congr fun t _ => (hβM t).symm
  have hVD : closure V ⊆ IGBlueprint.D := by
    rw [hVcl]; rintro _ ⟨z, hz, rfl⟩
    exact (P110.mo_bij hd.1 hm1 hm).mapsTo (hH hz)
  have hVc : IsPreconnected V := by
    have h1 : IsPreconnected (filling h n) :=
      ((G.nice.conn n hn.1).image _ (toHalf_cont.mono (subset_closure.trans hin))).isPreconnected
    exact h1.image _ (hcont.mono subset_closure)
  have hVne : V.Nonempty := (((G.nice.conn n hn.1).nonempty).image _).image _
  have hclosed : β a = β b := by rw [hβM, hβM, T.closed]
  have hβinj : InjOn β (Ico a b) := fun s hs t ht e => T.once hs ht (by
    rw [hβM, hβM] at e; exact hinj (G.tame.2 s) (G.tame.2 t) e)
  obtain ⟨e, he1, he2⟩ := P212.jordan_homeo hVo hVc hVne (Metric.isBounded_ball.subset (subset_closure.trans hVD))
    (by rw [hrim]; exact P212.tour_jordan hc ⟨T.lt, hclosed, hβinj⟩)
  have hball : e '' Metric.closedBall 0 1 = closure V := by
    rw [closure_eq_self_union_frontier, ← Metric.ball_union_sphere, image_union, he1, he2]
  refine ⟨V, T.lt, hclosed, hβinj, hrim, hVo, hVc, hVne, hVD, fun t ht => ?_, P212.compl_disc e hball⟩
  -- before the tour
  have h1 : ∀ s < a, β s ∉ frontier V := by
    intro s hs hmem
    rw [hrim] at hmem
    obtain ⟨u, hu, e⟩ := hmem
    rw [hβM, hβM] at e
    exact never_before G.nice G.tour ⟨j, hj⟩ hn T hs (hinj (G.tame.2 u) (G.tame.2 s) e ▸ on_ring T hu)
  intro hmem
  have h2 : IsPreconnected (β '' Icc 0 t) := isPreconnected_Icc.image _ hc.continuousOn
  have h3 : β t ∈ V := by
    rw [closure_eq_self_union_frontier] at hmem
    exact hmem.resolve_right (h1 t ht)
  have h0 : ‖β 0‖ = 1 := P112.trace_zero (marks hd) G.tame G.tour.trace.1
  obtain ⟨w, ⟨u, hu, rfl⟩, hw⟩ := P211.meets_frontier h2 hVo ⟨β t, ⟨t, ⟨zero_le, le_rfl⟩, rfl⟩, h3⟩
    ⟨β 0, ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩, fun k => (mem_ball_zero_iff.1 (hVD (subset_closure k))).ne h0⟩
  exact h1 u (hu.2.trans_lt ht) hw

/-! ## A region which is cut off -/

/-- What `rawCut` says. -/
theorem cut_spec (e : rawCut 2 (geometricMarks x y) g i = some ch) :
    let q := S05.rationalPoint i
    let U := bornRegion (geometricMarks x y) g q
    (q ∈ IGBlueprint.D ∧ birthTime (geometricMarks x y) g q < ⊤ ∧ q ∈ U ∧ i = firstProbe U ∧
      U ≠ targetComponent (geometricMarks x y) g (birthTime (geometricMarks x y) g q).toNNReal) ∧
    ch.time = (birthTime (geometricMarks x y) g q).toNNReal ∧ ch.chart = componentChart U ∧
    ch.side = birthSide (geometricMarks x y) g q ∧ ch.positive = decide (isPositiveBirth g (birthTime (geometricMarks x y) g q).toNNReal) := by
  intro q U
  unfold rawCut at e
  simp only at e
  split at e
  · rename_i hh
    obtain rfl := Option.some.inj e
    exact ⟨hh, rfl, rfl, rfl, rfl⟩
  · cases e

theorem cut_born (G : Good h g) (hd : GoodMarks x y) (e : rawCut 2 (geometricMarks x y) g i = some ch) :
    P212.Born (geometricMarks x y) g (bornRegion (geometricMarks x y) g (S05.rationalPoint i)) ch.time := by
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, e1, -, -, -⟩ := cut_spec e
  rw [e1]
  set d := geometricMarks x y
  set q := S05.rationalPoint i
  set U := bornRegion d g q
  set s := (birthTime d g q).toNNReal
  have hc : IGBlueprint.IsComp (IGBlueprint.D \ parentTrace d g '' Icc 0 s) U :=
    ⟨q, connectedComponentIn_nonempty_iff.1 ⟨q, h3⟩, rfl⟩
  have hT := P112.target_spec (marks hd) G.tame s
  refine ⟨by rw [← h4]; exact h2, by rw [← h4], by rw [← h4]; exact h3, by rw [← h4], hc, fun r hr => ?_, ?_⟩
  · refine P212.target_grow (marks hd) G.tame r (P112.comp_conn hc) (fun z hz => ?_) ⟨q, h3, P212.mem_before hr⟩
    have := P112.comp_sub hc hz
    exact ⟨this.1, fun k => this.2 (image_mono (Icc_subset_Icc_right hr.le) k)⟩
  · exact disjoint_left.2 fun z hz hz' => h5 (P112.comp_eq hc hT.1 hz hz')

variable {d : S05.MarkedD} {U : Set ℂ}

/-- The path never comes back to the region. -/
theorem born_free (hd : P112.Marks d) (hg : P106.Gen g) (B : P212.Born d g U s) (t : ℝ≥0) : parentTrace d g t ∉ U := by
  have hUo := P112.comp_open (P104.trace_closed hg.tame s) B.comp
  rcases le_total s t with k | k
  · exact P212.no_return hd hg k hUo B.after
  · exact fun hm => (P112.comp_sub B.comp hm).2 ⟨t, ⟨zero_le, k⟩, rfl⟩

/-- The region is a component at every later time. -/
theorem born_comp (hd : P112.Marks d) (hg : P106.Gen g) (B : P212.Born d g U s) (hT : s ≤ T) {q : ℂ} (hq : q ∈ U) :
    connectedComponentIn (IGBlueprint.D \ parentTrace d g '' Icc 0 T) q = U := by
  have h1 : U ⊆ IGBlueprint.D \ parentTrace d g '' Icc 0 T := fun z hz =>
    ⟨(P112.comp_sub B.comp hz).1, by rintro ⟨t, -, rfl⟩; exact born_free hd hg B t hz⟩
  refine Subset.antisymm ?_ ((P112.comp_conn B.comp).subset_connectedComponentIn hq h1)
  refine P112.comp_max B.comp isPreconnected_connectedComponentIn (fun z hz => ?_) (mem_connectedComponentIn (h1 hq)) hq
  have := connectedComponentIn_subset _ _ hz
  exact ⟨this.1, fun k => this.2 (image_mono (Icc_subset_Icc_right hT) k)⟩

/-- **A region born at the end of a tour is the inside of the loop.** -/
theorem born_loop (hd : P112.Marks d) (hg : P106.Gen g) (B : P212.Born d g U b) {V : Set ℂ} (L : Lp (parentTrace d g) a b V) :
    U = V := by
  set β := parentTrace d g
  have hcl : closure V = V ∪ frontier V := closure_eq_self_union_frontier V
  have hK : IsCompact (closure V) := (Metric.isBounded_ball.subset (subset_closure.trans L.inside)).isCompact_closure
  have hsub : U ⊆ closure V := by
    refine P212.no_split hd hg B L.lt hK L.outside (by rw [← L.rim]; exact frontier_subset_closure) ?_ ?_
    · refine Set.Subsingleton.isPreconnected ?_
      have key : ∀ z ∈ (Metric.sphere (0 : ℂ) 1 ∪ β '' Icc 0 a) ∩ closure V, z = β a := by
        rintro z ⟨hz | ⟨t, ht, rfl⟩, hzV⟩
        · exact absurd (mem_sphere_zero_iff_norm.1 hz) (mem_ball_zero_iff.1 (L.inside hzV)).ne
        · rcases ht.2.eq_or_lt with rfl | k
          · rfl
          · exact absurd hzV (L.fresh t k)
      exact fun z hz w hw => (key z hz).trans (key w hw).symm
    · exact fun k => (mem_ball_zero_iff.1 (L.inside k)).ne hd.2.1
  have hUV : U ⊆ V := fun z hz => by
    have h1 := hsub hz
    rw [hcl, L.rim] at h1
    refine h1.resolve_right ?_
    rintro ⟨t, -, rfl⟩; exact born_free hd hg B t hz
  refine Subset.antisymm hUV ?_
  have hp := B.probe
  refine P112.comp_max B.comp L.conn (fun z hz => ⟨L.inside (subset_closure hz), ?_⟩) (hUV hp) hp
  rintro ⟨t, ht, rfl⟩
  rcases lt_or_ge t a with k | k
  · exact L.fresh t k (subset_closure hz)
  · have h1 : β t ∈ frontier V := by rw [L.rim]; exact ⟨t, ⟨k, ht.2⟩, rfl⟩
    rw [L.isOpen.frontier_eq] at h1
    exact h1.2 hz

/-- **The inside of a loop is born at the end of its tour.** -/
theorem loop_born (hd : P112.Marks d) (hg : P106.Gen g) (B : P212.Born d g U s) {V : Set ℂ} (L : Lp (parentTrace d g) a b V)
    (e : frontier U = parentTrace d g '' Icc a b) : s = b := by
  set β := parentTrace d g with hβ
  have hUo := P112.comp_open (P104.trace_closed hg.tame s) B.comp
  have hUD : U ⊆ IGBlueprint.D := fun z hz => (P112.comp_sub B.comp hz).1
  have hin : frontier U ⊆ IGBlueprint.D := by rw [e, ← L.rim]; exact frontier_subset_closure.trans L.inside
  have h1 : s ≤ b := by
    by_contra hlt
    have hVT := B.before b (not_le.1 hlt)
    have hy : d.2 ∉ closure U := by
      rw [closure_eq_self_union_frontier]
      exact fun k => (mem_ball_zero_iff.1 (k.elim (@hUD _) (@hin _))).ne hd.2.1
    obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 (isClosed_closure (s := U)).isOpen_compl d.2 hy
    obtain ⟨p, hp, hpd⟩ := P212.target_close hd hg.tame b hr
    obtain ⟨w, hw, hwf⟩ := P211.meets_frontier (P112.comp_conn (P112.target_spec hd hg.tame b).1) hUo
      ⟨_, hVT B.probe, B.probe⟩ ⟨p, hp, fun k => hb hpd (subset_closure k)⟩
    rw [e] at hwf
    exact (P212.target_off hd hg.tame b hw).2 (image_mono (Icc_subset_Icc_left zero_le) hwf)
  refine h1.eq_or_lt.resolve_right fun hlt => ?_
  obtain ⟨t, ht1, ht2⟩ := exists_between (max_lt L.lt hlt)
  have hat : a < t := (le_max_left _ _).trans_lt ht1
  have hst : s < t := (le_max_right _ _).trans_lt ht1
  have h2 : β t ∈ frontier U := by rw [e]; exact ⟨t, ⟨hat.le, ht2.le⟩, rfl⟩
  have h3 : β t ∈ β '' Icc 0 s := by
    refine (P112.frontier_rim (isCompact_Icc.image (P103.parentTrace_continuous d hg.tame)) B.comp h2).resolve_left fun k => ?_
    exact (mem_ball_zero_iff.1 (hin h2)).ne (mem_sphere_zero_iff_norm.1 k)
  obtain ⟨t', ht', e'⟩ := h3
  rcases lt_or_ge t' a with k | k
  · refine L.fresh t' k (frontier_subset_closure ?_)
    rw [L.rim, e']; exact ⟨t, ⟨hat.le, ht2.le⟩, rfl⟩
  · have := L.inj ⟨k, ht'.2.trans_lt hlt⟩ ⟨hat.le, ht2⟩ e'
    exact absurd (this ▸ ht'.2) (not_le.2 hst)

/-! ## The cell and its label -/

theorem off_eq {A : Layer} (hA : A.trace = closure (frontier IGBlueprint.D ∪ parentTrace d g '' Icc 0 T)) (hg : P103.Tame g) :
    points dWin \ A.trace = IGBlueprint.D \ parentTrace d g '' Icc 0 T := by
  have hcl : IsClosed (frontier IGBlueprint.D ∪ parentTrace d g '' Icc 0 T) :=
    isClosed_frontier.union (isCompact_Icc.image (P103.parentTrace_continuous _ hg)).isClosed
  rw [hA, hcl.closure_eq, pts]
  have hfr : ∀ z ∈ IGBlueprint.D, z ∉ frontier IGBlueprint.D := fun z hz hz' => by
    rw [IGBlueprint.D, frontier_ball (0 : ℂ) one_ne_zero] at hz'
    exact (mem_ball_zero_iff.1 hz).ne (mem_sphere_zero_iff_norm.1 hz')
  ext z
  exact ⟨fun k => ⟨k.1, fun k' => k.2 (Or.inr k')⟩, fun k => ⟨k.1, fun k' => k'.elim (hfr z k.1) k.2⟩⟩

/-- **The region number `i` is the cell number `i`, with the label `cutConst`.** -/
theorem cut_cell (G : Good h g) (hd : GoodMarks x y) (e : rawCut 2 (geometricMarks x y) g i = some ch) (hT : ch.time ≤ T)
    {A : Layer} (hA : A.trace = closure (frontier IGBlueprint.D ∪ parentTrace (geometricMarks x y) g '' Icc 0 T)) :
    CellIndex dWin A i ∧ points (cell dWin A i) = bornRegion (geometricMarks x y) g (S05.rationalPoint i) ∧
      ch.chart = componentChart (points (cell dWin A i)) := by
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, e1, e2, -, -⟩ := cut_spec e
  have B := cut_born G hd e
  have hg : P106.Gen g := G.tour.fine.gen
  have ho := off_eq hA G.tame
  have hr : rawCell dWin A i = bornRegion (geometricMarks x y) g (S05.rationalPoint i) := by
    unfold rawCell
    rw [ho]; exact born_comp (marks hd) hg B hT h3
  have hc : CellIndex dWin A i := by
    refine ⟨?_, fun m hm => ?_⟩
    · have : (rawCell dWin A i).Nonempty := by rw [hr]; exact ⟨_, h3⟩
      exact connectedComponentIn_nonempty_iff.1 this
    · rw [hr]
      intro k
      have h6 : firstProbe (bornRegion (geometricMarks x y) g (S05.rationalPoint i)) ≤ m := by
        unfold firstProbe
        rw [dite_eq_left ⟨m, k⟩]; exact Nat.find_min' _ k
      rw [← h4] at h6
      exact absurd hm (not_lt.2 h6)
  have hp : points (cell dWin A i) = bornRegion (geometricMarks x y) g (S05.rationalPoint i) := by
    unfold S10.cell
    rw [ite_eq_left hc]
    refine (show points (win (rawCell dWin A i)) = _ from ?_)
    rw [hr]
    refine IsOpen.interior_eq ?_
    exact P112.comp_open (P104.trace_closed G.tame _) B.comp
  exact ⟨hc, hp, by rw [hp, e2]⟩

theorem cut_label (G : Good h g) (hd : GoodMarks x y) (e : rawCut 2 (geometricMarks x y) g i = some ch) (hT : ch.time ≤ T)
    {A : Layer} (hA : A.trace = closure (frontier IGBlueprint.D ∪ parentTrace (geometricMarks x y) g '' Icc 0 T)) {c : ℝ}
    (hL : LabelRule c x y g T A i) : A.label i = cutConst c ch := by
  obtain ⟨-, e1, -, e3, e4⟩ := cut_spec e
  have B := cut_born G hd e
  have hg : P106.Gen g := G.tour.fine.gen
  obtain ⟨-, hp, -⟩ := cut_cell G hd e hT hA
  unfold cutConst
  by_cases hpos : isPositiveBirth g ch.time
  · obtain ⟨j, a, b, hj, hb⟩ := id hpos
    have hj' : g.excursion j = some (a, ch.time) := hb ▸ hj
    obtain ⟨V, L⟩ := G.lp hd hj'
    have hUV := born_loop (marks hd) hg B L
    have hs := P100.side_exc (d := geometricMarks x y) (q := S05.rationalPoint i) G.tour.fine (a := a) (n := j) (by rw [← e1]; exact hj')
    rw [← e3, ← e1] at hs
    have := hL.1 ch.side ⟨j, a, ch.time, hj', hT, by rw [hp, hUV]; exact L.rim, hs⟩
    rw [this, ite_eq_left (show ch.positive = true by rw [e4, ← e1]; exact decide_eq_true hpos)]
  · rw [ite_eq_right (show ¬ ch.positive = true by rw [e4, ← e1]; simpa using hpos)]
    refine hL.2 ?_
    rintro ⟨j, a, b, hj, -, hf⟩
    obtain ⟨V, L⟩ := G.lp hd hj
    rw [hp] at hf
    exact hpos ⟨j, a, b, hj, loop_born (marks hd) hg B L hf⟩

end CriticalFK.P465
