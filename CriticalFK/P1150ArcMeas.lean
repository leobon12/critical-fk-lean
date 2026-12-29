import CriticalFK.P1150Arc
import MoT.S05M2

/-! The arc code of two random windows is Borel, when the second window
stays in a fixed bounded set. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint Metric
open scoped Classical ENNReal
namespace CriticalFK.P1150
open S10 P801

theorem meas_hit (O : Set ℂ) (hO : IsOpen O) :
    MeasurableSet {W : Window | (O \ points W).Nonempty} :=
  MeasurableSpace.measurableSet_generateFrom ⟨O, hO, rfl⟩

theorem meas_point (z : ℂ) : MeasurableSet {W : Window | z ∈ points W} := by
  have h := MoT.S05M2.meas_ball (U := fun W : Window => W) measurable_id z 0
  simpa only [closedBall_zero, singleton_subset_iff] using h

theorem frontier_hit {E Q : Window} : (frontier (points E) ∩ points Q).Nonempty ↔
    ∃ (q : ℚ × ℚ) (r : ℚ) (p : ℚ × ℚ), closedBall (MoT.S05M2.rpt q) (r : ℝ) ⊆ points Q ∧
      MoT.S05M2.rpt p ∈ ball (MoT.S05M2.rpt q) (r : ℝ) ∧ MoT.S05M2.rpt p ∈ points E ∧
      (ball (MoT.S05M2.rpt q) (r : ℝ) \ points E).Nonempty := by
  constructor
  · rintro ⟨x, hx, hxQ⟩
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 Q.isOpen x hxQ
    obtain ⟨r, hr0, hr⟩ := exists_rat_btwn (show (0 : ℝ) < ε / 2 by positivity)
    obtain ⟨q, hq⟩ := P223.dense_rpt'.exists_dist_lt x hr0
    have hsub : closedBall (MoT.S05M2.rpt q) (r : ℝ) ⊆ points Q := fun y hy => hb (by
      have h1 : dist y (MoT.S05M2.rpt q) ≤ r := hy
      rw [mem_ball]
      calc dist y x ≤ dist y (MoT.S05M2.rpt q) + dist (MoT.S05M2.rpt q) x := dist_triangle _ _ _
        _ < ε := by rw [dist_comm (MoT.S05M2.rpt q) x]; linarith)
    have hxb : x ∈ ball (MoT.S05M2.rpt q) (r : ℝ) := hq
    obtain ⟨y, hy⟩ := mem_closure_iff.1 hx.1 _ isOpen_ball hxb
    obtain ⟨p, hp⟩ := P223.dense_rpt'.exists_mem_open (isOpen_ball.inter E.isOpen) ⟨y, hy⟩
    refine ⟨q, r, p, hsub, hp.1, hp.2, x, hxb, fun h => ?_⟩
    exact hx.2 (E.isOpen.interior_eq.symm ▸ h)
  · rintro ⟨q, r, p, hs, hp, hpE, y, hy, hyE⟩
    have hc : IsPreconnected (ball (MoT.S05M2.rpt q) (r : ℝ)) :=
      (convex_ball _ _).isPreconnected
    by_contra hn
    have hd : ∀ x ∈ ball (MoT.S05M2.rpt q) (r : ℝ), x ∉ frontier (points E) := fun x hx hf =>
      hn ⟨x, hf, hs (ball_subset_closedBall hx)⟩
    have hsub := hc.subset_left_of_subset_union E.isOpen isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_left subset_closure)
      (fun x hx => by
        by_cases h : x ∈ points E
        · exact Or.inl h
        · exact Or.inr fun hcl => hd x hx ⟨hcl, fun hi => h (interior_subset hi)⟩)
      ⟨_, hp, hpE⟩
    exact hyE (hsub hy)

theorem frontier_leave {E Q : Window} (hb : Bornology.IsBounded (points E)) :
    (frontier (points E) \ points Q).Nonempty ↔
    ∀ n : ℕ, ∃ p : ℚ × ℚ, MoT.S05M2.rpt p ∈ points E ∧
      (ball (MoT.S05M2.rpt p) (1 / ((n : ℝ) + 1)) \ points (E ⊔ Q)).Nonempty := by
  have hu : ∀ x, x ∈ points (E ⊔ Q) ↔ x ∈ points E ∨ x ∈ points Q := fun x => Iff.rfl
  constructor
  · rintro ⟨x, hx, hxQ⟩ n
    obtain ⟨y, hy⟩ := mem_closure_iff.1 hx.1 (ball x (1 / ((n : ℝ) + 1))) isOpen_ball
      (mem_ball_self Nat.one_div_pos_of_nat)
    obtain ⟨p, hp⟩ := P223.dense_rpt'.exists_mem_open (isOpen_ball.inter E.isOpen) ⟨y, hy⟩
    refine ⟨p, hp.2, x, ?_, fun h => ?_⟩
    · rw [mem_ball, dist_comm]; exact hp.1
    · rcases (hu x).1 h with h | h
      · exact hx.2 (E.isOpen.interior_eq.symm ▸ h)
      · exact hxQ h
  · intro h
    choose p hp x hx hxn using h
    have hbc := hb.isCompact_closure
    obtain ⟨y, hy, φ, hφ, hlim⟩ := hbc.tendsto_subseq fun n => subset_closure (hp n)
    have hd : Tendsto (fun n => dist (x (φ n)) (MoT.S05M2.rpt (p (φ n)))) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ => dist_nonneg) (fun n => (mem_ball.1 (hx (φ n))).le) ?_
      exact tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
    have hx' : Tendsto (fun n => x (φ n)) atTop (𝓝 y) :=
      (tendsto_iff_of_dist hd).2 hlim
    have hn : y ∉ points (E ⊔ Q) :=
      (E ⊔ Q).isOpen.isClosed_compl.mem_of_tendsto hx' (Eventually.of_forall fun n => hxn _)
    refine ⟨y, ⟨hy, fun h => hn ((hu y).2 (Or.inl (interior_subset h)))⟩,
      fun h => hn ((hu y).2 (Or.inr h))⟩

theorem measurable_sup_window : Measurable fun q : Window × Window => q.1 ⊔ q.2 := by
  rw [MoT.S05M2.measurable_window_iff]
  intro q r _
  let B : (ℚ × ℚ) × ℚ → Set ℂ := fun i => ball (MoT.S05M2.rpt i.1) (i.2 : ℝ)
  have he : {p : Window × Window | closedBall (MoT.S05M2.rpt q) (r : ℝ) ⊆ points (p.1 ⊔ p.2)} =
      ⋃ F : Finset ((ℚ × ℚ) × ℚ), {p | closedBall (MoT.S05M2.rpt q) (r : ℝ) ⊆ ⋃ i ∈ F, B i} ∩
        ⋂ i ∈ F, ({p | closedBall (MoT.S05M2.rpt i.1) (i.2 : ℝ) ⊆ points p.1} ∪
          {p | closedBall (MoT.S05M2.rpt i.1) (i.2 : ℝ) ⊆ points p.2}) := by
    ext p
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_iInter, mem_union]
    constructor
    · intro h
      have hc : ∀ x ∈ closedBall (MoT.S05M2.rpt q) (r : ℝ), ∃ i : (ℚ × ℚ) × ℚ, x ∈ B i ∧
          (closedBall (MoT.S05M2.rpt i.1) (i.2 : ℝ) ⊆ points p.1 ∨
            closedBall (MoT.S05M2.rpt i.1) (i.2 : ℝ) ⊆ points p.2) := by
        have key : ∀ W : Window, ∀ x ∈ points W, ∃ i : (ℚ × ℚ) × ℚ, x ∈ B i ∧
            closedBall (MoT.S05M2.rpt i.1) (i.2 : ℝ) ⊆ points W := by
          intro W x hx
          obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 W.isOpen x hx
          obtain ⟨s, hs0, hs⟩ := exists_rat_btwn (show (0 : ℝ) < ε / 2 by positivity)
          obtain ⟨a, ha⟩ := P223.dense_rpt'.exists_dist_lt x hs0
          refine ⟨(a, s), ha, fun y hy => hb ?_⟩
          have h1 : dist y (MoT.S05M2.rpt a) ≤ s := hy
          rw [mem_ball]
          calc dist y x ≤ dist y (MoT.S05M2.rpt a) + dist (MoT.S05M2.rpt a) x := dist_triangle _ _ _
            _ < ε := by rw [dist_comm (MoT.S05M2.rpt a) x]; linarith
        intro x hx
        rcases h hx with h' | h'
        · obtain ⟨i, h1, h2⟩ := key _ x h'; exact ⟨i, h1, Or.inl h2⟩
        · obtain ⟨i, h1, h2⟩ := key _ x h'; exact ⟨i, h1, Or.inr h2⟩
      choose! f hf1 hf2 using hc
      obtain ⟨t, ht, htc⟩ := (isCompact_closedBall (MoT.S05M2.rpt q) (r : ℝ)).elim_nhds_subcover
        (fun x => B (f x)) fun x hx => isOpen_ball.mem_nhds (hf1 x hx)
      refine ⟨t.image f, fun x hx => ?_, fun i hi => ?_⟩
      · obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (htc hx)
        exact mem_iUnion₂.2 ⟨f y, Finset.mem_image_of_mem _ hy, hxy⟩
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hi
        exact hf2 y (ht y hy)
    · rintro ⟨F, h1, h2⟩ x hx
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (h1 hx)
      rcases h2 i hi with h | h
      · exact Or.inl (h (ball_subset_closedBall hxi))
      · exact Or.inr (h (ball_subset_closedBall hxi))
  rw [he]
  exact MeasurableSet.iUnion fun F => (MeasurableSet.const _).inter
    (MeasurableSet.biInter F.countable_toSet fun i _ =>
      (MoT.S05M2.meas_ball measurable_fst _ _).union (MoT.S05M2.meas_ball measurable_snd _ _))

/-- The countable form of the arc code. -/
def ArcBorel : Set (Window × Window) :=
  {p | (∃ (q : ℚ × ℚ) (r : ℚ) (a : ℚ × ℚ), closedBall (MoT.S05M2.rpt q) (r : ℝ) ⊆ points p.1 ∧
      MoT.S05M2.rpt a ∈ ball (MoT.S05M2.rpt q) (r : ℝ) ∧ MoT.S05M2.rpt a ∈ points p.2 ∧
      (ball (MoT.S05M2.rpt q) (r : ℝ) \ points p.2).Nonempty) ∧
    ∀ n : ℕ, ∃ a : ℚ × ℚ, MoT.S05M2.rpt a ∈ points p.2 ∧
      (ball (MoT.S05M2.rpt a) (1 / ((n : ℝ) + 1)) \ points (p.2 ⊔ p.1)).Nonempty}

theorem arcBorel_iff {Q E : Window} (hb : Bornology.IsBounded (points E))
    (hE : JordanDisk (onSphere E)) :
    (Q, E) ∈ ArcBorel ↔ ProperBoundaryComponent (onSphere Q) (onSphere E) := by
  rw [arcCode_iff hb hE, ArcCode, frontier_hit, frontier_leave hb]
  rfl

theorem measurableSet_arcBorel : MeasurableSet ArcBorel := by
  have hs : Measurable fun p : Window × Window => p.2 ⊔ p.1 :=
    measurable_sup_window.comp (measurable_snd.prodMk measurable_fst)
  simp only [ArcBorel, ofPred_and, ofPred_exists, ofPred_forall]
  refine MeasurableSet.inter ?_ ?_
  · refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun r => MeasurableSet.iUnion fun a =>
      (MoT.S05M2.meas_ball measurable_fst _ _).inter ((MeasurableSet.const _).inter
        ((measurable_snd (meas_point _)).inter (measurable_snd (meas_hit _ isOpen_ball))))
  · exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun a =>
      (measurable_snd (meas_point _)).inter (hs (meas_hit _ isOpen_ball))

#print axioms arcBorel_iff
#print axioms measurableSet_arcBorel

end CriticalFK.P1150
