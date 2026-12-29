import CriticalFK.P212Birth
import CriticalFK.P212Mesh
import CriticalFK.P114Run

/-! P212: the offspring of the exploration and the cells of the second generation. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint Metric
open scoped Classical NNReal ENNReal
namespace CriticalFK.P212
open P211
open S10 hiding rationalPoint
open S05 hiding D
open P112 (Marks)

section run
variable {d : MarkedD} {g : Geometry}

/-- A born piece is the domain of an offspring. -/
theorem Born.off (hd : Marks d) (hg : P106.Gen g) {C : Set ℂ} {s : ℝ≥0} (B : Born d g C s) :
    ∃ i b, (pinchRun 2 d g).offspring i = some b ∧ childDomain b = C ∧ b.root = parentTrace d g s ∧
      b.positive = decide (isPositiveBirth g s) := by
  have hq : rationalPoint (firstProbe C) ∈ D := (P112.comp_sub B.comp B.probe).1
  have hne : C ≠ targetComponent d g s := fun e => disjoint_left.1 B.after B.probe (e ▸ B.probe)
  have hcond : rationalPoint (firstProbe C) ∈ IGBlueprint.D ∧ birthTime d g (rationalPoint (firstProbe C)) < ⊤ ∧
      rationalPoint (firstProbe C) ∈ bornRegion d g (rationalPoint (firstProbe C)) ∧
      firstProbe C = firstProbe (bornRegion d g (rationalPoint (firstProbe C))) ∧
      bornRegion d g (rationalPoint (firstProbe C)) ≠
        targetComponent d g (birthTime d g (rationalPoint (firstProbe C))).toNNReal := by
    rw [B.region, B.time]; exact ⟨hq, B.fin, B.probe, rfl, hne⟩
  obtain ⟨b', hb', h1, h2, h3⟩ : ∃ b', rawCut 2 d g (firstProbe C) = some b' ∧ b'.chart = componentChart C ∧
      b'.root = parentTrace d g s ∧ b'.positive = decide (isPositiveBirth g s) := by
    unfold rawCut
    dsimp only
    rw [ite_eq_left hcond]
    refine ⟨_, rfl, ?_, ?_, ?_⟩
    · show componentChart (bornRegion d g _) = _; rw [B.region]
    · show parentTrace d g _ = _; rw [B.time]
    · show decide (isPositiveBirth g _) = _; rw [B.time]
  refine ⟨firstProbe C, pinchChild 2 d g b', ?_, ?_, h2, h3⟩
  · show (rawCut 2 d g (firstProbe C)).map _ = _
    rw [hb']; rfl
  · show b'.chart '' D = C
    rw [h1]
    exact (P114.comp_cht hd hg.tame hg.full0 B.comp).bij.image_eq

/-- An offspring is a born piece. -/
theorem off_born (hd : Marks d) (hg : P106.Gen g) {i : ℕ} {b : PinchDisk S05.D}
    (h : (pinchRun 2 d g).offspring i = some b) :
    ∃ s, Born d g (childDomain b) s ∧ b.positive = decide (isPositiveBirth g s) := by
  change (rawCut 2 d g i).map (pinchChild 2 d g) = some b at h
  obtain ⟨b', h1, rfl⟩ := Option.map_eq_some_iff.1 h
  unfold rawCut at h1
  dsimp only at h1
  split_ifs at h1 with h2 h3
  all_goals
    obtain ⟨hq, hfin, hqU, hi, hne⟩ := h2
    set U := bornRegion d g (rationalPoint i) with hU
    set s := (birthTime d g (rationalPoint i)).toNNReal with hs
    have hcomp : IsComp (D \ parentTrace d g '' Icc 0 s) U := by
      have hm : rationalPoint i ∈ D \ parentTrace d g '' Icc 0 s := connectedComponentIn_subset _ _ hqU
      exact ⟨_, hm, rfl⟩
    have hdom : childDomain (pinchChild 2 d g b') = U := by
      rw [← Option.some.inj h1]
      exact (P114.comp_cht hd hg.tame hg.full0 hcomp).bij.image_eq
    refine ⟨s, ?_, by rw [← Option.some.inj h1]; rfl⟩
    rw [hdom]
    refine ⟨by rw [← hi]; exact hfin, by rw [← hi], by rw [← hi]; exact hqU, by rw [← hi], hcomp, fun r hr => ?_, ?_⟩
    · refine target_grow hd hg.tame r (P112.comp_conn hcomp) (fun x hx => ?_) ⟨_, hqU, mem_before hr⟩
      have := P112.comp_sub hcomp hx
      exact ⟨this.1, fun k => this.2 (image_mono (Icc_subset_Icc_right hr.le) k)⟩
    · exact disjoint_left.2 fun x hx hx' => hne (P112.comp_eq hcomp (P112.target_spec hd hg.tame s).1 hx hx')
end run

variable {c : ℝ} {h : Fld dWin}

/-- A connected open set off a set which contains its frontier is a piece. -/
theorem piece_eq {R W : Set ℂ} (hW : IsPreconnected W) (hWo : IsOpen W) (hs : W ⊆ D \ R) (hf : frontier W ⊆ R)
    {z : ℂ} (hz : z ∈ W) : piece R z = W := by
  refine Subset.antisymm (fun w hw => ?_) (piece_max hW hz hs)
  by_contra k
  obtain ⟨u, hu, hu'⟩ := meets_frontier (piece_conn R z) hWo ⟨z, mem_connectedComponentIn (hs hz), hz⟩ ⟨w, hw, k⟩
  exact (piece_sub _ _ hu).2 (hf hu')

section cells
variable (G : P212.Gen (rootNode dWin c h))
include G

/-- The cells of the second generation are off the second drawn layer. -/
theorem grand_off {j i : ℕ} : points (ch (ch (rootNode dWin c h) j) i).domain ⊆ D \ drawnHalfLayers dWin c h 2 := by
  have h1 : points (ch (ch (rootNode dWin c h) j) i).domain ⊆
    points (ch (rootNode dWin c h) j).domain \ (HL (ch (rootNode dWin c h) j)).trace := P214.cell_subset _ _ _
  have h2 : points (ch (rootNode dWin c h) j).domain ⊆ points dWin \ (halfLayer dWin c h).trace := P214.cell_subset _ _ _
  have hD : points (ch (ch (rootNode dWin c h) j) i).domain ⊆ D := fun z hz => pD ▸ (h2 (h1 hz).1).1
  refine fun z hz => ⟨hD hz, ?_⟩
  rw [drawn_two G.nice.1]
  refine disjoint_left.1 (Disjoint.closure_right ?_ (ch (ch (rootNode dWin c h) j) i).domain.isOpen) hz
  refine disjoint_left.2 fun w hw => ?_
  rintro (k | k | k)
  · exact k.2 (by rw [show interior D = D from isOpen_ball.interior_eq]; exact hD hw)
  · exact (h2 (h1 hw).1).2 k
  · obtain ⟨j', hj', k⟩ := mem_iUnion₂.1 k
    by_cases e : j = j'
    · subst e; exact (h1 hw).2 k
    · have h3 := (G.child j' hj').1.1.A.closure k
      exact disjoint_left.1 (closure_disj (ch (rootNode dWin c h) j).domain.isOpen
        (cell_ne dWin (halfLayer dWin c h) e)) (h1 hw).1 h3

/-- The word of a cell of the second generation of mean `c`. -/
theorem word_two {j i : ℕ} (hj : CellIndex dWin (halfLayer dWin c h) j)
    (hi : CellIndex (ch (rootNode dWin c h) j).domain (HL (ch (rootNode dWin c h) j)) i)
    (hm : (ch (ch (rootNode dWin c h) j) i).mean = c) : sweepNode dWin c h [j, i] = ch (ch (rootNode dWin c h) j) i := by
  have hmj : (ch (rootNode dWin c h) j).mean = c - 1 ∨ (ch (rootNode dWin c h) j).mean = c + 1 := child_mean G.nice.1 hj
  have e1 : nextHalf c (rootNode dWin c h) j = ch (rootNode dWin c h) j :=
    next_ch rfl rfl hj (by rcases hmj with e | e <;> rw [e] <;> intro h <;> linarith)
      (by rcases hmj with e | e <;> rw [e] <;> intro h <;> linarith)
  have e2 : nextHalf c (ch (rootNode dWin c h) j) i = ch (ch (rootNode dWin c h) j) i :=
    next_ch rfl rfl hi (by rw [hm]; intro h; linarith) (by rw [hm]; intro h; linarith)
  show nextHalf c (nextHalf c (rootNode dWin c h) j) i = _
  rw [e1, e2]

/-- A return of length two is a cell of the second generation of mean `c`. -/
theorem return_two {a : List ℕ} (ha : a.length = 2) (hR : IsReturn dWin c h a) :
    ∃ j i, CellIndex dWin (halfLayer dWin c h) j ∧
      CellIndex (ch (rootNode dWin c h) j).domain (HL (ch (rootNode dWin c h) j)) i ∧
      (ch (ch (rootNode dWin c h) j) i).mean = c ∧ sweepNode dWin c h a = ch (ch (rootNode dWin c h) j) i := by
  obtain ⟨j, i, rfl⟩ := List.length_eq_two.1 ha
  obtain ⟨-, -, hp, hm⟩ := hR
  have hp' : (nextHalf c (nextHalf c (rootNode dWin c h) j) i).present = true := hp
  have h1 := of_decide_eq_true hp'
  have h2 : CellIndex dWin (halfLayer dWin c h) j := (of_decide_eq_true (h1.1 : (nextHalf c (rootNode dWin c h) j).present = true)).2.2
  have hmj : (ch (rootNode dWin c h) j).mean = c - 1 ∨ (ch (rootNode dWin c h) j).mean = c + 1 := child_mean G.nice.1 h2
  have e1 : nextHalf c (rootNode dWin c h) j = ch (rootNode dWin c h) j :=
    next_ch rfl rfl h2 (by rcases hmj with e | e <;> rw [e] <;> intro h <;> linarith)
      (by rcases hmj with e | e <;> rw [e] <;> intro h <;> linarith)
  have h3 : CellIndex (ch (rootNode dWin c h) j).domain (HL (ch (rootNode dWin c h) j)) i := by
    have := h1.2.2; rw [e1] at this; exact this
  have h4 : (ch (ch (rootNode dWin c h) j) i).mean = c := by
    have h5 : (nextHalf c (nextHalf c (rootNode dWin c h) j) i).mean = c := hm
    rw [e1] at h5; exact h5
  exact ⟨j, i, h2, h3, h4, word_two G h2 h3 h4⟩

/-- A return is no loop of the full layer. -/
theorem return_ne_loop {j i n : ℕ} (hj : CellIndex dWin (halfLayer dWin c h) j)
    (hi : CellIndex (ch (rootNode dWin c h) j).domain (HL (ch (rootNode dWin c h) j)) i)
    (hm : (ch (ch (rootNode dWin c h) j) i).mean = c) (hn : CellIndex dWin (fullLayer dWin c h) n) :
    points (ch (ch (rootNode dWin c h) j) i).domain ≠ points (cell dWin (fullLayer dWin c h) n) := by
  intro e
  obtain ⟨m, hm1, hm2⟩ := in_ret (N := rootNode dWin c h) G.nice.5 G.two' hj hi hm hn e.symm.subset
  have h1 := (G.grand j i hj hi).2 m hm1
  have hm3 : cell dWin (fullLayer dWin c h) n = cell (ch (ch (rootNode dWin c h) j) i).domain (FF (ch (ch (rootNode dWin c h) j) i)) m := hm2
  rw [← hm3, ← e] at h1
  have h2 : IsClopen (points (ch (ch (rootNode dWin c h) j) i).domain) :=
    ⟨isClosed_of_closure_subset h1, (ch (ch (rootNode dWin c h) j) i).domain.isOpen⟩
  rcases isClopen_iff.1 h2 with h3 | h3
  · exact absurd (h3 ▸ cell_nonempty hi : _ ∈ (∅ : Set ℂ)) (notMem_empty _)
  · have : (2 : ℂ) ∈ D := (grand_off G (j := j) (i := i) (h3 ▸ mem_univ _)).1
    have := mem_ball_zero_iff.1 this
    norm_num at this

/-- A connected set off the second drawn layer lies in a cell of the second generation. -/
theorem in_grand {C : Set ℂ} (hC : IsPreconnected C) (hne : C.Nonempty) (hs : C ⊆ D \ drawnHalfLayers dWin c h 2) :
    ∃ j i, CellIndex dWin (halfLayer dWin c h) j ∧
      CellIndex (ch (rootNode dWin c h) j).domain (HL (ch (rootNode dWin c h) j)) i ∧
      C ⊆ points (ch (ch (rootNode dWin c h) j) i).domain := by
  rw [drawn_two G.nice.1] at hs
  obtain ⟨j, hj, h1⟩ := conn_in_cell (V := dWin) (A := halfLayer dWin c h) hne hC fun z hz =>
    ⟨pD.symm ▸ (hs hz).1, fun k => (hs hz).2 (subset_closure (Or.inr (Or.inl k)))⟩
  obtain ⟨i, hi, h2⟩ := conn_in_cell (V := (ch (rootNode dWin c h) j).domain) (A := HL (ch (rootNode dWin c h) j)) hne hC
    fun z hz => ⟨h1 hz, fun k => (hs hz).2 (subset_closure (Or.inr (Or.inr (mem_iUnion₂.2 ⟨j, hj, k⟩))))⟩
  exact ⟨j, i, hj, hi, h2⟩
end cells

/-- A domain which contains the disk near a point of the circle has target intervals. -/
theorem arc_of_ball {x v : ℂ} (hx : ‖x‖ = 1) (hv : ‖v‖ = 1) {r : ℝ} (hr : 0 < r) {C : Set ℂ} (hCD : C ⊆ D)
    (h : ball v r ∩ D ⊆ C) : (originalTargets x C).Nonempty := by
  have hv' : v ∈ S04.boundaryCircle := hv
  have hx' : x ∈ S04.boundaryCircle := hx
  set a := S04.turn x v with ha
  have hav : S04.circleFrom x a = v := P91.circleFrom_turn hx' hv'
  have ha01 := P91.turn_mem x v
  have hc : Continuous (S04.circleFrom x) := by unfold S04.circleFrom; fun_prop
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 ((isOpen_ball : IsOpen (ball v r)).preimage hc) a (by
    show S04.circleFrom x a ∈ ball v r; rw [hav]; exact mem_ball_self hr)
  set b := min (a + δ) 1 with hbd
  have hab : a < b := lt_min (by linarith) ha01.2
  have hsub : S04.circleFrom x '' Ioo a b ⊆ frontier C := by
    rintro _ ⟨t, ht, rfl⟩
    have h1 : S04.circleFrom x t ∈ ball v r := hb (by
      rw [mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1, ht.2, min_le_left (a + δ) 1])
    have h2 : ‖S04.circleFrom x t‖ = 1 := P91.circleFrom_mem hx' t
    refine ⟨closure_mono h ?_, fun k => ?_⟩
    · refine isOpen_ball.inter_closure ⟨h1, ?_⟩
      show _ ∈ closure (ball (0 : ℂ) 1)
      rw [closure_ball _ one_ne_zero, mem_closedBall_zero_iff, h2]
    · have := mem_ball_zero_iff.1 (hCD (interior_subset k)); linarith
  exact ⟨_, a, b, ha01.1, hab, min_le_right _ _, mem_image_of_mem _ ⟨(by linarith : a < (a + b) / 2), by linarith⟩, hsub⟩

/-- A domain which stays in the disk has no target interval. -/
theorem no_arc {x : ℂ} (hx : ‖x‖ = 1) {C : Set ℂ} (h : closure C ⊆ D) : originalTargets x C = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro z ⟨a, b, -, -, -, hz, hsub⟩
  have h1 := mem_ball_zero_iff.1 (h (frontier_subset_closure (hsub hz)))
  obtain ⟨t, -, rfl⟩ := hz
  have h2 : ‖S04.circleFrom x t‖ = 1 := P91.circleFrom_mem hx t
  linarith

end CriticalFK.P212
