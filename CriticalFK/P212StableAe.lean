import CriticalFK.P212Stable
import CriticalFK.P212Marks
import CriticalFK.P211Fixed
import CriticalFK.P214Null

/-! P212: the interior-stabilization clause of P6.7, from the level-line trunk. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint Metric
open scoped Classical
namespace CriticalFK.P212
open S10 P211

/-- The null family read on rational points. -/
def Null' (N : HalfNode) : Prop := ∀ k : ℕ, ∃ M : ℕ, ∀ i, M ≤ i → CellIndex N.domain (HL N) i →
  ∀ m m' : ℕ, rationalPoint m ∈ points (ch N i).domain → rationalPoint m' ∈ points (ch N i).domain →
    dist (rationalPoint m) (rationalPoint m') ≤ 1 / ((k : ℝ) + 1)

theorem Null'.null {N : HalfNode} (h : Null' N) : Null N := by
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨M, hM⟩ := h k
  refine (Set.finite_Iio M).subset fun i ⟨hi, hd⟩ => ?_
  by_contra hiM
  have h1 := hM i (not_lt.1 hiM) hi
  refine absurd hd (not_le.2 (lt_of_le_of_lt ?_ hk))
  rw [diam_closure]
  refine diam_le_of_forall_dist_le (by positivity) fun z hz w hw => ?_
  refine le_of_forall_pos_le_add fun η hη => ?_
  have hd : ∀ v ∈ points (cell N.domain (HL N) i), ∃ m, rationalPoint m ∈ points (cell N.domain (HL N) i) ∧
      dist v (rationalPoint m) < η / 2 := fun v hv => by
    obtain ⟨_, hu, m, rfl⟩ := P202.denseRange_rationalPoint.inter_open_nonempty _
      ((cell N.domain (HL N) i).isOpen.inter (isOpen_ball : IsOpen (ball v (η / 2)))) ⟨v, hv, mem_ball_self (by positivity)⟩
    exact ⟨m, hu.1, by rw [dist_comm]; exact hu.2⟩
  obtain ⟨m, hm, h2⟩ := hd z hz
  obtain ⟨m', hm', h3⟩ := hd w hw
  have h4 := h1 m m' hm hm'
  have h5 := dist_triangle4 z (rationalPoint m) (rationalPoint m') w
  rw [dist_comm (rationalPoint m') w] at h5
  linarith

theorem Null.null' {N : HalfNode} (hb : Bornology.IsBounded (points N.domain)) (h : Null N) : Null' N := by
  intro k
  obtain ⟨M, hM⟩ := (h (1 / ((k : ℝ) + 1)) (by positivity)).bddAbove
  refine ⟨M + 1, fun i hi hc m m' hm hm' => ?_⟩
  by_contra hd
  have := hM ⟨hc, (not_le.1 hd).le.trans (dist_le_diam_of_mem (hb.subset (P202.cell_le' _ _ _)).closure
    (subset_closure hm) (subset_closure hm'))⟩
  omega

theorem meas_null {Ω : Type} [MeasurableSpace Ω] {V : Window} {h : Ω → Fld V} {N : Ω → HalfNode}
    (hs : TwoValuedFamilySpec twoValuedFamily) (hh : Measurable h) (hN : MNode h N) :
    MeasurableSet {ω | Null' (N ω)} := by
  unfold Null'
  simp only [ofPred_forall, ofPred_exists]
  refine .iInter fun k => .iUnion fun M => .iInter fun i => .iInter fun _ => meas_imp (meas_index' hs hh hN i) ?_
  simp only [ofPred_forall]
  exact (.iInter fun m => .iInter fun m' => meas_imp ((P201.meas_mem _).preimage (mnode_ch hs hh hN i).dom)
      (meas_imp ((P201.meas_mem _).preimage (mnode_ch hs hh hN i).dom) (.const _)))

theorem ae_null (h3 : L6_5) {V : Window} (hV : IsJordanWindow V) (d : ℝ) :
    ∀ᵐ k ∂gffLaw V (fun _ => d * heightGap), Null' (rootNode V d k) :=
  (P214.null_children h3.1 h3.2.1 hV d).mono fun _ hk => Null.null' hV.2 hk

theorem next_ch {c : ℝ} {N : HalfNode} (hp : N.present = true) (ha : N.active = true) {j : ℕ}
    (hj : CellIndex N.domain (HL N) j) (h1 : (ch N j).mean ≠ c - 2) (h2 : (ch N j).mean ≠ c + 2) :
    nextHalf c N j = ch N j := by
  have e1 : decide (N.present = true ∧ N.active = true ∧ CellIndex N.domain (HL N) j) = true :=
    decide_eq_true ⟨hp, ha, hj⟩
  have e2 : decide ((N.present = true ∧ N.active = true ∧ CellIndex N.domain (HL N) j) ∧
      (ch N j).mean ≠ c - 2 ∧ (ch N j).mean ≠ c + 2) = true := decide_eq_true ⟨⟨hp, ha, hj⟩, h1, h2⟩
  show (⟨_, _, _, decide (N.present = true ∧ N.active = true ∧ CellIndex N.domain (HL N) j),
    decide ((N.present = true ∧ N.active = true ∧ CellIndex N.domain (HL N) j) ∧
      (ch N j).mean ≠ c - 2 ∧ (ch N j).mean ≠ c + 2)⟩ : HalfNode) = _
  rw [e1, e2]; rfl

/-- The facts of the first two generations hold almost surely. The nodes are read with the stopping
rule of `c + 1/2`, which never stops. -/
theorem ae_gen (h1 : U6_1a) (h2 : U6_2a) (h3 : L6_5) {V : Window} (hV : IsJordanWindow V) (c : ℝ) :
    ∀ᵐ k ∂gffLaw V (fun _ => c * heightGap), Gen (rootNode V c k) := by
  let p : HalfNode → Prop := fun N => Nice N ∧ Null' N
  have hn := ae_all_iff.2 fun a : List ℕ => nodes_all h1 (jordan_cells h3) (c + 1 / 2) p
    (fun Ω _ W h N hh hW hN => (meas_nice h1.1 hh hN hW).inter (meas_null h1.1 hh hN))
    (fun W hW d => (ae_nice h1 h2 h3 hW d).and (ae_null h3 hW d)) a V hV c
  filter_upwards [hn] with k hk
  have g0 : p (rootNode V c k) := hk [] rfl rfl
  have hroot := g0.1.1
  have n1 : ∀ j, CellIndex V (halfLayer V c k) j →
      nextHalf (c + 1 / 2) (rootNode V c k) j = ch (rootNode V c k) j := fun j hj => by
    have hm : (ch (rootNode V c k) j).mean = c - 1 ∨ (ch (rootNode V c k) j).mean = c + 1 := child_mean hroot hj
    exact next_ch rfl rfl hj (by rcases hm with e | e <;> rw [e] <;> intro h <;> linarith)
      (by rcases hm with e | e <;> rw [e] <;> intro h <;> linarith)
  have g1 : ∀ j, CellIndex V (halfLayer V c k) j → p (ch (rootNode V c k) j) := fun j hj => by
    have := hk [j]
    rw [show run (c + 1 / 2) (rootNode V c k) [j] = ch (rootNode V c k) j from n1 j hj] at this
    exact this rfl rfl
  refine ⟨hV.2, g0.1, g0.2.null, fun j hj => ⟨(g1 j hj).1, (g1 j hj).2.null⟩, fun j i hj hi => ?_⟩
  have hm : (ch (rootNode V c k) j).mean = c - 1 ∨ (ch (rootNode V c k) j).mean = c + 1 := child_mean hroot hj
  have hm2 := child_mean (g1 j hj).1.1 hi
  have := hk [j, i]
  rw [show run (c + 1 / 2) (rootNode V c k) [j, i] = ch (ch (rootNode V c k) j) i by
    show nextHalf _ (nextHalf _ _ _) _ = _
    rw [n1 j hj]
    exact next_ch rfl rfl hi (by rcases hm with e | e <;> rcases hm2 with e2 | e2 <;> rw [e2, e] <;> intro h <;> linarith)
      (by rcases hm with e | e <;> rcases hm2 with e2 | e2 <;> rw [e2, e] <;> intro h <;> linarith)] at this
  exact (this rfl rfl).1

attribute [local instance 2000] IGBlueprint.Lib.CurveBorel.sphMetric in
/-- Near a compact set of the disk finitely many lines cover the half-layer. -/
theorem cover_near {x : Sph} {y : ℕ → Sph} {c : ℝ} {h : Fld dWin} (hc : FanCrosscuts dWin (fan dWin c x y h))
    (hT : fanTrace dWin (fan dWin c x y h) = pt '' (halfLayer dWin c h).trace) {L : Set ℂ} (hL : IsCompact L)
    (hLD : L ⊆ D) : ∃ M : ℕ, ∀ z ∈ L, z ∈ (halfLayer dWin c h).trace → ∃ k < M, pt z ∈ (branch dWin c x (y k) h).trace := by
  have F := family_of_fan hc
  have hcont : Continuous (pt : ℂ → Sph) := OnePoint.continuous_coe
  have hloc : ∀ z ∈ L, ∃ M : ℕ, ∃ U ∈ 𝓝[L] z, ∀ w ∈ U, w ∈ (halfLayer dWin c h).trace →
      ∃ k < M, pt w ∈ (branch dWin c x (y k) h).trace := by
    intro z hz
    obtain ⟨r, hr, C, hCf, hC, -, hy⟩ := F.near (z := pt z) ⟨z, pD ▸ hLD hz, rfl⟩
    have hk : ∀ T : Region, ∃ k, T ∈ C → T ⊆ (branch dWin c x (y k) h).trace := by
      intro T
      by_cases hTC : T ∈ C
      · obtain ⟨a, ⟨k, s, t, hs, hst, ht, rfl, -, -, -⟩, rfl⟩ := hC T hTC
        refine ⟨k, fun _ => ?_⟩
        rw [Lib.N15_1.trace_part _ hs hst.le ht]
        exact image_mono (Icc_subset_Icc hs ht)
      · exact ⟨0, fun h => absurd h hTC⟩
    choose κ hκ using hk
    obtain ⟨M, hM⟩ := (hCf.image κ).bddAbove
    refine ⟨M + 1, _, mem_nhdsWithin_of_mem_nhds (hcont.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hr)),
      fun w hw hwA => ?_⟩
    have hwt : pt w ∈ total (onSphere dWin) (fanExcursions dWin (fan dWin c x y h)) := by
      have : pt w ∈ fanTrace dWin (fan dWin c x y h) := hT ▸ ⟨w, hwA, rfl⟩
      exact this
    obtain ⟨T, hTC, hwT⟩ := hy (pt w) hw hwt
    exact ⟨κ T, Nat.lt_succ_of_le (hM (mem_image_of_mem κ hTC)), hκ T hTC hwT⟩
  refine hL.induction_on (p := fun S => ∃ M : ℕ, ∀ z ∈ S, z ∈ (halfLayer dWin c h).trace →
    ∃ k < M, pt z ∈ (branch dWin c x (y k) h).trace) ⟨0, fun z hz => absurd hz (notMem_empty z)⟩ ?_ ?_ ?_
  · exact fun S T hST ⟨M, hM⟩ => ⟨M, fun z hz => hM z (hST hz)⟩
  · rintro S T ⟨M, hM⟩ ⟨M', hM'⟩
    refine ⟨max M M', fun z hz hzA => ?_⟩
    rcases hz with hz | hz
    · obtain ⟨k, hk, h⟩ := hM z hz hzA; exact ⟨k, lt_max_of_lt_left hk, h⟩
    · obtain ⟨k, hk, h⟩ := hM' z hz hzA; exact ⟨k, lt_max_of_lt_right hk, h⟩
  · intro z hz
    obtain ⟨M, U, hU, h⟩ := hloc z hz
    exact ⟨U, hU, M, h⟩

/-- The set found by one line is the full trace of the exploration, up to the circle. -/
theorem found_eq {c : ℝ} {x y : ℂ} {h : Fld dWin} (H : TrunkIdentity c x y h) (d : S04.DiskState) :
    range (fullFanBranch d c x y h).exploration.geometry.full ∪ frontier D =
      found c h (branch dWin c (pt x) (pt y) h) ∪ frontier D := by
  have hfr : frontier (onSphere dWin) = pt '' frontier D := by rw [frontier_onSphere, frontier_D]
  have h1 : pt '' (range (fullFanBranch d c x y h).exploration.geometry.full ∪ frontier D) =
      (branch dWin c (pt x) (pt y) h).trace ∪ (⋃ n ∈ metLoops dWin (fullLayer dWin c h)
        (branch dWin c (pt x) (pt y) h).trace, pt '' frontier (points (cell dWin (fullLayer dWin c h) n))) ∪
          frontier (onSphere dWin) := by
    rw [image_union, ← hfr]; exact H
  rw [hfr] at h1
  ext z
  have h2 := Set.ext_iff.1 h1 (pt z)
  have hm : ∀ S : Set ℂ, pt z ∈ pt '' S ↔ z ∈ S := fun S => OnePoint.coe_injective.mem_set_image
  simp only [hm, mem_union, mem_iUnion] at h2
  simp only [found, mem_union, mem_iUnion, mem_ofPred_eq]
  exact h2

/-- **Interior stabilization**, the first clause of `S10.P6_7_stabilization`. -/
theorem compact_stabilization (h1 : U6_1a) (h2 : U6_2a) (h3 : L6_5) (h4 : LevelLineTrunk) {P : Measure MarkSample}
    (hP : OrdinaryMarks P) (c : ℝ) : ∀ᵐ w ∂P.prod (gffLaw dWin (fun _ => c * heightGap)),
      CompactStabilization w.1.1 c w.1.2.1 w.1.2.2 w.2 := by
  have := hP.1
  have := prob_gff (c * heightGap)
  filter_upwards [fan_marks h3 hP c, trunk_marks h4 hP c, raw_marks hP c,
    Measure.quasiMeasurePreserving_snd.ae (ae_gen h1 h2 h3 round_isJordanWindow c),
    Measure.quasiMeasurePreserving_fst.ae hP.2] with w hF hT hr hG hm K hK hKD
  obtain ⟨⟨d, x, y⟩, h⟩ := w
  dsimp only at hF hT hr hG hm ⊢
  set p := fun j => branch dWin c (pt x) (pt (y j)) h with hp
  have hline : ∀ j, ∀ z ∈ D, pt z ∈ (p j).trace → z ∈ (halfLayer dWin c h).trace := by
    intro j z hz hzp
    have hU : IsOpen (onSphere dWin) := P211.isOpen_onSphere dWin
    have hcirc : ∀ v ∈ S04.boundaryCircle, pt v ∈ frontier (onSphere dWin) := fun v hv => by
      rw [frontier_onSphere]; exact ⟨v, mem_sphere_zero_iff_norm.2 hv, rfl⟩
    obtain ⟨g1, g2, -⟩ := ordinary_marks hm j
    obtain ⟨e, he, hze⟩ := P213.exists_excursion hU (hr j).1 (by
      show (p j).start ∈ _; rw [(hr j).2.1]; exact hcirc _ g1) (by
      show (p j).finish ∈ _; rw [(hr j).2.2.1]; exact hcirc _ g2) (by rw [onSphere_dWin]; exact (hr j).2.2.2) hzp
      ⟨z, pD ▸ hz, rfl⟩
    have h5 : pt z ∈ fanTrace dWin (fan dWin c (pt x) (fun n => pt (y n)) h) :=
      subset_closure (Or.inr (mem_iUnion₂.2 ⟨e, ⟨j, he⟩, hze⟩))
    rw [hF.2.2.2] at h5
    obtain ⟨v, hv, e⟩ := h5
    exact P202.pt_inj e ▸ hv
  have htest : ∀ n, testedFullTrace d c x y h n = closure (frontier D ∪ ⋃ k ∈ Finset.range n, found c h (p k)) := by
    intro n
    unfold testedFullTrace
    congr 1
    ext z
    have := fun j => Set.ext_iff.1 (found_eq (hT j) d) z
    simp only [mem_union, mem_iUnion] at this ⊢
    by_cases hz : z ∈ frontier D
    · simp [hz]
    · simp only [hz, or_false, false_or] at this ⊢
      exact exists_congr fun j => exists_congr fun _ => this j
  obtain ⟨M, hM⟩ := drawn_found hG (p := p) (fun L hL hLD => cover_near hF.1 hF.2.2.2 hL hLD) hK hKD
  refine ⟨M, fun n hn => Subset.antisymm (fun z ⟨hz, hzK⟩ => ⟨?_, hzK⟩) fun z hz => ⟨?_, hz.2⟩⟩
  · rw [htest] at hz
    refine closure_minimal (union_subset ?_ (iUnion₂_subset fun k _ => ?_)) isClosed_closure hz
    · rw [← pD]; exact subset_union_left.trans subset_closure
    · exact found_drawn hG (hline k) (hr k).2.2.2
  · rw [htest]
    refine closure_mono (union_subset_union_right _ ?_) (hM hz)
    exact iUnion₂_subset fun k hk => subset_iUnion₂_of_subset k
      (Finset.mem_range.2 (lt_of_lt_of_le (Finset.mem_range.1 hk) hn)) Subset.rfl

end CriticalFK.P212
