import CriticalFK.P231BranchGood
import CriticalFK.P231FieldGood
import CriticalFK.P157Marks
import CriticalFK.P11SampleFacts

/-! P231: **every node of the jump tree is good**, for a root of random length. This is the almost sure input of `P231TreeSame`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P231
open S05 (MarkedD PinchDisk)
open S07 (LaunchState Node freshMarked freshTreeUniforms cutReadout)

/-! ## The nodes, last label last -/

/-- The child of a node. -/
def nextState (u : Node → ℝ) (v : Node) (o : Option LaunchState) (k : ℕ) : Option LaunchState :=
  match o with
  | none => none
  | some st => match S11.jumpChild st.branch k with
    | none => none
    | some ch => some (S44.childLaunch st ch (u (v ++ [k])))

theorem descend_snoc (u : Node → ℝ) (a : Node) (k : ℕ) : ∀ (v : Node) (o : Option LaunchState),
    launchDescend u v o (a ++ [k]) = nextState u (v ++ a) (launchDescend u v o a) k := by
  induction a with
  | nil =>
    intro v o
    cases o with
    | none => rfl
    | some st =>
      simp only [List.nil_append, List.append_nil, launchDescend, S44.launchDescend, nextState]
      cases S11.jumpChild st.branch k <;> simp [launchDescend, S44.launchDescend]
  | cons j a ih =>
    intro v o
    cases o with
    | none => rfl
    | some st =>
      simp only [List.cons_append, launchDescend, S44.launchDescend]
      cases h : S11.jumpChild st.branch j with
      | none => rfl
      | some ch => simp only [ih]; simp [List.append_assoc]

/-- The shape of a launch of the tree. -/
structure Shaped (st : LaunchState) (e : S05.D) (r : ℝ) : Prop where
  branch : st.branch = S44.branchInField (freshMarked e r) st.constant st.auxiliary

theorem jumpChild_offspring {b : S07.CriticalBranch} {k : ℕ} {ch : PinchDisk S05.D} (h : S11.jumpChild b k = some ch) :
    ∃ n, b.exploration.offspring n = some ch := by
  unfold S11.jumpChild at h
  obtain ⟨n, -, hn⟩ := Option.bind_eq_some_iff.1 h
  exact ⟨n, hn⟩

/-- Every node has the shape of a launch at a regular disk, if the root and all cut disks of the nodes are regular. -/
theorem node_shape {c : ℝ} {w : (S05.D × Fld dWin) × (Node → ℝ)} (h0 : RootOK w.1.1)
    (h1 : ∀ a st, nodeAt c a w = some st → ∀ n ch, st.branch.exploration.offspring n = some ch → RootOK ch.disk) (a : Node) :
    ∀ st, nodeAt c a w = some st → ∃ e, RootOK e ∧ Shaped st e (w.2 a) := by
  rcases List.eq_nil_or_concat a with h | ⟨b, k, h⟩
  · subst h
    intro st hst
    have e : S44.initialLaunch (freshMarked w.1.1 (w.2 [])) c w.1.2 = st := Option.some.inj hst
    subst e
    exact ⟨_, h0, ⟨rfl⟩⟩
  · have h2 : a = b ++ [k] := by simpa using h
    subst h2
    intro st hst
    unfold nodeAt launchStates at hst
    rw [descend_snoc] at hst
    cases hb : nodeAt c b w with
    | none =>
      unfold nodeAt launchStates at hb
      rw [hb] at hst; exact absurd hst (by simp [nextState])
    | some st' =>
      have hb' := hb
      unfold nodeAt launchStates at hb'
      rw [hb'] at hst
      simp only [nextState, List.nil_append] at hst
      cases hk : S11.jumpChild st'.branch k with
      | none => rw [hk] at hst; exact absurd hst (by simp)
      | some ch =>
        rw [hk] at hst
        have e := Option.some.inj hst
        subst e
        obtain ⟨n, hn⟩ := jumpChild_offspring hk
        exact ⟨ch.disk, h1 b st' hb n ch hn, ⟨rfl⟩⟩

theorem fresh_marks {e : S05.D} (h : RootOK e) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : P112.Marks (freshMarked e r) := by
  obtain ⟨s, hs, H⟩ := h.len
  refine ⟨h.root, P91.label_mem _ h.root r, fun he => ?_⟩
  have h1 := P91.turn_label hs H h.root ⟨hr.1.le, hr.2⟩
  have h2 : S04.boundaryLabel e.1.2.2 e.2 r = e.2 := he.symm
  rw [h2] at h1
  have h0 : S04.turn e.2 e.2 = 0 := by
    unfold S04.turn; rw [div_self (fun h' => by have := h.root; rw [h', norm_zero] at this; exact zero_ne_one this)]; simp
  rw [h0, P91.cdf_zero] at h1
  exact hr.1.ne h1

/-- **One node**, from the facts which hold almost surely. -/
theorem good_state {st : LaunchState} {e : S05.D} {r : ℝ} (hs : Shaped st e r) (he : RootOK e) (hr : r ∈ Ioo (0 : ℝ) 1)
    (hf : S44.GoodMarks st.branch.parent.disk.2 st.branch.parent.target →
      GoodField (S44.chordField st.constant st.branch.parent.disk.2 st.branch.parent.target st.auxiliary))
    (hj : S07.MatchedJumps st.branch) (hS : ∀ d g, st.branch = cutReadout 2 (d, g) → P100.Fine2 g → Sound d g)
    (hc : ∀ j ch, st.branch.exploration.offspring j = some ch → S44.inheritedConstant st ch = S44.cutConst st.constant ch) :
    GoodState st := by
  obtain ⟨b, J, c, F⟩ := st
  have hb : b = S44.branchInField (freshMarked e r) c J := hs.branch
  subst hb
  have hm : P112.Marks (freshMarked e r) := fresh_marks he hr
  have hg : GoodField (S44.chordField c e.2 (S04.boundaryLabel e.1.2.2 e.2 r) J) := hf hm
  have eg := S44.geometry_eq c e.2 (S04.boundaryLabel e.1.2.2 e.2 r) J hm
  refine ⟨hm, he.intr, he.len, hg.scale, ?_, hS _ _ rfl ?_, hj, fun j ch h => hc j ch h⟩
  · show Proper (S44.signedExploration c e.2 (S04.boundaryLabel e.1.2.2 e.2 r) J).geometry
    rw [eg]; exact hg.proper
  · show P100.Fine2 (S44.signedExploration c e.2 (S04.boundaryLabel e.1.2.2 e.2 r) J).geometry
    rw [eg]; exact hg.fine

/-- A shaped node with good marks and field has a regular geometric representation. -/
theorem actual_state {st : LaunchState} {e : S05.D} {r : ℝ}
    (hs : Shaped st e r) (he : RootOK e) (hr : r ∈ Ioo (0 : ℝ) 1)
    (hf : S44.GoodMarks st.branch.parent.disk.2 st.branch.parent.target →
      GoodField (S44.chordField st.constant st.branch.parent.disk.2 st.branch.parent.target st.auxiliary)) :
    ∃ d g, st.branch = cutReadout 2 (d, g) ∧ P112.Marks d ∧ P100.Fine2 g := by
  obtain ⟨b, J, c, F⟩ := st
  have hb : b = S44.branchInField (freshMarked e r) c J := hs.branch
  subst hb
  have hm : P112.Marks (freshMarked e r) := fresh_marks he hr
  have hg : GoodField (S44.chordField c e.2 (S04.boundaryLabel e.1.2.2 e.2 r) J) := hf hm
  refine ⟨freshMarked e r, (S44.signedExploration c e.2 (S04.boundaryLabel e.1.2.2 e.2 r) J).geometry,
    rfl, hm, ?_⟩
  rw [S44.geometry_eq c e.2 (S04.boundaryLabel e.1.2.2 e.2 r) J hm]
  exact hg.fine

/-! ## The almost sure facts -/

theorem ae_uniforms : ∀ᵐ U ∂freshTreeUniforms, ∀ v, U v ∈ Ioo (0 : ℝ) 1 := by
  have hu : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  refine ae_all_iff.2 fun v => ?_
  have h := (measurePreserving_eval_infinitePi (fun _ : Node => volume.restrict (Ioo (0 : ℝ) 1)) v).quasiMeasurePreserving
  exact h.ae (ae_restrict_mem measurableSet_Ioo)

theorem rootLaw_prob (hL : S04.L4_4_limit) {ρ : Measure ℝ} (hρ : LengthLaw ρ) : IsProbabilityMeasure (ρ.bind (S05.K 2)) := by
  have := hρ.1
  have hK : Measurable (S05.K 2) := P101.measurable_K (Or.inr rfl)
  refine ⟨?_⟩
  rw [Measure.bind_apply MeasurableSet.univ hK.aemeasurable, lintegral_congr_ae (g := fun _ => 1)
    (hρ.2.mono fun l hl => (P101.K_prob hL (Or.inr rfl) hl).measure_univ)]
  simp

theorem fld_prob (c : ℝ) : IsProbabilityMeasure (gffLaw dWin fun _ => c) :=
  P201.gff_prob (U := dWin) (by rw [P131.points_dWin]; exact Metric.isBounded_ball) c

theorem ae_treeRoot (hL : S04.L4_4_limit) (hI : S04.U4_3_intrinsic_version) {ρ : Measure ℝ} (hρ : LengthLaw ρ) (c : ℝ) :
    ∀ᵐ w ∂treeMix ρ c, RootOK w.1.1 ∧ ∀ v, w.2 v ∈ Ioo (0 : ℝ) 1 := by
  have := rootLaw_prob hL hρ
  have := fld_prob c
  have := P157.tree_prob
  have hK : Measurable (S05.K 2) := P101.measurable_K (Or.inr rfl)
  have h1 : ∀ᵐ d ∂ρ.bind (S05.K 2), RootOK d :=
    P11.ae_bind_of_measurable hK.aemeasurable measurableSet_rootOK (hρ.2.mono fun l hl => ae_K hL hI hl)
  have h2 : ∀ᵐ x ∂rootMix ρ c, RootOK x.1 := Measure.quasiMeasurePreserving_fst.ae h1
  exact (Measure.quasiMeasurePreserving_fst.ae h2).and (Measure.quasiMeasurePreserving_snd.ae ae_uniforms)

/-- **Every node of the tree is good.** -/
theorem ae_nodes (hc : S44.R_jumpNodes) (hL : S04.L4_4_limit) (hI : S04.U4_3_intrinsic_version) (h1 : S10.U6_1a) (ht : S44.Q13_trunk)
    (he : S44.CritMap_exists) (hu : S44.TourUnique) (hq : S44.Q13_transport) {ρ : Measure ℝ} (hρ : LengthLaw ρ) (c : ℝ) :
    ∀ᵐ w ∂treeMix ρ c, (∀ v, w.2 v ∈ Ioo (0 : ℝ) 1) ∧ ∀ a st, nodeAt c a w = some st → GoodState st := by
  obtain ⟨c1, c2, c3⟩ := hc ρ hρ c
  obtain ⟨R, hR, hR1, hR2⟩ := exists_goodQuad h1 ht he hu hq
  have := rootLaw_prob hL hρ
  have := fld_prob c
  have := P157.tree_prob
  have hprob : IsProbabilityMeasure (treeMix ρ c) := by
    unfold treeMix rootMix
    infer_instance
  have : IsProbabilityMeasure (S44.treeMix ρ c) := hprob
  have hchildren : ∀ᵐ w ∂treeMix ρ c, ∀ a st, nodeAt c a w = some st →
      ∀ n ch, st.branch.exploration.offspring n = some ch → RootOK ch.disk := by
    have hh : ∀ᵐ w ∂treeMix ρ c, ∀ a : Node, (nodeAt c a w).isSome →
        ∀ n ch, (nodeBranch c a w).exploration.offspring n = some ch → RootOK ch.disk := by
      refine ae_all_iff.2 fun a => ?_
      obtain ⟨m1, m2, m3, m4⟩ := c1 a
      apply ae_imp_of_ae_restrict
      have hk := ae_child_test m1 m3 (m2.mono fun _ h => h.1)
        measurable_okTest okTest_invariant okTest_le fun l hl => okTest_K hL hI hl
      exact hk.mono fun w hw n ch hch => okTest_zero.1 (hw n ch hch)
    exact hh.mono fun w hw a st hst => by
      have h := hw a (by rw [hst]; rfl)
      simpa only [nodeBranch, hst] using h
  have hactual : ∀ᵐ w ∂treeMix ρ c, ∀ a st, nodeAt c a w = some st →
      ∃ d g, st.branch = cutReadout 2 (d, g) ∧ P112.Marks d ∧ P100.Fine2 g := by
    filter_upwards [ae_treeRoot hL hI hρ c, hchildren, c2 R hR hR1] with w hw hk hf
    intro a st hst
    obtain ⟨e, he, hs⟩ := node_shape hw.1 hk a st hst
    exact actual_state hs he (hw.2 a) (fun hg => hR2 _ _ _ _ hg (hf a st hst))
  have h2 : ∀ᵐ w ∂treeMix ρ c, ∀ a : Node, (nodeAt c a w).isSome → S07.MatchedJumps (nodeBranch c a w) ∧
      (∀ n ch, (nodeBranch c a w).exploration.offspring n = some ch → RootOK ch.disk) ∧
      ∀ d g, nodeBranch c a w = cutReadout 2 (d, g) → P100.Fine2 g → Sound d g := by
    refine ae_all_iff.2 fun a => ?_
    obtain ⟨m1, m2, m3, m4⟩ := c1 a
    apply ae_imp_of_ae_restrict
    apply ae_branch hL hI m1 m2 m3 m4
    filter_upwards [ae_restrict_of_ae hactual, m2] with w hw hm
    change ∃ d g, nodeBranch c a w = cutReadout 2 (d, g) ∧ P112.Marks d ∧ P100.Fine2 g
    cases hst : nodeAt c a w with
    | none =>
      have hz : 0 < (nodeBranch c a w).exploration.lifetime := hm.2.1
      simp only [nodeBranch, hst] at hz
      exact (lt_irrefl (0 : ℝ≥0∞) hz).elim
    | some st =>
      simpa only [nodeBranch, hst] using hw a st hst
  filter_upwards [ae_treeRoot hL hI hρ c, h2, c2 R hR hR1, c3] with w a b d f
  have hn : ∀ v st, nodeAt c v w = some st → S07.MatchedJumps st.branch ∧
      (∀ n ch, st.branch.exploration.offspring n = some ch → RootOK ch.disk) ∧
      ∀ d g, st.branch = cutReadout 2 (d, g) → P100.Fine2 g → Sound d g := fun v st hst => by
    have h3 := b v (by rw [hst]; rfl)
    have h4 : nodeBranch c v w = st.branch := by unfold nodeBranch; rw [hst]
    rwa [h4] at h3
  refine ⟨a.2, fun v st hst => ?_⟩
  obtain ⟨e, h5, h6⟩ := node_shape a.1 (fun v st hst => (hn v st hst).2.1) v st hst
  exact good_state h6 h5 (a.2 v) (fun hg => hR2 _ _ _ _ hg (d v st hst)) (hn v st hst).1 (hn v st hst).2.2 (f v st hst)

end CriticalFK.P231
