import CriticalFK.P157Labels
import CriticalFK.P157Base
import CriticalFK.P228Geometry
import CriticalFK.P201Core
import CriticalFK.S44Bridge

/-! P157: almost surely every node has a good boundary measure, two marks and a fair branch. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P157
open S04 S07 P156

variable {c s : ℝ} {Q : Measure Smp}

lemma tree_prob : IsProbabilityMeasure freshTreeUniforms := by
  have hu : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  unfold freshTreeUniforms; infer_instance

lemma rest_prob (c : ℝ) : IsProbabilityMeasure ((gffLaw dWin (fun _ => c)).prod freshTreeUniforms) := by
  have := P201.gff_prob (U := dWin) (by rw [P131.points_dWin]; exact Metric.isBounded_ball) c
  have := tree_prob
  infer_instance

/-- The sample point of the root disk. -/
lemma root_ae (h2 : S04.L4_4_limit) (hs : 0 < s) (hQ : Q.map Prod.fst = recursiveInputLaw s c) {R : S05.D → Prop}
    (h : ∀ᵐ d ∂S05.K 2 s, R d) : ∀ᵐ w ∂Q, R w.1.1 := by
  have := P101.K_prob h2 (Or.inr rfl) hs
  have := rest_prob c
  have h3 : ∀ᵐ x ∂recursiveInputLaw s c, R x.1 := Measure.quasiMeasurePreserving_fst.ae h
  rw [← hQ] at h3
  exact ae_of_ae_map measurable_fst.aemeasurable h3

def Dg (d : S05.D) : Prop := P107.Ok d ∧ P228.CircleGood (d.1.2.2 : Measure ℂ)

def okTest (d : S05.D) : ℝ≥0∞ := if P107.Ok d then 0 else 1

lemma measurable_okTest : Measurable okTest :=
  Measurable.ite P107.measurableSet_ok measurable_const measurable_const

lemma okTest_le (d : S05.D) : okTest d ≤ 1 := by unfold okTest; split_ifs <;> simp

lemma okTest_invariant : S05.RootInvariant 2 okTest := by
  intro d d' f a1 a2 a3 a4 a5 a6 a7
  have h := P107.root_inv 2 d d' f a1 a2 a3 a4 a5 a6 a7
  have : P107.Ok d ↔ P107.Ok d' := ⟨fun k => root_bad k h.symm, fun k => root_bad k h⟩
  simp only [okTest, this]

lemma kernel_okTest (h2 : S04.L4_4_limit) {l : ℝ} (hl : 0 < l) : ∫⁻ d, okTest d ∂S05.K 2 l = 0 := by
  rw [lintegral_eq_zero_iff measurable_okTest]
  exact (ok_ae h2 hl).mono fun d hd => ite_eq_left hd

lemma kernel_good (h2 : S04.L4_4_limit) {l : ℝ} (hl : 0 < l) : ∀ᵐ d ∂S05.K 2 l, Dg d := by
  have h := (lintegral_eq_zero_iff P228.measurable_badTest).1 (P228.kernel_badTest h2 hl)
  filter_upwards [ok_ae h2 hl, h] with d a b
  refine ⟨a, by_contra fun k => ?_⟩
  simp [P228.badTest, k] at b

/-- A null test at the children. -/
lemma child_null (hs : 0 < s) (hT : TreeMarkedLaw s Q c) (m : ℕ) (a : List ℕ) (k : ℕ) {f : S05.D → ℝ≥0∞}
    (mf : Measurable f) (hf : S05.RootInvariant 2 f) (hf1 : ∀ d, f d ≤ 1) (h0 : ∀ l > 0, ∫⁻ d, f d ∂S05.K 2 l = 0) :
    ∀ᵐ w ∂Q.restrict (Ev c m (a ++ [k])), f (dn c w (a ++ [k])) = 0 := by
  have h := child_law hT m a k mf hf hf1
  have e : ∀ᵐ w ∂Q.restrict (Ev c m (a ++ [k])), ∫⁻ d, f d ∂S05.K 2 (nodeLength s c w (a ++ [k])) = 0 := by
    filter_upwards [ae_restrict_mem₀ (ev_nodes hT m (a ++ [k])).1] with w hw
    exact h0 _ (ev_length_pos hs _ hw)
  rw [lintegral_congr_ae e, lintegral_zero] at h
  exact (lintegral_eq_zero_iff' (mf.comp_aemeasurable (aem_disk hT m (a ++ [k])))).1 h

theorem disk_good (h2 : S04.L4_4_limit) (hs : 0 < s) (hQ : Q.map Prod.fst = recursiveInputLaw s c)
    (hT : TreeMarkedLaw s Q c) : ∀ᵐ w ∂Q, ∀ a, w ∈ Ev c a.length a → Dg (dn c w a) := by
  refine ae_all_iff.2 fun a => ?_
  rcases List.eq_nil_or_concat a with rfl | ⟨b, k, rfl⟩
  · filter_upwards [root_ae h2 hs hQ (kernel_good h2 hs)] with w hw _
    have : dn c w [] = w.1.1 := by
      unfold dn; rw [jumpBranch_some (show jumpNode c w [] = some [] from rfl), treeBranch_some states_nil]; rfl
    rw [this]; exact hw
  · rw [List.concat_eq_append]
    have q1 := child_null hs hT (b ++ [k]).length b k measurable_okTest okTest_invariant okTest_le
      fun l hl => kernel_okTest h2 hl
    have q2 := child_null hs hT (b ++ [k]).length b k P228.measurable_badTest P228.badTest_invariant P228.badTest_le
      fun l hl => P228.kernel_badTest h2 hl
    filter_upwards [(ae_restrict_iff'₀ (ev_nodes hT _ (b ++ [k])).1).1 (q1.and q2)] with w hw he
    obtain ⟨x, y⟩ := hw he
    refine ⟨by_contra fun k => ?_, by_contra fun k => ?_⟩
    · simp [okTest, k] at x
    · simp [P228.badTest, k] at y

lemma uniform_ae (h2 : S04.L4_4_limit) (hs : 0 < s) (hQ : Q.map Prod.fst = recursiveInputLaw s c) :
    ∀ᵐ w ∂Q, ∀ v, w.1.2.2 v ∈ Ioo (0 : ℝ) 1 := by
  have := P101.K_prob h2 (Or.inr rfl) hs
  have := rest_prob c
  have hu : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  have h1 : ∀ᵐ U ∂freshTreeUniforms, ∀ v, U v ∈ Ioo (0 : ℝ) 1 := by
    refine ae_all_iff.2 fun v => ?_
    have h := (measurePreserving_eval_infinitePi (fun _ : Node => volume.restrict (Ioo (0 : ℝ) 1)) v).quasiMeasurePreserving
    exact h.ae (ae_restrict_mem measurableSet_Ioo)
  have := tree_prob
  have := P201.gff_prob (U := dWin) (by rw [P131.points_dWin]; exact Metric.isBounded_ball) c
  have h3 : ∀ᵐ x ∂recursiveInputLaw s c, ∀ v, x.2.2 v ∈ Ioo (0 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae h1)
  rw [← hQ] at h3
  exact ae_of_ae_map measurable_fst.aemeasurable h3

lemma fair_ae (h6 : S44.CritMap_exists) : ∀ᵐ g ∂S44.critLaw, P100.Fair g :=
  S44.critLaw_fair h6

lemma marks_of {d : S05.D} (h : Dg d) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : P112.Marks (freshMarked d u) := by
  have h1 : d.2 ∈ boundaryCircle := h.1.1.1
  have hp : 0 < ((d.1.2.2 : Measure ℂ) univ).toReal := by
    refine ENNReal.toReal_pos (h.2.2.2 univ isOpen_univ ⟨1, mem_univ _, ?_⟩).ne' (measure_ne_top _ _)
    simp [boundaryCircle]
  refine ⟨h1, P91.label_mem _ h1 _, fun k => ?_⟩
  have h3 := P91.turn_label hp h.2.length h1 ⟨hu.1.le, hu.2⟩
  have k' : boundaryLabel (d.1.2.2 : Measure ℂ) d.2 u = d.2 := k.symm
  rw [k'] at h3
  have h4 : S04.turn d.2 d.2 = 0 := by simp [S04.turn, div_self (P91.circle_ne h1)]
  rw [h4, P91.cdf_zero] at h3
  exact hu.1.ne h3

/-- The target of a node is its fresh point. -/
lemma sample_marks {w : Smp} {v : Node} {st : LaunchState} (h : treeStates c w.1 v = some st) :
    (nodeSample st).1 = freshMarked st.branch.parent.disk (w.1.2.2 v) := by
  rcases List.eq_nil_or_concat v with rfl | ⟨r, j, rfl⟩
  · rw [states_nil] at h; rw [← Option.some.inj h]; rfl
  · rw [List.concat_eq_append] at h ⊢
    obtain ⟨st₀, ch, -, -, rfl⟩ := states_snoc.1 h; rfl

/-- **Every node is good.** -/
theorem all_ok (h2 : S04.L4_4_limit) (h6 : S44.CritMap_exists) (hs : 0 < s) (hQ : Q.map Prod.fst = recursiveInputLaw s c)
    (hT : TreeMarkedLaw s Q c) (hG : NodeGeometry Q c) : ∀ᵐ w ∂Q, AllOk c w := by
  filter_upwards [disk_good h2 hs hQ hT, uniform_ae h2 hs hQ, hG _ (fair_ae h6), lab_ae hT] with w a b d l v st hst
  obtain ⟨x, -, hE, hn⟩ := node_label l (present_iff.2 ⟨st, hst⟩ : Pre c w v)
  have hD : dn c w x = st.branch.parent.disk := by unfold dn; rw [jumpBranch_some hn, treeBranch_some hst]
  have hg := a x hE
  rw [hD] at hg
  exact ⟨by rw [sample_marks hst]; exact marks_of hg (b v), d v st hst, hg.2⟩

end CriticalFK.P157
