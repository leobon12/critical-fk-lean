import CriticalFK.P166GlueMarks
import CriticalFK.P165Coupling
import CriticalFK.P165Adapters
import CriticalFK.P164

/-! One generation of the discrete and of the real target tree: measurable kernels, mass one. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P166
open S08 F14 P165

variable {k : ℕ}

/-! ### Real trees -/

def realChild (fuel : ℕ) (q : Fin k → RealRequest) (l : Fin k) (v : S07.CornerPath) :
    Measure (Fin k → S07.CornerPath) :=
  if realLeader v q l = l ∧ (realForkKey v (q l)).isSome then
    realTargetTreeLaw fuel (childRealStart v (q l)) (childRealRequests v q l)
  else Measure.dirac fun _ => emptyCorner

def realGlue (q : Fin k → RealRequest) (p : S07.CornerPath × (Fin k → Fin k → S07.CornerPath))
    (i : Fin k) : S07.CornerPath := redirectRealBy p.1 (p.2 (realLeader p.1 q i) i) (q i)

lemma real_succ (fuel : ℕ) (z : ℝ × ℝ) (q : Fin k → RealRequest) :
    realTargetTreeLaw (fuel + 1) z q = (S07.cornerLaw z).bind fun v =>
      (Measure.pi fun l => realChild fuel q l v).map fun c => realGlue q (v, c) := by
  simp only [realTargetTreeLaw, realChild]
  congr 1

lemma measurable_realGlue (q : Fin k → RealRequest) : Measurable (realGlue q) := by
  refine Measurable.of_eval fun i => ?_
  have h2 : Measurable fun p : Fin k × (Fin k → Fin k → S07.CornerPath) => p.2 p.1 i :=
    measurable_from_prod_countable_right fun l =>
      (measurable_pi_apply i).comp (measurable_pi_apply l)
  have hl : Measurable fun v : S07.CornerPath => realLeader v q i :=
    (measurable_leader i).comp (measurable_id.prodMk measurable_const)
  have h3 : Measurable fun p : S07.CornerPath × (Fin k → Fin k → S07.CornerPath) =>
      p.2 (realLeader p.1 q i) i := h2.comp ((hl.comp measurable_fst).prodMk measurable_snd)
  exact measurable_branchOf.comp ((measurable_fst.prodMk h3).prodMk measurable_const)

lemma measurable_realChild (h : S07.L5_1) (fuel : ℕ) (q : Fin k → RealRequest) (l : Fin k) :
    Measurable (realChild fuel q l) := by
  have hq : Measurable fun v : S07.CornerPath => (v, q) := measurable_id.prodMk measurable_const
  have hql : Measurable fun v : S07.CornerPath => (v, q l) := measurable_id.prodMk measurable_const
  refine Measurable.ite ?_ ((measurable_realTree h k fuel).comp
    ((measurable_childStart'.comp hql).prodMk ((measurable_childRequests l).comp hq))) measurable_const
  refine (((measurable_leader l).comp hq) (measurableSet_singleton l)).inter ?_
  simp only [key_isSome_iff]
  exact ((measurable_keyCode.comp hql).fst (measurableSet_singleton 0)).compl

/-- A route from the source is almost surely a good parent. -/
lemma good_ae (h : S07.L5_1) {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) {q : Fin k → RealRequest}
    (hq : ValidRequests z q) : ∀ᵐ v ∂S07.cornerLaw z, GoodParent q v := by
  have h2 : ∀ᵐ v ∂S07.cornerLaw z, ∀ i : Fin k, ∀ a u, q i = some (a, u) →
      StrictSwallow v (continuumSide a) u := by
    refine ae_all_iff.2 fun i => ?_
    cases hi : q i with
    | none => exact .of_forall fun v a u e => by simp at e
    | some x =>
      obtain ⟨h0, h1⟩ := hq i x.1 x.2 hi
      filter_upwards [P164.fixed_label h z hz (continuumSide x.1) x.2 h0 h1] with v hv a u e
      obtain rfl := Option.some.inj e
      exact hv
  filter_upwards [(h.2 z hz).2.1, h2] with v h3 h4 using ⟨h3, h4⟩

lemma isSome_ne {v : S07.CornerPath} {q : RealRequest} (h : (realForkKey v q).isSome) : q ≠ none := by
  rintro rfl; simp [realForkKey] at h

/-- Trees with valid data have mass one. -/
theorem real_prob (h : S07.L5_1) (fuel : ℕ) : ∀ {z : ℝ × ℝ}, z ∈ F04.positiveQuadrant →
    ∀ {q : Fin k → RealRequest}, ValidRequests z q →
      IsProbabilityMeasure (realTargetTreeLaw fuel z q) := by
  induction fuel with
  | zero => intro z _ q _; exact Measure.dirac.isProbabilityMeasure
  | succ fuel ih =>
    intro z hz q hq
    have hp := (h.2 z hz).1.1
    have hchild : ∀ᵐ v ∂S07.cornerLaw z, ∀ l, IsProbabilityMeasure (realChild fuel q l v) := by
      filter_upwards [good_ae h hz hq] with v hv l
      unfold realChild
      split_ifs with hl
      · have := child_valid hv.strict (isSome_ne hl.2)
        exact ih this.1 this.2
      · infer_instance
    have hm : Measurable fun v => (Measure.pi fun l => realChild fuel q l v).map
        fun c => realGlue q (v, c) := by
      have h1 : ∀ v l, realChild fuel q l v univ ≤ 1 := fun v l => by
        unfold realChild
        split_ifs
        · exact (tree_measurable (measurable_cornerLaw h) (cornerLaw_mass h) fuel).2 _ _
        · simp
      exact measurable_map_param (measurable_pi_param (fun l => measurable_realChild h fuel q l) h1)
        (fun v => pi_mass (h1 v)) (measurable_realGlue q)
    refine ⟨?_⟩
    rw [real_succ, Measure.bind_apply .univ hm.aemeasurable]
    calc _ = ∫⁻ _, 1 ∂S07.cornerLaw z := by
          refine lintegral_congr_ae ?_
          filter_upwards [hchild] with v hv
          have hg : Measurable fun c => realGlue q (v, c) :=
            (measurable_realGlue q).comp measurable_prodMk_left
          rw [Measure.map_apply hg .univ, preimage_univ]
          exact measure_univ
      _ = 1 := by simp

/-! ### Discrete trees -/

def discChild (fuel : ℕ) (b : SideLengths) (r : Fin k → DiscreteRequest) (l : Fin k)
    (w : PeelingSequence) : Measure (Fin k → PeelingSequence) :=
  if discreteLeader b w r l = l ∧ (discreteForkKey b w (r l)).isSome then
    targetTreeLaw fuel (childDiscreteStart b w (r l)) (childDiscreteRequests b w r l)
  else Measure.dirac fun _ _ => none

def discGlue (b : SideLengths) (r : Fin k → DiscreteRequest)
    (p : PeelingSequence × (Fin k → Fin k → PeelingSequence)) (i : Fin k) : PeelingSequence :=
  redirectBy b p.1 (p.2 (discreteLeader b p.1 r i) i) (r i)

lemma disc_succ (fuel : ℕ) (b : SideLengths) (r : Fin k → DiscreteRequest) :
    targetTreeLaw (fuel + 1) b r = (peelingSequenceLaw b).bind fun w =>
      (Measure.pi fun l => discChild fuel b r l w).map fun c => discGlue b r (w, c) := by
  simp only [targetTreeLaw, discChild]
  congr 1

/-- The forks of all requests. -/
def forks (b : SideLengths) (r : Fin k → DiscreteRequest) (w : PeelingSequence) (i : Fin k) : Fork :=
  match r i with | none => none | some o => forkData b w o.side o.height

lemma measurable_forks (b : SideLengths) (r : Fin k → DiscreteRequest) :
    Measurable (forks b r) := by
  refine Measurable.of_eval fun i => ?_
  unfold forks
  cases r i with
  | none => exact measurable_const
  | some o => exact measurable_fork b o.side o.height

/-- A function of the forks is measurable. -/
lemma measurable_of_forks {β : Type*} [MeasurableSpace β] (b : SideLengths)
    (r : Fin k → DiscreteRequest) {f : PeelingSequence → β}
    (h : ∀ w w', forks b r w = forks b r w' → f w = f w') : Measurable f := by
  by_cases hne : Nonempty β
  · have h2 := countable_step
    have h3 := countable_lengths
    have h4 : Countable Fork := inferInstanceAs (Countable (Option (ℕ × SideLengths × Step)))
    have h1 : Countable (Fin k → Fork) := inferInstance
    let F : (Fin k → Fork) → β := fun c =>
      if hc : ∃ w, forks b r w = c then f hc.choose else Classical.choice hne
    have : f = F ∘ forks b r := by
      funext w
      have hc : ∃ w', forks b r w' = forks b r w := ⟨w, rfl⟩
      simp only [F, Function.comp_apply, hc, dite_true]
      exact h _ _ hc.choose_spec.symm
    rw [this]
    exact (measurable_of_countable F).comp (measurable_forks b r)
  · exact absurd ⟨f fun _ => none⟩ hne

section congr
variable {b : SideLengths} {r : Fin k → DiscreteRequest} {w w' : PeelingSequence}
  (H : forks b r w = forks b r w')
include H

lemma fork_congr {i : Fin k} {o : Occurrence} (h : r i = some o) :
    forkData b w o.side o.height = forkData b w' o.side o.height := by
  have := congrFun H i
  simpa only [forks, h] using this

lemma key_congr (i : Fin k) : discreteForkKey b w (r i) = discreteForkKey b w' (r i) := by
  cases h : r i with
  | none => rfl
  | some o => simp only [discreteForkKey, fork_congr H h]

lemma leader_congr' (i : Fin k) : discreteLeader b w r i = discreteLeader b w' r i := by
  unfold discreteLeader; simp only [key_congr H]

lemma start_congr (l : Fin k) : childDiscreteStart b w (r l) = childDiscreteStart b w' (r l) := by
  cases h : r l with
  | none => rfl
  | some o => simp only [childDiscreteStart, fork_congr H h]

lemma requests_congr (l : Fin k) : childDiscreteRequests b w r l = childDiscreteRequests b w' r l := by
  funext i; unfold childDiscreteRequests; simp only [key_congr H]
end congr

lemma measurable_discChild (fuel : ℕ) (b : SideLengths) (r : Fin k → DiscreteRequest) (l : Fin k) :
    Measurable (discChild fuel b r l) :=
  measurable_of_forks b r fun w w' H => by
    unfold discChild
    rw [leader_congr' H, key_congr H, start_congr H, requests_congr H]

lemma measurable_discGlue (b : SideLengths) (r : Fin k → DiscreteRequest) :
    Measurable (discGlue b r) := by
  refine Measurable.of_eval fun i => ?_
  have h2 : Measurable fun p : Fin k × (Fin k → Fin k → PeelingSequence) => p.2 p.1 i :=
    measurable_from_prod_countable_right fun l =>
      (measurable_pi_apply i).comp (measurable_pi_apply l)
  have hl : Measurable fun w => discreteLeader b w r i :=
    measurable_of_forks b r fun w w' H => leader_congr' H i
  have h3 : Measurable fun p : PeelingSequence × (Fin k → Fin k → PeelingSequence) =>
      p.2 (discreteLeader b p.1 r i) i := h2.comp ((hl.comp measurable_fst).prodMk measurable_snd)
  unfold discGlue
  cases r i with
  | none => exact measurable_fst
  | some o => exact (measurable_redirect b o.side o.height).comp (measurable_fst.prodMk h3)

theorem disc_prob (h : ∀ b, IsProbabilityMeasure (peelingSequenceLaw b)) (fuel : ℕ) :
    ∀ (b : SideLengths) (r : Fin k → DiscreteRequest),
      IsProbabilityMeasure (targetTreeLaw fuel b r) := by
  induction fuel with
  | zero => intro b r; exact Measure.dirac.isProbabilityMeasure
  | succ fuel ih =>
    intro b r
    have hchild : ∀ w l, IsProbabilityMeasure (discChild fuel b r l w) := by
      intro w l; unfold discChild; split_ifs
      · exact ih _ _
      · infer_instance
    have hm : Measurable fun w => (Measure.pi fun l => discChild fuel b r l w).map
        fun c => discGlue b r (w, c) :=
      measurable_map_param (measurable_pi_param (fun l => measurable_discChild fuel b r l)
        fun w l => (hchild w l).measure_univ.le) (fun w => pi_mass fun l => (hchild w l).measure_univ.le)
        (measurable_discGlue b r)
    refine ⟨?_⟩
    rw [disc_succ, Measure.bind_apply .univ hm.aemeasurable]
    calc _ = ∫⁻ _, 1 ∂peelingSequenceLaw b := by
          refine lintegral_congr fun w => ?_
          have hg : Measurable fun c => discGlue b r (w, c) :=
            (measurable_discGlue b r).comp measurable_prodMk_left
          have := hchild w
          rw [Measure.map_apply hg .univ, preimage_univ]
          exact measure_univ
      _ = 1 := by have := h b; simp

end CriticalFK.P166
