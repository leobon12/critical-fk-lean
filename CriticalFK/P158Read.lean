import CriticalFK.P158Glue
import CriticalFK.P158Null
import CriticalFK.S07RepairP156
import CriticalFK.S07StatementsTilingCanonical

/-! **The tiling is a measurable readout.** All branches are read on one event of full measure. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P158
open S05 S07 P156

variable {c s : ℝ}

/-- The chart of the child with label `k`. -/
def chc (b : CriticalBranch) (k : ℕ) (y : ℂ) : ℂ :=
  match cutIndex b k with
  | none => y
  | some n => (b.exploration.offspring n).elim y fun ch => ch.chart y

/-- The map of a labelled node into the ancestor. -/
def anc (c : ℝ) (w : RecursiveInput × ST3.LoopCollection) (a : List ℕ) : ℂ → ℂ :=
  match jumpNode c w a with
  | none => id
  | some v => match treeStates c w.1 v with
    | none => id
    | some st => st.intoAncestor

section one
variable {w : RecursiveInput × ST3.LoopCollection}

lemma anc_eq {a : List ℕ} {v : Node} {st : LaunchState} (h1 : jumpNode c w a = some v)
    (h2 : treeStates c w.1 v = some st) : anc c w a = st.intoAncestor := by
  simp only [anc, h1, h2]

lemma anc_nil : anc c w [] = id := rfl

theorem anc_snoc (hw : Alg s c w) {a : List ℕ} {k : ℕ} (ha : w ∈ Lb c (a ++ [k])) :
    anc c w (a ++ [k]) = anc c w a ∘ chc (jumpBranch c w a) k := by
  rw [Lb_snoc] at ha
  obtain ⟨v, st, h1, h2⟩ := state_of hw ha.2
  obtain ⟨hb, hs⟩ := node_snoc hw ha.2 h1 h2
  obtain ⟨n, ch, c1, c2, c3, c4, -⟩ := hs k ha.1
  rw [anc_eq c3 c4, anc_eq h1 h2, hb]
  change st.intoAncestor ∘ ch.chart = _
  congr 1
  funext y
  simp only [chc, c1, c2]; rfl

theorem chc_good (hw : Nice s c w) {a : List ℕ} {k : ℕ} (ha : w ∈ Lb c (a ++ [k])) :
    ContinuousOn (chc (jumpBranch c w a) k) IGBlueprint.D ∧
      MapsTo (chc (jumpBranch c w a) k) IGBlueprint.D IGBlueprint.D := by
  rw [Lb_snoc] at ha
  obtain ⟨v, st, h1, h2⟩ := state_of hw.alg ha.2
  obtain ⟨hb, hs⟩ := node_snoc hw.alg ha.2 h1 h2
  obtain ⟨n, ch, c1, c2, -, -, -⟩ := hs k ha.1
  have hF := node_fine hw a ha.2
  rw [hb] at hF
  obtain ⟨U, hU⟩ := node_cuts hw ha.2 h1 h2 hF
  obtain ⟨d1, d2, -⟩ := hU.1 n ch c2
  have e : chc (jumpBranch c w a) k = ch.chart := by
    funext y; rw [hb]; simp only [chc, c1, c2]; rfl
  rw [e]
  exact ⟨d1.1.continuousOn, fun z hz => d2 (d1.2.mapsTo hz)⟩

theorem anc_cont (hw : Nice s c w) (a : List ℕ) (ha : w ∈ Lb c a) : ContinuousOn (anc c w a) IGBlueprint.D := by
  induction a using List.reverseRecOn with
  | nil => exact continuousOn_id
  | append_singleton a k ih =>
    obtain ⟨h1, h2⟩ := chc_good hw ha
    rw [anc_snoc hw.alg ha]
    rw [Lb_snoc] at ha
    exact (ih ha.2).comp h1 h2

end one

lemma diag {Ω : Type*} [MeasurableSpace Ω] {E : Set ℂ} {u : E → Ω → ℂ} (hu : Measurable (Function.uncurry u))
    {C : Ω → ℂ} (hC : ∀ ω, C ω ∈ E) (mC : Measurable C) : Measurable fun ω => u ⟨C ω, hC ω⟩ ω := by
  have h1 : Measurable fun ω => (⟨C ω, hC ω⟩ : E) := mC.subtype_mk
  have h2 : Measurable fun ω => ((⟨C ω, hC ω⟩ : E), ω) := h1.prodMk measurable_id
  exact hu.comp h2

/-- Samples on which all branches are measurable. -/
structure Rd (s c : ℝ) {Ω : Type*} [MeasurableSpace Ω] (X : Ω → RecursiveInput × ST3.LoopCollection)
    (G : List ℕ → Ω → CriticalBranch) : Prop where
  hX : Measurable X
  nice : ∀ ω, Nice s c (X ω)
  lab : ∀ a, MeasurableSet {ω | X ω ∈ Lb c a}
  hG : ∀ a, Measurable (G a)
  eq : ∀ a ω, X ω ∈ Lb c a → jumpBranch c (X ω) a = G a ω

namespace Rd
variable {Ω : Type*} [MeasurableSpace Ω] {X : Ω → RecursiveInput × ST3.LoopCollection}
  {G : List ℕ → Ω → CriticalBranch}

/-- The label list `a` leads to the node `v`. -/
def Mn (c : ℝ) (X : Ω → RecursiveInput × ST3.LoopCollection) (a : List ℕ) (v : Node) : Set Ω :=
  {ω | X ω ∈ Lb c a ∧ jumpNode c (X ω) a = some v}

lemma cut_iff (R : Rd s c X G) {a : List ℕ} {ω : Ω} (ha : X ω ∈ Lb c a) (k n : ℕ) :
    G a ω ∈ Ck k n ↔ X ω ∈ Lb c (a ++ [k]) ∧ cutIndex (jumpBranch c (X ω) a) k = some n := by
  have hM := ((R.nice ω).alg a ha).2.2
  rw [← R.eq a ω ha, Ck_iff hM, Lb_snoc]
  exact and_congr_left fun _ => ⟨fun h => ⟨h, ha⟩, fun h => h.1⟩

theorem meas_Mn (R : Rd s c X G) (a : List ℕ) : ∀ v, MeasurableSet (Mn c X a v) := by
  induction a using List.reverseRecOn with
  | nil =>
    intro v
    have e : Mn c X [] v = {_ω | ([] : Node) = v} := by
      ext ω; simp only [Mn, Lb_nil, mem_univ, true_and, mem_ofPred_eq]
      exact ⟨fun h => Option.some.inj h, fun h => congrArg some h⟩
    rw [e]; exact .const _
  | append_singleton a k ih =>
    intro v
    have e : Mn c X (a ++ [k]) v = ⋃ v' : Node, ⋃ n : ℕ,
        (Mn c X a v' ∩ G a ⁻¹' Ck k n) ∩ {_ω | v' ++ [n] = v} := by
      ext ω
      simp only [mem_iUnion, mem_inter_iff, mem_preimage, mem_ofPred_eq]
      constructor
      · rintro ⟨h1, h2⟩
        have ha : X ω ∈ Lb c a := by rw [Lb_snoc] at h1; exact h1.2
        rw [jumpNode_snoc] at h2
        obtain ⟨v', h3, h4⟩ := Option.bind_eq_some_iff.1 h2
        obtain ⟨n, h5, h6⟩ := Option.map_eq_some_iff.1 h4
        exact ⟨v', n, ⟨⟨ha, h3⟩, (R.cut_iff ha k n).2 ⟨h1, by rw [jumpBranch_some h3]; exact h5⟩⟩, h6⟩
      · rintro ⟨v', n, ⟨⟨ha, h3⟩, h4⟩, h6⟩
        obtain ⟨h1, h5⟩ := (R.cut_iff ha k n).1 h4
        refine ⟨h1, ?_⟩
        rw [jumpNode_snoc, h3, Option.bind_some, ← jumpBranch_some h3, h5, ← h6]; rfl
    rw [e]
    exact .iUnion fun v' => .iUnion fun n => ((ih v').inter (R.hG a (meas_Ck k n))).inter (.const _)

theorem state_iff (R : Rd s c X G) (ω : Ω) (v : Node) :
    (treeStates c (X ω).1 v).isSome ↔ ∃ a, ω ∈ Mn c X a v := by
  constructor
  · intro h
    obtain ⟨st, h⟩ := Option.isSome_iff_exists.1 h
    exact all_labels (R.nice ω).alg v st h
  · rintro ⟨a, ha, hv⟩
    obtain ⟨v', st, h1, h2⟩ := state_of (R.nice ω).alg ha
    have : v' = v := Option.some.inj (h1.symm.trans hv)
    subst this; simp [h2]

/-- On the event of a label list the state has the branch and the map of the list. -/
theorem state_at (R : Rd s c X G) {ω : Ω} {a : List ℕ} {v : Node} (h : ω ∈ Mn c X a v) :
    ∃ st, treeStates c (X ω).1 v = some st ∧ st.branch = G a ω ∧ st.intoAncestor = anc c (X ω) a := by
  obtain ⟨st, h2⟩ := Option.isSome_iff_exists.1 ((R.state_iff ω v).2 ⟨a, h⟩)
  refine ⟨st, h2, ?_, (anc_eq h.2 h2).symm⟩
  rw [← R.eq a ω h.1]; exact ((node_snoc (R.nice ω).alg h.1 h.2 h2).1).symm

theorem meas_chc (R : Rd s c X G) (a : List ℕ) (k : ℕ) (y : ℂ) : Measurable fun ω =>
    if X ω ∈ Lb c (a ++ [k]) then chc (jumpBranch c (X ω) a) k y else y := by
  have hg : ∀ n, Measurable fun ω => ((G a ω).exploration.offspring n).elim y fun ch => ch.chart y := by
    intro n
    have h1 : Measurable fun o : Option (S05.PinchDisk S05.D) => o.elim y fun ch => ch.chart y :=
      opt_meas ((measurable_pi_apply y).comp meas_pinch.snd.snd.snd.snd.snd.snd.fst)
    exact h1.comp ((meas_off n).comp (R.hG a))
  refine glue (M := fun n => {ω | X ω ∈ Lb c a} ∩ G a ⁻¹' Ck k n)
    (fun n => (R.lab a).inter (R.hG a (meas_Ck k n))) hg ?_ (y := y) ?_
  · rintro n ω ⟨h1, h2⟩
    obtain ⟨h3, h4⟩ := (R.cut_iff h1 k n).1 h2
    rw [ite_eq_left h3, ← R.eq a ω h1]
    simp only [chc, h4]
  · intro ω h
    by_cases h3 : X ω ∈ Lb c (a ++ [k])
    · exfalso
      have h1 : X ω ∈ Lb c a := by rw [Lb_snoc] at h3; exact h3.2
      obtain ⟨v, st, e1, e2⟩ := state_of (R.nice ω).alg h1
      obtain ⟨hb, hs⟩ := node_snoc (R.nice ω).alg h1 e1 e2
      obtain ⟨n, ch, c1, -⟩ := hs k (by rw [Lb_snoc] at h3; exact h3.1)
      exact h n ⟨h1, (R.cut_iff h1 k n).2 ⟨h3, by rw [hb]; exact c1⟩⟩
    · rw [ite_eq_right h3]

theorem meas_anc (R : Rd s c X G) (a : List ℕ) : ∀ y ∈ IGBlueprint.D, Measurable fun ω =>
    if X ω ∈ Lb c a then anc c (X ω) a y else 0 := by
  induction a using List.reverseRecOn with
  | nil =>
    intro y _
    simp only [Lb_nil, mem_univ, ite_true, anc_nil]; exact measurable_const
  | append_singleton a k ih =>
    intro y hy
    let u : IGBlueprint.D → Ω → ℂ := fun x ω => if X ω ∈ Lb c a then anc c (X ω) a x else 0
    have hu : Measurable (Function.uncurry u) := by
      refine measurable_uncurry_of_continuous_of_measurable (fun ω => ?_) fun x => ih x x.2
      by_cases h : X ω ∈ Lb c a
      · simp only [u, ite_eq_left h]
        exact (anc_cont (R.nice ω) a h).domRestrict
      · simp only [u, ite_eq_right h]; exact continuous_const
    have hC : ∀ ω, (if X ω ∈ Lb c (a ++ [k]) then chc (jumpBranch c (X ω) a) k y else y) ∈ IGBlueprint.D := by
      intro ω
      by_cases h : X ω ∈ Lb c (a ++ [k])
      · rw [ite_eq_left h]; exact (chc_good (R.nice ω) h).2 hy
      · rw [ite_eq_right h]; exact hy
    have hm : Measurable fun ω => u ⟨_, hC ω⟩ ω :=
      diag hu hC (R.meas_chc a k y)
    have e : (fun ω => if X ω ∈ Lb c (a ++ [k]) then anc c (X ω) (a ++ [k]) y else 0) =
        fun ω => if X ω ∈ Lb c (a ++ [k]) then u ⟨_, hC ω⟩ ω else 0 := by
      funext ω
      by_cases h : X ω ∈ Lb c (a ++ [k])
      · have h1 : X ω ∈ Lb c a := by rw [Lb_snoc] at h; exact h.2
        simp only [u, ite_eq_left h, ite_eq_left h1, anc_snoc (R.nice ω).alg h, Function.comp_apply]
      · simp only [ite_eq_right h]
    rw [e]
    exact Measurable.ite (R.lab _) hm measurable_const

theorem meas_domain (R : Rd s c X G) (v : Node) (z : ℂ) :
    MeasurableSet {ω | z ∈ recursiveDomain (treeStates c (X ω).1) v} := by
  have e : {ω | z ∈ recursiveDomain (treeStates c (X ω).1) v} =
      ⋃ a, Mn c X a v ∩ {ω | ω ∈ {ω | X ω ∈ Lb c a} ∧ z ∈ anc c (X ω) a '' IGBlueprint.D} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    constructor
    · intro h
      have hs : (treeStates c (X ω).1 v).isSome := by
        by_contra hn
        have hn' : treeStates c (X ω).1 v = none := by simpa using hn
        simp only [recursiveDomain, hn'] at h; exact h
      obtain ⟨a, ha⟩ := (R.state_iff ω v).1 hs
      obtain ⟨st, h1, -, h3⟩ := R.state_at ha
      simp only [recursiveDomain, h1, h3] at h
      exact ⟨a, ha, ha.1, h⟩
    · rintro ⟨a, ha, -, h⟩
      obtain ⟨st, h1, -, h3⟩ := R.state_at ha
      simp only [recursiveDomain, h1, h3]; exact h
  rw [e]
  exact .iUnion fun a => (R.meas_Mn a v).inter (image_meas (R.lab a)
    (fun ω hω => anc_cont (R.nice ω) a hω) (R.meas_anc a) z)

theorem meas_perimeter (R : Rd s c X G) (v : Node) :
    Measurable fun ω => recursivePerimeter (treeStates c (X ω).1) v := by
  have hp : Measurable fun b : CriticalBranch => (b.parent.disk.1.2.2 univ).toReal := by
    have h1 : Measurable fun d : S05.D => (d.1.2.2 : Measure ℂ) univ :=
      (Measure.measurable_coe MeasurableSet.univ).comp (measurable_subtype_coe.comp measurable_fst.snd.snd)
    exact (h1.comp meas_parent).ennreal_toReal
  refine glue (M := fun a => Mn c X a v) (fun a => R.meas_Mn a v) (fun a => hp.comp (R.hG a)) ?_ (y := 0) ?_
  · intro a ω h
    obtain ⟨st, h1, h2, -⟩ := R.state_at h
    simp only [recursivePerimeter, h1, h2, Function.comp_apply]
  · intro ω h
    have hn : treeStates c (X ω).1 v = none := by
      by_contra hn
      obtain ⟨a, ha⟩ := (R.state_iff ω v).1 (Option.isSome_iff_ne_none.2 hn)
      exact h a ha
    simp only [recursivePerimeter, hn]

theorem meas_present (R : Rd s c X G) (v : Node) : Measurable fun ω => (treeStates c (X ω).1 v).isSome := by
  refine measurable_to_bool ?_
  have e : (fun ω => (treeStates c (X ω).1 v).isSome) ⁻¹' {true} = ⋃ a, Mn c X a v := by
    ext ω; rw [mem_iUnion]; exact R.state_iff ω v
  rw [e]; exact .iUnion fun a => R.meas_Mn a v

theorem meas_positive (R : Rd s c X G) (v : Node) :
    Measurable fun ω => positiveNode (treeStates c (X ω).1) v := by
  rcases List.eq_nil_or_concat v with rfl | ⟨v, j, rfl⟩
  · exact measurable_const
  · have hp : Measurable fun b : CriticalBranch => (b.exploration.offspring j).elim false (·.positive) := by
      have h1 : Measurable fun o : Option (S05.PinchDisk S05.D) => o.elim false (·.positive) :=
        opt_meas meas_pinch.snd.snd.snd.fst
      exact h1.comp (meas_off j)
    refine glue (M := fun a => Mn c X a v) (fun a => R.meas_Mn a v) (fun a => hp.comp (R.hG a)) ?_
      (y := false) ?_
    · intro a ω h
      obtain ⟨st, h1, h2, -⟩ := R.state_at h
      simp only [positiveNode, List.concat_eq_append, List.getLast?_append, List.getLast?_singleton,
        Option.some_or, List.dropLast_concat, h1, h2, Function.comp_apply]
      cases (G a ω).exploration.offspring j <;> rfl
    · intro ω h
      have hn : treeStates c (X ω).1 v = none := by
        by_contra hn
        obtain ⟨a, ha⟩ := (R.state_iff ω v).1 (Option.isSome_iff_ne_none.2 hn)
        exact h a ha
      simp only [positiveNode, List.concat_eq_append, List.getLast?_append, List.getLast?_singleton,
        Option.some_or, List.dropLast_concat, hn]

theorem meas_tiling (R : Rd s c X G) : Measurable fun ω => recursiveTiling c (X ω) := by
  refine measurable_comap_iff.2 ?_
  have hA : Measurable fun ω => ((X ω).1.1.1.2.1 : Measure ℂ) :=
    measurable_subtype_coe.comp (measurable_fst.fst.fst.snd.fst.comp R.hX)
  exact (measurable_pi_iff.2 R.meas_present).prodMk ((measurable_pi_iff.2 R.meas_positive).prodMk
    ((measurable_pi_iff.2 R.meas_perimeter).prodMk ((measurable_pi_iff.2 fun v =>
      measurable_set_iff.2 fun z => measurableSet_setOfPred.1 (R.meas_domain v z)).prodMk
        (hA.prodMk (measurable_const.prodMk
          (measurable_pi_iff.2 fun n => (meas_loops n).comp (measurable_snd.comp R.hX)))))))

end Rd

variable {Q : Measure (RecursiveInput × ST3.LoopCollection)}

theorem tiling_aem (hs : 0 < s) (hT : TreeMarkedLaw s Q c) (h0 : Q.map Prod.fst = recursiveInputLaw s c) :
    AEMeasurable (recursiveTiling c) Q := by
  choose L hL1 hL2 hL3 using fun a => (nodes_ok hT a).1.exists_measurable_superset_ae_eq
  let G := fun a => (aem_branch hT a).mk _
  have h1 : ∀ᵐ w ∂Q, ∀ a, (w ∈ Lb c a ↔ w ∈ L a) ∧ (w ∈ Lb c a → jumpBranch c w a = G a w) := by
    refine ae_all_iff.2 fun a => ?_
    filter_upwards [hL3 a, (ae_restrict_iff'₀ (nodes_ok hT a).1).1 (aem_branch hT a).ae_eq_mk] with w e1 e2
    exact ⟨(iff_of_eq e1).symm, e2⟩
  have h2 := (nice_ae hs hT h0).and h1
  obtain ⟨t, ht1, ht2, ht3⟩ := exists_measurable_superset_of_null (ae_iff.1 h2)
  have hE : ∀ w : ↥tᶜ, Nice s c w.1 ∧ ∀ a, (w.1 ∈ Lb c a ↔ w.1 ∈ L a) ∧
      (w.1 ∈ Lb c a → jumpBranch c w.1 a = G a w.1) := fun w => by
    by_contra hn; exact w.2 (ht1 hn)
  have R : Rd s c (fun w : ↥tᶜ => w.1) fun a w => G a w.1 :=
    { hX := measurable_subtype_coe
      nice := fun w => (hE w).1
      lab := fun a => by
        have e : {w : ↥tᶜ | w.1 ∈ Lb c a} = Subtype.val ⁻¹' L a := by
          ext w; exact ((hE w).2 a).1
        rw [e]; exact measurable_subtype_coe (hL2 a)
      hG := fun a => (aem_branch hT a).measurable_mk.comp measurable_subtype_coe
      eq := fun a w => ((hE w).2 a).2 }
  have h3 := aemeasurable_restrict_of_measurable_subtype (μ := Q) ht2.compl R.meas_tiling
  have h4 : Q.restrict tᶜ = Q := Measure.restrict_eq_self_of_ae_mem (measure_eq_zero_iff_ae_notMem.1 ht3)
  rwa [h4] at h3

theorem RecursiveReadout_measurable_canonical_of' (h : CriticalFK.S07.P5_7) :
    CriticalFK.S07.RecursiveReadout_measurable_canonical := by
  have hm : ∀ s c : ℝ, 0 < s → AEMeasurable (recursiveTiling c) (recursiveCoupling s c) := fun s c hs =>
    tiling_aem hs (h.2.1 s c hs).2 (h.2.1 s c hs).1.2.1
  refine ⟨hm, fun s c hs => ?_⟩
  have := (h.2.1 s c hs).1.1
  exact (Measure.isProbabilityMeasure_map_iff (hm s c hs)).2 this

/-- **The recursive tiling is measurable**, from the second clause of Proposition 5.7. -/
theorem RecursiveReadout_measurable_canonical_of (h : CriticalFK.S07.P5_7_repaired) :
    CriticalFK.S07.RecursiveReadout_measurable_canonical := RecursiveReadout_measurable_canonical_of' h

end CriticalFK.P158
