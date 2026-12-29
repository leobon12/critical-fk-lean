import CriticalFK.P158Null
import CriticalFK.S07RepairP156
import CriticalFK.S07StatementsTilingCanonical

/-! **Lemma 5.8d**: the area tiling is exact at every node. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P158
open S01 S05 S07 P156

variable {c s : ℝ}

/-- The domain of a state carries the image of its area, and its frontier is null. -/
def Placed (A : Measure ℂ) (st : LaunchState) : Prop :=
  IsComponentChart (st.intoAncestor '' IGBlueprint.D) st.intoAncestor ∧
  st.intoAncestor '' IGBlueprint.D ⊆ IGBlueprint.D ∧
  (am st.branch.parent.disk).map st.intoAncestor = A.restrict (st.intoAncestor '' IGBlueprint.D) ∧
  A (frontier (st.intoAncestor '' IGBlueprint.D)) = 0

section step
variable {A : Measure ℂ} {st : LaunchState} {U : ℕ → Set ℂ}

lemma image_child (hU : Cuts st.branch U) {n : ℕ} {ch : PinchDisk S05.D}
    (h : st.branch.exploration.offspring n = some ch) :
    (st.intoAncestor ∘ ch.chart) '' IGBlueprint.D = st.intoAncestor '' U n := by
  rw [image_comp, (hU.1 n ch h).1.2.image_eq]

lemma image_open (hP : Placed A st) {V : Set ℂ} (hV : IsOpen V) (hVD : V ⊆ IGBlueprint.D) :
    IsOpen (st.intoAncestor '' V) := by
  have hc : MoT.Conf st.intoAncestor dWin dWin := P104.comp_conf hP.1 hP.2.1
  have hD : points dWin = IGBlueprint.D := by rw [P104.ptsD, P104.ball_eq]
  exact MoT.S03A4.conf_opn hc _ (hD.symm ▸ hVD) hV

/-- The part of a domain outside its children is null. -/
lemma rest_null (hP : Placed A st) (hF : Fine st.branch.parent.disk.1) (hU : Cuts st.branch U)
    (h0 : am st.branch.parent.disk (Wh st.branch U)ᶜ = 0) :
    A (st.intoAncestor '' IGBlueprint.D \ st.intoAncestor '' Wh st.branch U) = 0 := by
  have hP0 := hP
  obtain ⟨h1, h2, h3, -⟩ := hP
  have hW : IsOpen (Wh st.branch U) := isOpen_biUnion fun n hx => by
    obtain ⟨ch, hch⟩ := Option.isSome_iff_exists.1 hx
    obtain ⟨k1, k2, -⟩ := hU.1 n ch hch
    exact chart_open k1 k2
  have hWD : Wh st.branch U ⊆ IGBlueprint.D := iUnion₂_subset fun n hx => by
    obtain ⟨ch, hch⟩ := Option.isSome_iff_exists.1 hx
    exact (hU.1 n ch hch).2.1
  have hO := image_open hP0 hW hWD
  have hm : MeasurableSet (st.intoAncestor '' IGBlueprint.D \ st.intoAncestor '' Wh st.branch U) :=
    (chart_open h1 h2).measurableSet.diff hO.measurableSet
  have h4 : A.restrict (st.intoAncestor '' IGBlueprint.D)
      (st.intoAncestor '' IGBlueprint.D \ st.intoAncestor '' Wh st.branch U) = 0 := by
    rw [← h3, Measure.map_apply_of_aemeasurable (fine_aem hF h1.1.continuousOn) hm]
    refine measure_mono_null (fun z hz => ?_) h0
    refine mem_compl fun hzW => ?_
    exact hz.2 (mem_image_of_mem _ hzW)
  rwa [Measure.restrict_apply hm, inter_eq_left.2 sdiff_subset] at h4

theorem placed_child (hP : Placed A st) (hF : Fine st.branch.parent.disk.1) (hU : Cuts st.branch U)
    (h0 : am st.branch.parent.disk (Wh st.branch U)ᶜ = 0) {n : ℕ} {ch : PinchDisk S05.D}
    (h : st.branch.exploration.offspring n = some ch) (u : ℝ) : Placed A (childLaunch st ch u) := by
  have hR := rest_null hP hF hU h0
  obtain ⟨c1, c2, c3, c4⟩ := hU.1 n ch h
  have hUo := chart_open c1 c2
  have hOn : IsOpen (st.intoAncestor '' U n) := image_open hP hUo c2
  have hsub : st.intoAncestor '' U n ⊆ st.intoAncestor '' IGBlueprint.D := image_mono c2
  have himg := image_child hU h
  have hφ := fine_aem hF hP.1.1.continuousOn
  have hmaps : MapsTo ch.chart IGBlueprint.D IGBlueprint.D := fun z hz => c2 (c1.2.mapsTo hz)
  unfold Placed
  change IsComponentChart ((st.intoAncestor ∘ ch.chart) '' IGBlueprint.D) (st.intoAncestor ∘ ch.chart) ∧
    (st.intoAncestor ∘ ch.chart) '' IGBlueprint.D ⊆ IGBlueprint.D ∧
    (am ch.disk).map (st.intoAncestor ∘ ch.chart) = A.restrict ((st.intoAncestor ∘ ch.chart) '' IGBlueprint.D) ∧
    A (frontier ((st.intoAncestor ∘ ch.chart) '' IGBlueprint.D)) = 0
  refine ⟨⟨hP.1.1.comp c1.1 hmaps, (hP.1.2.injOn.comp c1.2.injOn hmaps).bijOn_image⟩, ?_, ?_, ?_⟩
  · rw [himg]; exact hsub.trans hP.2.1
  · rw [himg]
    have hφ' : AEMeasurable st.intoAncestor ((am ch.disk).map ch.chart) := by rw [c4]; exact hφ.restrict
    rw [← AEMeasurable.map_map_of_aemeasurable hφ' (fine_aem c3 c1.1.continuousOn), c4]
    have e : (am st.branch.parent.disk).restrict (U n) =
        (am st.branch.parent.disk).restrict (st.intoAncestor ⁻¹' (st.intoAncestor '' U n)) := by
      refine Measure.restrict_congr_set ?_
      have hD : ∀ᵐ z ∂am st.branch.parent.disk, z ∈ IGBlueprint.D := by
        have := measure_eq_zero_iff_ae_notMem.1 (fine_null hF)
        exact this.mono fun z hz => not_not.1 hz
      filter_upwards [hD] with z hz
      refine propext ⟨fun hu => mem_image_of_mem _ hu, fun hu => ?_⟩
      obtain ⟨y, hy, hyz⟩ := hu
      exact hP.1.2.injOn (c2 hy) hz hyz ▸ hy
    rw [e, ← Measure.restrict_map_of_aemeasurable hφ hOn.measurableSet, hP.2.2.1,
      Measure.restrict_restrict hOn.measurableSet, inter_eq_left.2 hsub]
  · rw [himg]
    refine measure_mono_null ?_ (measure_union_null hP.2.2.2 hR)
    intro z hz
    rw [hOn.frontier_eq] at hz
    have hcl := closure_mono hsub hz.1
    by_cases hzV : z ∈ st.intoAncestor '' IGBlueprint.D
    · refine Or.inr ⟨hzV, fun hzW => ?_⟩
      obtain ⟨y, hy, rfl⟩ := hzW
      obtain ⟨m, hm, hym⟩ := mem_iUnion₂.1 hy
      obtain ⟨ch', hch'⟩ := Option.isSome_iff_exists.1 hm
      obtain ⟨d1, d2, -⟩ := hU.1 m ch' hch'
      by_cases hmn : m = n
      · subst hmn; exact hz.2 (mem_image_of_mem _ hym)
      · have hdis : Disjoint (st.intoAncestor '' U m) (st.intoAncestor '' U n) :=
          disjoint_image_image fun a ha b hb e =>
            disjoint_left.1 (hU.2 m n ch' ch hch' h hmn) ha (hP.1.2.injOn (d2 ha) (c2 hb) e ▸ hb)
        exact disjoint_left.1 (hdis.closure_right (image_open hP (chart_open d1 d2) d2))
          (mem_image_of_mem _ hym) hz.1
    · refine Or.inl ⟨hcl, fun hi => hzV (interior_subset hi)⟩

end step

theorem placed_all {w : RecursiveInput × ST3.LoopCollection} (hr : Fine w.1.1.1)
    (hw : ∀ v st, treeStates c w.1 v = some st → Fine st.branch.parent.disk.1 ∧
      ∃ U, Cuts st.branch U ∧ am st.branch.parent.disk (Wh st.branch U)ᶜ = 0) (v : Node) :
    ∀ st, treeStates c w.1 v = some st → Placed (am w.1.1) st := by
  induction v using List.reverseRecOn with
  | nil =>
    intro st h
    obtain rfl := (Option.some.inj h)
    have hi : id '' IGBlueprint.D = IGBlueprint.D := image_id _
    unfold Placed
    change IsComponentChart (id '' IGBlueprint.D) id ∧ id '' IGBlueprint.D ⊆ IGBlueprint.D ∧
      (am w.1.1).map id = (am w.1.1).restrict (id '' IGBlueprint.D) ∧
      am w.1.1 (frontier (id '' IGBlueprint.D)) = 0
    rw [hi]
    have hO : IsOpen IGBlueprint.D := by
      have hD : points dWin = IGBlueprint.D := by rw [P104.ptsD, P104.ball_eq]
      rw [← hD]; exact dWin.isOpen
    refine ⟨⟨differentiableOn_id, bijOn_id _⟩, subset_rfl, ?_, ?_⟩
    · rw [Measure.map_id]
      exact (Measure.restrict_eq_self_of_ae_mem ((measure_eq_zero_iff_ae_notMem.1 (fine_null hr)).mono
        fun z hz => not_not.1 hz)).symm
    · refine measure_mono_null (fun z hz => ?_) (fine_null hr)
      rw [hO.frontier_eq] at hz; exact hz.2
  | append_singleton v j ih =>
    intro st' h
    rw [states_snoc] at h
    obtain ⟨st, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨ch, h3, rfl⟩ := Option.map_eq_some_iff.1 h2
    obtain ⟨hF, U, hU, h0⟩ := hw v st h1
    exact placed_child (ih st h1) hF hU h0 h3 _

/-- **The tiling is exact**, sample by sample. -/
theorem exact_of {w : RecursiveInput × ST3.LoopCollection} (hr : Fine w.1.1.1)
    (hw : ∀ v st, treeStates c w.1 v = some st → Fine st.branch.parent.disk.1 ∧
      ∃ U, Cuts st.branch U ∧ am st.branch.parent.disk (Wh st.branch U)ᶜ = 0) :
    ExactAreaTiling (recursiveTiling c w) := by
  intro v hv
  obtain ⟨st, hst⟩ := Option.isSome_iff_exists.1 (show (treeStates c w.1 v).isSome = true from hv)
  obtain ⟨hF, U, hU, h0⟩ := hw v st hst
  have hP := placed_all hr hw v st hst
  have hdom : (recursiveTiling c w).domain v = st.intoAncestor '' IGBlueprint.D := by
    change recursiveDomain (treeStates c w.1) v = _
    simp only [recursiveDomain, hst]
  have hoff : ∀ j : children (recursiveTiling c w) v, ∃ ch, st.branch.exploration.offspring j = some ch := by
    intro j
    have hj : (treeStates c w.1 (v ++ [j.1])).isSome = true := j.2
    rw [states_snoc, hst, Option.bind_some, Option.isSome_map] at hj
    exact Option.isSome_iff_exists.1 hj
  have hch : ∀ n, (st.branch.exploration.offspring n).isSome → n ∈ children (recursiveTiling c w) v := by
    intro n hn
    change (treeStates c w.1 (v ++ [n])).isSome = true
    rw [states_snoc, hst, Option.bind_some, Option.isSome_map]; exact hn
  have hdj : ∀ j : children (recursiveTiling c w) v,
      (recursiveTiling c w).domain (v ++ [j.1]) = st.intoAncestor '' U j := by
    intro j
    obtain ⟨ch, h⟩ := hoff j
    change recursiveDomain (treeStates c w.1) _ = _
    have : treeStates c w.1 (v ++ [j.1]) = some (childLaunch st ch (w.1.2.2 (v ++ [j.1]))) := by
      rw [states_snoc, hst, Option.bind_some, h]; rfl
    simp only [recursiveDomain, this]
    exact image_child hU h
  have hfr : ∀ j : children (recursiveTiling c w) v, am w.1.1 (frontier (st.intoAncestor '' U j)) = 0 := by
    intro j
    obtain ⟨ch, h⟩ := hoff j
    have := (placed_child hP hF hU h0 h 0).2.2.2
    rw [← image_child hU h]; exact this
  have hun : ⋃ j : children (recursiveTiling c w) v, st.intoAncestor '' U j =
      st.intoAncestor '' Wh st.branch U := by
    rw [Wh, image_iUnion₂]
    refine subset_antisymm (iUnion_subset fun j => ?_) (iUnion₂_subset fun n hn => ?_)
    · obtain ⟨ch, h⟩ := hoff j
      exact subset_biUnion_of_mem (u := fun n => st.intoAncestor '' U n)
        (show j.1 ∈ {n | (st.branch.exploration.offspring n).isSome} by simp [h])
    · exact subset_iUnion (fun j : children (recursiveTiling c w) v => st.intoAncestor '' U j) ⟨n, hch n hn⟩
  have hR := rest_null hP hF hU h0
  have hopen : ∀ j : children (recursiveTiling c w) v, IsOpen (st.intoAncestor '' U j) := fun j => by
    obtain ⟨ch, h⟩ := hoff j
    obtain ⟨k1, k2, -⟩ := hU.1 _ ch h
    exact image_open hP (chart_open k1 k2) k2
  have hsub : ∀ j : children (recursiveTiling c w) v, st.intoAncestor '' U j ⊆ st.intoAncestor '' IGBlueprint.D :=
    fun j => by
      obtain ⟨ch, h⟩ := hoff j
      exact image_mono (hU.1 _ ch h).2.1
  have hd : Pairwise (Function.onFun Disjoint fun j : children (recursiveTiling c w) v => st.intoAncestor '' U j) := by
    intro i j hij
    obtain ⟨ch, h⟩ := hoff i
    obtain ⟨ch', h'⟩ := hoff j
    exact disjoint_image_image fun a ha b hb e =>
      disjoint_left.1 (hU.2 _ _ ch ch' h h' fun e => hij (Subtype.ext e)) ha
        (hP.1.2.injOn ((hU.1 _ ch h).2.1 ha) ((hU.1 _ ch' h').2.1 hb) e ▸ hb)
  have harea : (recursiveTiling c w).area = am w.1.1 := rfl
  have hres : (am w.1.1).restrict (st.intoAncestor '' IGBlueprint.D) =
      Measure.sum fun j : children (recursiveTiling c w) v => (am w.1.1).restrict (st.intoAncestor '' U j) := by
    rw [← Measure.restrict_iUnion hd fun j => (hopen j).measurableSet, hun]
    refine Measure.restrict_congr_set ?_
    exact ((ae_le_set.2 hR).antisymm (LE.le.eventuallySubset (hun ▸ iUnion_subset hsub)))
  simp only [hdom, hdj, harea]
  refine ⟨hP.2.2.2, by rw [hun]; exact hR, hres, ?_⟩
  rw [measure_closure_of_null_frontier hP.2.2.2]
  simp only [fun j => measure_closure_of_null_frontier (hfr j)]
  have := congrArg (fun m : Measure ℂ => m univ) hres
  simpa only [Measure.restrict_apply_univ, Measure.sum_apply _ MeasurableSet.univ] using this

theorem L5_8d_canonical_of' (h : CriticalFK.S07.P5_7) : CriticalFK.S07.L5_8d_canonical := by
  intro s c hs
  obtain ⟨hR, hT⟩ := h.2.1 s c hs
  have := hR.1
  filter_upwards [full_ae hs hT hR.2.1] with w hw
  exact exact_of hw.1.root hw.2

/-- **Lemma 5.8d**, from the second clause of Proposition 5.7. -/
theorem L5_8d_canonical_of (h : CriticalFK.S07.P5_7_repaired) : CriticalFK.S07.L5_8d_canonical :=
  L5_8d_canonical_of' h

end CriticalFK.P158
