import CriticalFK.P155Rule
import CriticalFK.P155Tree
import CriticalFK.P158Read
import CriticalFK.P170Unique
import CriticalFK.P166FieldLaw
import CriticalFK.P189Borel
import IGBlueprint.Lib.N11_4StrokesDown

/-! P155, part 23: the second clause of P5.7b: every node of the tree, with its TOTAL map into the ancestor. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped NNReal ENNReal Real
namespace CriticalFK.P155
open CriticalFK.S04 CriticalFK.S05 CriticalFK.S07 CriticalFK.P158

variable {c s : ℝ}

/-- The total map of a node, zero if the node is absent. -/
def nodeMap (c : ℝ) (v : Node) (x : RecursiveInput) : ℂ → ℂ :=
  match treeStates c x v with
  | none => fun _ => 0
  | some st => st.intoAncestor

theorem nodeMap_some {v : Node} {x : RecursiveInput} {st : LaunchState} (h : treeStates c x v = some st) : nodeMap c v x = st.intoAncestor := by
  simp only [nodeMap, h]
theorem nodeMap_none {v : Node} {x : RecursiveInput} (h : treeStates c x v = none) : nodeMap c v x = fun _ => 0 := by
  simp only [nodeMap, h]

theorem into_maps (d : S05.D) (J : Fld dWin) (U : Node → ℝ) (v : Node) : ∀ st, recursiveStates d c J U v = some st →
    MapsTo st.intoAncestor (points dWin) (points dWin) := by
  induction v using List.reverseRecOn with
  | nil =>
    intro st h
    obtain rfl := Option.some.inj h
    exact mapsTo_id _
  | append_singleton v j ih =>
    intro st' h
    obtain ⟨st, ch, h1, h2, rfl⟩ := rs_snoc.1 h
    obtain ⟨⟨dd, hb⟩, -⟩ := into_cases d v st h1
    rw [hb] at h2
    obtain ⟨g, -, -, -, hf, -⟩ := off_spec h2
    show MapsTo (st.intoAncestor ∘ ch.chart) _ _
    refine (ih st h1).comp ?_
    rw [hf]
    rcases chart_cases (bornRegion dd g (rationalPoint j)) with h4 | h4
    · exact (P104.comp_conf h4 (P100.region_sub dd g (rationalPoint j))).maps
    · rw [h4]; exact fun _ _ => zero_mem

theorem nodeMap_or (v : Node) (x : RecursiveInput) : Conf (nodeMap c v x) dWin dWin ∨ ∃ a ∈ points dWin, EqOn (nodeMap c v x) (fun _ => a) (points dWin) := by
  cases h : treeStates c x v with
  | none => exact Or.inr ⟨0, zero_mem, fun z _ => by rw [nodeMap_none h]⟩
  | some st =>
    rw [nodeMap_some h]
    rcases (into_cases x.1 v st h).2 with h1 | ⟨a, h1⟩
    · exact Or.inl h1.1
    · have h2 := into_maps x.1 x.2.1 x.2.2 v st h zero_mem
      rw [h1 zero_mem] at h2
      exact Or.inr ⟨a, h2, h1⟩

/-- **The map of a node does not see the field inside a compact part of its image.** -/
theorem nodeMap_swap {K : Set ℂ} {ds ds' : DiskState} {x : ℂ} {e : Fld dWin × (Node → ℝ)} (v : Node) (hK : IsCompact K) (S : SwapS K ds ds')
    (hc : Conf (nodeMap c v ((ds, x), e)) dWin dWin) (hKs : K ⊆ nodeMap c v ((ds, x), e) '' points dWin) :
    nodeMap c v ((ds', x), e) = nodeMap c v ((ds, x), e) := by
  cases h : treeStates c ((ds, x), e) v with
  | none => exact (not_const hc (a := 0) fun z _ => by rw [nodeMap_none h]).elim
  | some st =>
    rw [nodeMap_some h] at hc hKs ⊢
    obtain ⟨st', h1, h2, -⟩ := node_swap hK S v st h hc hKs
    rw [nodeMap_some (show treeStates c ((ds', x), e) v = some st' from h1), h2]

/-! ## Measurability -/

theorem meas_into {Ω : Type} [MeasurableSpace Ω] {X : Ω → RecursiveInput × ST3.LoopCollection} {G : List ℕ → Ω → CriticalBranch}
    (R : Rd s c X G) (v : Node) {y : ℂ} (hy : y ∈ IGBlueprint.D) : Measurable fun ω => nodeMap c v (X ω).1 y := by
  classical
  refine glue (M := fun a => Rd.Mn c X a v) (fun a => R.meas_Mn a v) (fun a => R.meas_anc a y hy) ?_ (y := 0) ?_
  · intro a ω h
    obtain ⟨st, h1, -, h3⟩ := R.state_at h
    have h0 : X ω ∈ Lb c a := h.1
    simp only [ite_eq_left h0]
    rw [nodeMap_some h1, h3]
  · intro ω h
    have hn : treeStates c (X ω).1 v = none := by
      by_contra hn
      obtain ⟨a, ha⟩ := (R.state_iff ω v).1 (Option.isSome_iff_ne_none.2 hn)
      exact h a ha
    rw [nodeMap_none hn]

variable {Q : Measure (RecursiveInput × ST3.LoopCollection)}

theorem into_aem (hs : 0 < s) (hT : TreeMarkedLaw s Q c) (h0 : Q.map Prod.fst = recursiveInputLaw s c) (v : Node) {y : ℂ}
    (hy : y ∈ IGBlueprint.D) : AEMeasurable (fun w => nodeMap c v w.1 y) Q := by
  choose L hL1 hL2 hL3 using fun a => (nodes_ok hT a).1.exists_measurable_superset_ae_eq
  let G := fun a => (aem_branch hT a).mk _
  have h1 : ∀ᵐ w ∂Q, ∀ a, (w ∈ Lb c a ↔ w ∈ L a) ∧ (w ∈ Lb c a → jumpBranch c w a = G a w) := by
    refine ae_all_iff.2 fun a => ?_
    filter_upwards [hL3 a, (ae_restrict_iff'₀ (nodes_ok hT a).1).1 (aem_branch hT a).ae_eq_mk] with w e1 e2
    exact ⟨(iff_of_eq e1).symm, e2⟩
  have h2 := (nice_ae hs hT h0).and h1
  obtain ⟨t, ht1, ht2, ht3⟩ := exists_measurable_superset_of_null (ae_iff.1 h2)
  have hE : ∀ w : ↥tᶜ, Nice s c w.1 ∧ ∀ a, (w.1 ∈ Lb c a ↔ w.1 ∈ L a) ∧ (w.1 ∈ Lb c a → jumpBranch c w.1 a = G a w.1) := fun w => by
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
  have h3 := aemeasurable_restrict_of_measurable_subtype (μ := Q) (f := fun w => nodeMap c v w.1 y) ht2.compl (meas_into R v hy)
  have h4 : Q.restrict tᶜ = Q := Measure.restrict_eq_self_of_ae_mem (measure_eq_zero_iff_ae_notMem.1 ht3)
  rwa [h4] at h3

/-! ## The clause -/

theorem clause2 (h : S07.P5_7_repaired) (s c : ℝ) (hs : 0 < s) : ∀ᵐ w ∂recursiveCoupling s c, RecursiveProxy c w := by
  obtain ⟨hR, hT⟩ := h.2.1 s c hs
  have pQ := hR.1
  have h0 := hR.2.1
  have pG := P166.gff_prob c
  have pu : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  have pt : IsProbabilityMeasure freshTreeUniforms := by unfold freshTreeUniforms; infer_instance
  have sF : StandardBorelSpace (Fld dWin) := LQGMetric.standardBorelSpace_distOn _
  have sD : StandardBorelSpace S05.D := by
    have := P189.finite_standard (X := ℂ)
    have : StandardBorelSpace StripField := LQGMetric.standardBorelSpace_distOn _
    exact inferInstanceAs (StandardBorelSpace ((StripField × FiniteMeasure ℂ × FiniteMeasure ℂ) × ℂ))
  have mF : ∀ v, ∀ z ∈ points dWin, AEMeasurable (fun x => nodeMap c v x z) (recursiveInputLaw s c) := fun v z hz => by
    rw [← h0]
    refine IGBlueprint.Lib.N11_4Strokes.aemeasurable_of_comp measurable_fst.aemeasurable (into_aem hs hT h0 v (y := z) ?_) (ae_of_all _ fun _ => rfl)
    rwa [P104.ball_eq, ← P104.ptsD]
  have key : ∀ v, ∀ᵐ x ∂recursiveInputLaw s c, ∀ e : DiskState, (Conf (nodeMap c v x) dWin dWin →
      unitField 2 e = chg 2 dWin (nodeMap c v x) (unitField 2 x.1.1)) → ProxyChange x.1.1 e (nodeMap c v x) := fun v =>
    ae_rule hs (E := Fld dWin × (Node → ℝ)) (η := (gffLaw dWin (fun _ => c)).prod freshTreeUniforms) (F := nodeMap c v) (A := univ) (mF v) (nodeMap_or v)
      (ae_of_all _ fun _ => mem_univ _) fun K ds ds' x e hK S _ hc hKs => by rw [nodeMap_swap v hK S hc hKs]; exact fun _ _ => rfl
  have h1 := ae_all_iff.2 key
  rw [← h0] at h1
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h1] with w hw v st hst
  have h2 := hw v st.branch.parent.disk.1
  rw [nodeMap_some hst] at h2
  refine h2 fun hc => ?_
  rcases (into_cases w.1.1 v st hst).2 with h3 | ⟨a, h3⟩
  · exact h3.2
  · exact (not_const hc h3).elim

end CriticalFK.P155
