import CriticalFK.P475Read
import CriticalFK.P475Swap

/-! P475: **measurability along the numeric tree**: the map of a node, its (clipped) branch, and the event that a jump address `a` leads to
the node `v`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P475
open S05 S44
open S07 (CriticalBranch LaunchState RecursiveInput cutReadout cutIndex freshMarked recursiveInputLaw)
open P463 (clB)

/-- A function which is known on countably many events and constant elsewhere. -/
theorem glue_ae {α β ι : Type} [MeasurableSpace α] [MeasurableSpace β] [Countable ι] {μ : Measure α} {E : ι → Set α} {f : α → β}
    (h : ∀ i, AEMeasurable f (μ.restrict (E i))) (mE : ∀ i, MeasurableSet (E i)) {y : β} (h0 : ∀ᵐ w ∂μ, (∀ i, w ∉ E i) → f w = y) : AEMeasurable f μ := by
  let E' : Option ι → Set α := fun o => o.elim (⋃ i, E i)ᶜ E
  have e : (⋃ o, E' o) = univ := eq_univ_of_forall fun w => by
    by_cases hw : w ∈ ⋃ i, E i
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hw; exact mem_iUnion.2 ⟨some i, hi⟩
    · exact mem_iUnion.2 ⟨none, hw⟩
  rw [← Measure.restrict_univ (μ := μ), ← e]
  refine aemeasurable_iUnion_iff.2 fun o => ?_
  cases o with
  | some i => exact h i
  | none =>
    refine (aemeasurable_const (b := y)).congr ?_
    refine (ae_restrict_iff' (MeasurableSet.iUnion mE).compl).2 (h0.mono fun w hw hn => ?_)
    exact (hw fun i hi => hn (mem_iUnion.2 ⟨i, hi⟩)).symm

section Tree
variable (I : Inp) {s : ℝ} (hs : 0 < s) (c : ℝ)
include I hs

omit I hs in
theorem fin_K (s : ℝ) : IsFiniteMeasure (S05.K 2 s) := ⟨(P101.K_le (Or.inr rfl) s).trans_lt ENNReal.one_lt_top⟩

/-- The stations of the numeric tree. -/
theorem num_stations (v : S07.Node) : ∃ (_ : IsFiniteMeasure (S05.K 2 s)) (ι : Type) (_ : Countable ι) (S : ι → Stn byNum (S05.K 2 s) c v),
    ∀ᵐ w ∂recursiveInputLaw s c, (∀ i, w ∉ (S i).E) → nd byNum c w v = none := by
  have hF := fin_K s
  have h0 : ∀ᵐ l ∂Measure.dirac s, 0 < l := (ae_dirac_iff measurableSet_Ioi).2 hs
  obtain ⟨ι, _, S, -, h⟩ := stations I (num_choosy I.map) h0 (near_K hs) c v
  refine ⟨hF, ι, inferInstance, S, h.mono fun w hw hn => ?_⟩
  by_contra h1
  obtain ⟨i, hi⟩ := hw (Option.isSome_iff_ne_none.2 h1)
  exact hn i hi

/-- The map of a node is measurable. -/
theorem nmap_aem (v : S07.Node) {z : ℂ} (hz : z ∈ points dWin) : AEMeasurable (fun w => nmap c v w z) (recursiveInputLaw s c) := by
  obtain ⟨hF, ι, _, S, h⟩ := num_stations I hs c v
  refine glue_ae (E := fun i => (S i).E) (y := 0) (fun i => ?_) (fun i => (S i).mE) (h.mono fun w hw hn => by rw [nmap_none (hw hn)])
  have m : Measurable fun w => (S i).ψ ((S i).X w) z := ((S i).mψ z hz).comp (S i).law.measurable.fst
  exact m.aemeasurable.congr ((S i).state.mono fun w hw => by show _ = nmap c v w z; rw [nmap_some hw])

/-- The branch at a node of the numeric tree. -/
def nbr (c : ℝ) (v : S07.Node) (w : RecursiveInput) : CriticalBranch := treeBranch c (w, default) v

omit I hs in
theorem nbr_some {v : S07.Node} {w : RecursiveInput} {st : LaunchState} (h : nd byNum c w v = some st) : nbr c v w = st.branch := by
  unfold nbr treeBranch
  rw [show treeStates c (w, (default : ST3.LoopCollection)).1 v = some st from (tree_nd c w v).trans h]

omit I hs in
theorem nbr_none {v : S07.Node} {w : RecursiveInput} (h : nd byNum c w v = none) :
    nbr c v w = S07.emptyBranch S05.D (S07.parentComponent (S07.geometricMarks 0 0)) := by
  unfold nbr treeBranch
  rw [show treeStates c (w, (default : ST3.LoopCollection)).1 v = none from (tree_nd c w v).trans h]

theorem nbr_aem (v : S07.Node) : AEMeasurable (fun w => clB (nbr c v w)) (recursiveInputLaw s c) := by
  obtain ⟨hF, ι, _, S, h⟩ := num_stations I hs c v
  refine glue_ae (E := fun i => (S i).E) (y := clB (S07.emptyBranch S05.D (S07.parentComponent (S07.geometricMarks 0 0)))) (fun i => ?_)
    (fun i => (S i).mE) (h.mono fun w hw hn => by rw [nbr_none c (hw hn)])
  obtain ⟨ρ', _, h1, hn'⟩ := (S i).near
  have m := (clB_ae I.map (mkd_marks (hn'.ok h1))).comp_quasiMeasurePreserving ((S i).smpl_law I).quasiMeasurePreserving
  exact m.congr ((S i).state.mono fun w hw => by show _ = clB (nbr c v w); rw [nbr_some c hw]; rfl)

/-! ## The jump addresses -/

/-- The node with the jump address `a`. -/
def jnode (c : ℝ) (a : List ℕ) (w : RecursiveInput) : Option S07.Node := jumpNode c (w, default) a

omit I hs in
theorem jnode_eq (a : List ℕ) (w : RecursiveInput × ST3.LoopCollection) : jumpNode c w a = jnode c a w.1 := rfl

omit I hs in
theorem jnode_snoc (a : List ℕ) (k : ℕ) (w : RecursiveInput) :
    jnode c (a ++ [k]) w = (jnode c a w).bind fun v => (cutIndex (nbr c v w) k).map fun n => v ++ [n] := by
  unfold jnode S44.jumpNode
  rw [List.foldl_append]; rfl

theorem jnode_null (a : List ℕ) : ∀ v, NullMeasurableSet {w | jnode c a w = some v} (recursiveInputLaw s c) := by
  induction a using List.reverseRecOn with
  | nil => intro v; exact (MeasurableSet.const (some [] = some v)).nullMeasurableSet
  | append_singleton a k ih =>
    intro v'
    have e : {w | jnode c (a ++ [k]) w = some v'} = ⋃ v : S07.Node, ⋃ n : ℕ, ⋃ _ : v ++ [n] = v', {w | jnode c a w = some v} ∩ {w | cutIndex (nbr c v w) k = some n} := by
      ext w
      simp only [mem_ofPred_eq, jnode_snoc, Option.bind_eq_some_iff, Option.map_eq_some_iff, mem_iUnion, mem_inter_iff, exists_prop]
      constructor
      · rintro ⟨v, h1, n, h2, h3⟩; exact ⟨v, n, h3, h1, h2⟩
      · rintro ⟨v, n, h3, h1, h2⟩; exact ⟨v, h1, n, h2, h3⟩
    rw [e]
    refine .iUnion fun v => .iUnion fun n => .iUnion fun _ => (ih v).inter ?_
    have h := (nbr_aem I hs c v).nullMeasurableSet_preimage (meas_cutIndex k n)
    convert h using 1
    ext w
    exact (cutIndex_clip _ _ _).symm

omit I hs in
/-- A node with a jump address exists. -/
theorem jnode_some (a : List ℕ) (w : RecursiveInput) : ∀ v, jnode c a w = some v → ∃ st, nd byNum c w v = some st := by
  induction a using List.reverseRecOn with
  | nil => intro v h; obtain rfl := Option.some.inj h; exact ⟨_, rfl⟩
  | append_singleton a k ih =>
    intro v' h
    rw [jnode_snoc] at h
    obtain ⟨v, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨n, h3, rfl⟩ := Option.map_eq_some_iff.1 h2
    obtain ⟨st, hst⟩ := ih v h1
    rw [nbr_some c hst] at h3
    obtain ⟨ch, -, hc⟩ := index_child h3
    refine ⟨childLaunch st ch (w.2.2 (v ++ [n])), ?_⟩
    rw [nd_snoc, hst, Option.bind_some, show byNum st.branch n = some ch from hc]; rfl

end Tree

end CriticalFK.P475
