import CriticalFK.P475Loops
import CriticalFK.P38HeightTree
import CriticalFK.P38S43Readout
import CriticalFK.P204Kernels
import CriticalFK.S44StatementsTexts
import CriticalFK.P158Law

/-! P475: **the recursion with the nested loops** (`S44.R_coupling`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P475
open S44 S10
open S43 (nodeState nodeLayer ActiveNode IsNestedReadout)
open S07 (freshMarked CriticalBranch LaunchState RecursiveInput SignedNesting recursiveInputLaw)
open S05 (PinchDisk)

/-! ## The nodes -/

theorem station_ok (I : Inp) (hG : Q13_grid) {pk : Pick} {μ : Measure S05.D} [IsFiniteMeasure μ] {c : ℝ} {v : S07.Node} (S : Stn pk μ c v) :
    ∀ᵐ w ∂(Lw μ c).restrict S.E, NdOK w.2.1 ⟨branchInField (freshMarked (S.m (S.X w)) (w.2.2 v)) S.b (S.fld w), S.fld w, S.b, S.ψ (S.X w)⟩ := by
  have hTV : P201.TV := ⟨I.tv.1, I.tv.2.1⟩
  have hP := level_prob S.b
  have hP' := level_prob c
  have hfin : IsFiniteMeasure (Lw μ c) := by
    show IsFiniteMeasure (μ.prod ((levelLaw c).prod S07.freshTreeUniforms)); infer_instance
  have h1 : MeasurePreserving (fun w => (S.X w, S.fld w)) ((Lw μ c).restrict S.E) (S.κ.prod (levelLaw S.b)) :=
    ((MeasurePreserving.id S.κ).prod measurePreserving_fst).comp S.law
  have h2 := random_good hTV S.conf S.mψ (J0 := fun w : RecursiveInput => w.2.1) measurable_snd.fst h1 S.pull
  filter_upwards [h2, S.pull, S.reg (always_kd I hG)] with w a1 a2 a3
  exact ⟨S.conf _, a1, a2, a3.2, a3.1.const⟩

/-- **Every node of the tree is regular.** -/
theorem all_ok (I : Inp) (hG : Q13_grid) {s : ℝ} (hs : 0 < s) (c : ℝ) :
    ∀ᵐ w ∂recursiveInputLaw s c, ∀ v st, nd byNum c w v = some st → NdOK w.2.1 st := by
  have hF : IsFiniteMeasure (S05.K 2 s) := ⟨(P101.K_le (Or.inr rfl) s).trans_lt ENNReal.one_lt_top⟩
  have h0 : ∀ᵐ l ∂Measure.dirac s, 0 < l := (ae_dirac_iff measurableSet_Ioi).2 hs
  exact ae_all_iff.2 fun v => ae_station I (num_choosy I.map) h0 (near_K hs) c v (R := fun w st => NdOK w.2.1 st) fun S => station_ok I hG S

/-! ## The nesting -/

/-- The nesting trees of the shifted field. -/
def Shift (c : ℝ) (k : Fld dWin) : Prop := ∀ s, (ActiveNode dWin c (P38.fieldHeightEquiv dWin c k) s ↔ ActiveNode dWin 0 k s) ∧
  (ActiveNode dWin 0 k s → (nodeState dWin c (P38.fieldHeightEquiv dWin c k) s).1 = (nodeState dWin 0 k s).1)

theorem ae_shift (h1 : S43.U6_1a) (c : ℝ) : ∀ᵐ k ∂levelLaw 0, Shift c k := by
  filter_upwards [P38.s43_ae_node_heightCompatible h1 (U := dWin) P465.dom_disk 0 c] with k hk s
  have h := P38.heightCompatible_tree hk s
  rw [zero_add] at h
  simp only [← P38.s43_nodeState, ← P38.s43_activeNode] at h
  exact ⟨h.1, fun ha => by rw [h.2 ha]⟩

theorem nesting_of {c : ℝ} {k : Fld dWin} {Γ : ST3.LoopCollection} (hh : Shift c k) (hr : IsNestedReadout dWin 0 k Γ) :
    SignedNesting c (P38.fieldHeightEquiv dWin c k) Γ := by
  set J := P38.fieldHeightEquiv dWin c k with hJ
  obtain ⟨e, he⟩ := hr
  let T : {p : S07.Node × ℕ // decide (ActiveNode dWin c J p.1.reverse) = true ∧
      CellIndex (nodeState dWin c J p.1.reverse).1 (nodeLayer dWin c J p.1.reverse) p.2} → {s : List ℕ // s ≠ [] ∧ ActiveNode dWin 0 k s} :=
    fun p => ⟨p.1.2 :: p.1.1.reverse, List.cons_ne_nil _ _, (hh _).1.1 ⟨of_decide_eq_true p.2.1, p.2.2⟩⟩
  have hT : Function.Bijective T := by
    constructor
    · rintro ⟨⟨v, n⟩, h⟩ ⟨⟨v', n'⟩, h'⟩ e'
      have e1 := congrArg Subtype.val e'
      obtain ⟨e2, e3⟩ := List.cons.inj e1
      have e2' : n = n' := e2
      have e3' : v = v' := List.reverse_injective e3
      subst e2' e3'; rfl
    · rintro ⟨s, hs, ha⟩
      cases s with
      | nil => exact absurd rfl hs
      | cons n t =>
        obtain ⟨k1, k2⟩ := (hh (n :: t)).1.2 ha
        refine ⟨⟨(t.reverse, n), ?_, ?_⟩, Subtype.ext ?_⟩
        · show decide (ActiveNode dWin c J t.reverse.reverse) = true
          rw [List.reverse_reverse]; exact decide_eq_true k1
        · show CellIndex (nodeState dWin c J t.reverse.reverse).1 (nodeLayer dWin c J t.reverse.reverse) n
          rw [List.reverse_reverse]; exact k2
        · show n :: t.reverse.reverse = n :: t
          rw [List.reverse_reverse]
  refine ⟨fun v => (nodeState dWin c J v.reverse).1, fun v => nodeLayer dWin c J v.reverse, fun v => (nodeState dWin c J v.reverse).2,
    fun v => decide (ActiveNode dWin c J v.reverse), rfl, rfl, decide_eq_true trivial, fun v _ => rfl, fun v n => ?_, fun v n _ => ?_,
    (Equiv.ofBijective T hT).trans e, fun p => ?_⟩
  · show decide (ActiveNode dWin c J (v ++ [n]).reverse) = true ↔ _
    rw [List.reverse_append]
    show decide (ActiveNode dWin c J (n :: v.reverse)) = true ↔ _
    rw [decide_eq_true_iff, decide_eq_true_iff]; exact Iff.rfl
  · show (nodeState dWin c J (v ++ [n]).reverse).1 = _ ∧ (nodeState dWin c J (v ++ [n]).reverse).2 = _
    rw [List.reverse_append]; exact ⟨rfl, rfl⟩
  · have h1 := (he (T p)).2
    have h2 := (hh (T p).1).2 (T p).2.2
    rw [← h2] at h1
    exact h1

/-! ## The coupling -/

theorem disk_one : onSphere dWin = S43.disk 1 := by
  show OnePoint.some '' points dWin = _
  rw [P465.pts]; rfl

/-- **The recursion with the nested loops.** -/
theorem coupling_exists (I : Inp) (hG : Q13_grid) (hN : S43.NestedDisk) {s : ℝ} (hs : 0 < s) (c : ℝ) :
    ∃ Q, S44.IsRecursiveCoupling s c Q := by
  have hK : IsProbabilityMeasure (S05.K 2 s) := P101.K_prob P158.l44 (Or.inr rfl) hs
  have hP := level_prob c
  have hP0 := level_prob 0
  have hL : IsProbabilityMeasure (recursiveInputLaw s c) := by
    show IsProbabilityMeasure ((S05.K 2 s).prod ((levelLaw c).prod S07.freshTreeUniforms)); infer_instance
  have hD : S43.BoundedDisk dWin := P465.dom_disk
  obtain ⟨ν, hν, -⟩ := hN.1 dWin hD
  obtain ⟨F, mF, eF, hF⟩ := P38.s43_disk_witness hν
  set F' := mF.mk F with hF'
  have mF' : Measurable F' := mF.measurable_mk
  have eF' : (levelLaw 0).map F' = (ν : Measure ST3.LoopCollection) := by rw [← eF]; exact (Measure.map_congr mF.ae_eq_mk).symm
  let σ := P38.fieldHeightEquiv dWin c
  have hσ : (levelLaw c).map σ.symm = levelLaw 0 := by
    have h := P38.gff_map_fieldHeightEquiv (U := dWin) (P201.adm hD.2) 0 c
    rw [zero_add] at h
    have h' : (levelLaw 0).map σ = levelLaw c := h
    rw [← h', Measure.map_map σ.symm.measurable σ.measurable]
    convert Measure.map_id using 2
    funext k; exact σ.symm_apply_apply k
  let g : RecursiveInput → ST3.LoopCollection := fun w => F' (σ.symm w.2.1)
  have mJ : Measurable fun w : RecursiveInput => σ.symm w.2.1 := σ.symm.measurable.comp measurable_snd.fst
  have mg : Measurable g := mF'.comp mJ
  have hJ : (recursiveInputLaw s c).map (fun w => σ.symm w.2.1) = levelLaw 0 := by
    have h1 : MeasurePreserving (fun w : RecursiveInput => w.2.1) (recursiveInputLaw s c) (levelLaw c) :=
      measurePreserving_fst.comp measurePreserving_snd
    rw [← hσ, ← h1.map_eq, Measure.map_map σ.symm.measurable h1.measurable]; rfl
  have mG : Measurable fun w : RecursiveInput => (w, g w) := measurable_id.prodMk mg
  have := ST3.collection_polish
  have hemb : MeasurableEmbedding fun w : RecursiveInput => (w, g w) := P204.measurableEmbedding_graph mg
  have hr : ∀ᵐ w ∂recursiveInputLaw s c, IsNestedReadout dWin 0 (σ.symm w.2.1) (g w) ∧ Shift c (σ.symm w.2.1) := by
    refine ae_pull mJ hJ (p := fun k => IsNestedReadout dWin 0 k (F' k) ∧ Shift c k) ?_
    filter_upwards [hF, mF.ae_eq_mk, ae_shift I.tv c] with k k1 k2 k3
    exact ⟨by rw [show F' k = F k from k2.symm]; exact k1.1, k3⟩
  refine ⟨(recursiveInputLaw s c).map fun w => (w, g w), (Measure.isProbabilityMeasure_map_iff mG.aemeasurable).2 hL, ?_, ?_, ν, ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst mG]; exact Measure.map_id
  · refine hemb.ae_map_iff.2 ?_
    filter_upwards [hr] with w hw
    have h := nesting_of hw.2 hw.1
    rwa [σ.apply_symm_apply] at h
  · rw [← disk_one]; exact hν
  · rw [Measure.map_map measurable_snd mG, ← eF', ← hJ, Measure.map_map mF' mJ]; rfl
  · refine hemb.ae_map_iff.2 ?_
    filter_upwards [hr, all_ok I hG hs c] with w hw hO v st hv j ch hc hp
    rw [show S44.treeStates c (w, g w).1 v = nd byNum c w v from tree_nd c w v] at hv
    obtain ⟨t, It⟩ := inv_all hO v st hv
    obtain ⟨m, h1, -, h3⟩ := loop_trace (hO v st hv) It hc hp
    have hs' := hw.2 (m :: t)
    rw [show P38.fieldHeightEquiv dWin c (σ.symm w.2.1) = w.2.1 from σ.apply_symm_apply _] at hs'
    obtain ⟨e, he⟩ := hw.1
    have ha := hs'.1.1 h1
    refine ⟨e ⟨m :: t, List.cons_ne_nil _ _, ha⟩, ?_⟩
    rw [(he _).2, h3]
    show _ = frontier (onSphere (nodeState dWin 0 (σ.symm w.2.1) (m :: t)).1)
    rw [← hs'.2 ha]

/-- **`S44.R_coupling`.** -/
theorem coupling (I : Inp) (hG : Q13_grid) (hN : S43.NestedDisk) : S44.R_coupling := by
  intro s c hs
  have h := coupling_exists I hG hN hs c
  unfold S44.recursiveCoupling
  rw [dite_eq_left h]; exact h.choose_spec

end CriticalFK.P475
