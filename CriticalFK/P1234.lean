import CriticalFK.P1234Build
import CriticalFK.P1234Record
import CriticalFK.P1156Plan
import CriticalFK.P1019Rigidity

/-! P1234: the first gap of the plan of P1156, the full law given the record of one cell. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1234
open S10 P801 P203
open P201 (gv Presc Ident off cel idx clip clip_eq mem_cel cel_le off_le mem_cel_ix)
open P1134 (Split)

/-- A cell of an open set splits off. -/
theorem split_cel (O : Window) (i : ℕ) : Split O (cel O i) := by
  refine ⟨P201.rest O i, ?_, ?_⟩
  · ext z
    refine ⟨fun hz => ?_, fun hz => hz.elim (fun h => cel_le _ _ h) fun h => h.1⟩
    by_cases hi : P201.ix O z = i
    · have hv := mem_cel_ix hz; rw [hi] at hv; exact Or.inl hv
    · exact Or.inr ⟨hz, hi⟩
  · exact Set.disjoint_left.2 fun z h1 h2 => h2.2 (mem_cel.1 h1).2.1

/-- The constant prescription of the root. -/
theorem presc_const {U : Window} (c : ℝ) :
    Presc U |c| (fun (_ : Unit) _ => c) (fun _ => U) :=
  ⟨fun _ => measurable_const, fun _ _ => le_rfl, fun _ => le_rfl, fun _ => measurable_const,
    fun _ => measurable_const⟩

/-- The identity of characters passes to a sample of the field. -/
theorem ident_pull {Ω R : Type} [MeasurableSpace Ω] [MeasurableSpace R] {P : Measure Ω} {U : Window}
    {μ : Measure (Fld U)} {h : Ω → Fld U} (hh : Measurable h) (hl : P.map h = μ) {r : Fld U → R}
    (hr : Measurable r) {B : ℝ} {m : R → ℂ → ℝ} {W : R → Window} (hp : Presc U B m W)
    (hI : Ident μ (fun k => k) r m W) : Ident P h (fun ω => r (h ω)) m W := by
  intro C hC φ
  have h1 := hI C hC φ
  have mc : Measurable fun k : Fld U => cis (k φ) :=
    Lib.N27_1Fin.cis_cont.measurable.comp (LQGMetric.measurable_distOn_apply φ)
  have md : Measurable fun k : Fld U =>
      charGaussian (∫ z, m (r k) z * φ z) (gv (W (r k) : Set ℂ) φ) := (hp.meas φ).comp hr
  rw [← hl, setIntegral_map (hr hC) mc.aestronglyMeasurable hh.aemeasurable,
    setIntegral_map (hr hC) md.aestronglyMeasurable hh.aemeasurable] at h1
  exact h1

theorem cellKernel_of (hF : S43.U6_1a) : P1156.CellKernel := by
  intro Ω mΩ P hP U hU c h T hT s
  have hl : P.map h = gffLaw U fun _ => c := P1019.fullGibbs_field_law hF hT
  have hh : Measurable h := hT.1
  have hG := Lib.N25_2.gff_gffLaw (P201.adm hU.2) (m := fun _ => c)
    (continuous_const.locallyIntegrable.locallyIntegrableOn _)
  have hsam := P1019.ae_fullGibbs_sample hF hT
  have pull : ∀ {p : Fld U → Prop}, (∀ᵐ k ∂gffLaw U (fun _ => c), p k) → ∀ᵐ ω ∂P, p (h ω) :=
    fun {p} hp => ae_of_ae_map hh.aemeasurable (by rw [hl]; exact hp)
  have hint : ∀ φ : Test U, Integrable (fun ω => h ω φ) P := fun φ => by
    have h1 : Integrable (fun k : Fld U => k φ) (gffLaw U fun _ => c) := Lib.N26_1Fin.gff_integrable hG φ
    rw [← hl] at h1
    exact (integrable_map_measure (LQGMetric.measurable_distOn_apply φ).aestronglyMeasurable
      hh.aemeasurable).1 h1
  -- the hierarchy at a sample, in the words of P38
  have hact : ∀ (k : Fld U) (t : Address), (diskHierarchy U c k).active t ↔ P38.ActiveNode U c k t :=
    fun k t => by
      show decide (S43.ActiveNode U c k t) = true ↔ _
      rw [decide_eq_true_eq, P38.s43_activeNode]
  have hsta : ∀ (k : Fld U) (t : Address), (diskHierarchy U c k).state t = P38.nodeState U c k t :=
    fun k t => P38.s43_nodeState U c k t
  have hlay : ∀ (k : Fld U) (t : Address), (diskHierarchy U c k).layer t = P38.nodeLayer U c k t :=
    fun k t => P38.s43_nodeLayer U c k t
  have hdisk : ∀ᵐ ω ∂P, (T ω).active s → S43.BoundedDisk (nodeWindow (T ω) s) := by
    filter_upwards [hsam, pull (P38.s43_ae_node_boundedDisk hF hU c)] with ω h1 h2 hω
    rw [h1] at hω ⊢
    unfold nodeWindow
    rw [hsta]
    exact h2 s ((hact _ _).1 hω)
  suffices H : ∃ g : Ω → Fld U, FullRecordOn (cellRecord U h T s) P U {ω | (T ω).active s} h g
      (fun ω => nodeWindow (T ω) s) ∧
      ∀ᵐ ω ∂P, (T ω).active s → ∀ θ : Test U, tsupport θ ⊆ points (nodeWindow (T ω) s) →
        g ω θ = nodeHeight (T ω) s * ∫ z, θ z by
    obtain ⟨g, h1, h2⟩ := H
    exact ⟨g, h1, by filter_upwards [hdisk, h2] with ω a b hω using ⟨a hω, b hω⟩⟩
  cases s with
  | nil =>
    have hr0 : ∀ᵐ ω ∂P, (T ω).active [] ∧ (T ω).state [] = (U, c) := by
      filter_upwards [hsam] with ω h1
      rw [h1, hact, hsta]
      exact ⟨trivial, rfl⟩
    refine cell_full (r := fun _ : Ω => ()) (B := |c|) (m := fun _ _ => c) (V := fun _ => U)
      hU.2 hh hT.2.1 hint measurable_const measurable_const (presc_const c) ?_ ?_ ?_ ?_
    · refine ident_pull (r := fun _ => ()) hh hl measurable_const (presc_const c) ?_
      intro C _ φ
      by_cases hC : () ∈ C
      · have e : (fun _ : Fld U => ()) ⁻¹' C = univ := eq_univ_of_forall fun _ => hC
        have : IsProbabilityMeasure (gffLaw U fun _ => c) := P201.gff_prob hU.2 c
        rw [e, Measure.restrict_univ, integral_const, probReal_univ, one_smul]
        have h1 : ∫ k, cis (k φ) ∂gffLaw U (fun _ => c) =
          charGaussian (∫ z, c * φ z) (gv (points U) φ) := Lib.N26_1Fin.gff_char (P201.adm hU.2) hG φ
        exact h1
      · have e : (fun _ : Fld U => ()) ⁻¹' C = ∅ := eq_empty_of_forall_notMem fun _ h => hC h
        rw [e]; simp
    · intro S _
      refine ⟨{_x | (U, c) ∈ S}, MeasurableSet.const _, ?_⟩
      filter_upwards [hr0] with ω h1
      refine propext ⟨fun h2 => ?_, fun h2 => ⟨h1.1, ?_⟩⟩
      · have h3 := h2.2
        rw [h1.2] at h3; exact h3
      · rw [h1.2]; exact h2
    · rintro t ⟨a, ha, he⟩
      exact absurd (List.append_eq_nil_iff.1 he).1 ha
    · filter_upwards [hr0] with ω h1 _
      unfold nodeWindow nodeHeight
      rw [h1.2]
      refine ⟨⟨⊥, ?_, ?_⟩, fun _ _ => rfl, fun z h2 h3 => absurd h2 h3⟩
      · exact (union_empty _).symm
      · exact Set.disjoint_empty _
  | cons i t =>
    have hrev := generationLayer_reveals hF hU c t.length
    have hB := generationBound_nonneg c t.length
    have hp := P201.presc_layer (U := U) hU.2 hB
    have hI := hrev.idt hB fun s hs => abs_le.2 hs
    -- events of the field which the layer decides, on the sample space
    have tr : ∀ (S : Set Ω) (A : Set (Fld U)), MeasurableSet[Dec U c t.length] A →
        (∀ᵐ ω ∂P, ω ∈ S ↔ h ω ∈ A) →
        MeasurableSet[P1078.recordSpace P fun ω => generationLayer U c t.length (h ω)] S := by
      rintro S A ⟨C, hC, he⟩ hS
      refine ⟨C, hC, ?_⟩
      have h1 : ∀ᵐ k ∂gffLaw U (fun _ => c), k ∈ A ↔ generationLayer U c t.length k ∈ C :=
        he.mono fun k hk => Iff.of_eq hk
      filter_upwards [hS, pull h1] with ω h2 h3
      exact propext (h2.trans h3)
    refine cell_full (r := fun ω => generationLayer U c t.length (h ω))
      (V := fun A => off U A) hU.2 hh hT.2.1 hint (hrev.meas.comp hh) P201.meas_offU hp ?_ ?_ ?_ ?_
    · exact ident_pull hh hl hrev.meas hp hI
    · intro S hS
      refine tr _ _ (state_dec hF hU c i t hS) ?_
      filter_upwards [hsam] with ω h1
      show (T ω).active (i :: t) ∧ (T ω).state (i :: t) ∈ S ↔ _
      rw [h1, hact, hsta]
    · rintro u ⟨a, ha, he⟩ S hS
      refine tr _ _ (layer_dec hF hU c i t ha he hS) ?_
      filter_upwards [hsam] with ω h1
      show (T ω).active (i :: t) ∧ (T ω).layer u ∈ S ↔ _
      rw [h1, hact, hlay]
    · filter_upwards [hsam, pull (P1165.ae_good hF hU c)] with ω h1 h2 hω
      rw [h1] at hω ⊢
      obtain ⟨h3, h4⟩ := P1165.node_index (h2.cells t.length) rfl ((hact _ _).1 hω)
      unfold nodeWindow nodeHeight
      rw [hsta, h4]
      refine ⟨split_cel _ i, fun z hz => ?_, fun z _ hz => ?_⟩
      · obtain ⟨h5, h6, -⟩ := mem_cel.1 hz
        show clip _ _ = _
        rw [P201.layerMean_eq, ite_eq_left h5, h6]
        exact clip_eq (h2.bound _ i h3)
      · show clip _ _ = _
        rw [P201.layerMean_eq, ite_eq_right hz]
        exact clip_eq (by rw [abs_zero]; exact hB)

/-- **Gap 1 of P1156**: the full law of the field given the record of one cell. -/
theorem Gap1_of : CriticalFK.P1156.Gap1 := cellKernel_of

#print axioms Gap1_of

end CriticalFK.P1234
