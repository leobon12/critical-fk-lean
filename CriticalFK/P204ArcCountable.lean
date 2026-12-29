import CriticalFK.P204Boundary
import IGBlueprint.Lib.N15_8FinArc

/-! Countability of the actual proper directed components. This does not
assert that pointwise choices of enumerations are jointly measurable. -/
noncomputable section
open Set Filter Topology
open IGBlueprint hiding Wall
namespace CriticalFK.P204
open S10

theorem trace_eq_closure_openTrace (c : Curve) : c.trace = closure c.openTrace := by
  apply Subset.antisymm
  · have h := image_closure_subset_closure_image (Lib.N17_2Window.continuous_run c)
      (s := Ioo (0 : ℝ) 1)
    rw [closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)] at h
    exact h
  · exact closure_minimal (image_mono Ioo_subset_Icc_self) (Lib.N9_8.isClosed_trace c)

/-- An open simple arc determines its unoriented curve. There are at most
two directed curves with that open trace. -/
theorem eq_or_rev_of_openTrace {a b : Curve} (ha : a.Simple) (hb : b.Simple)
    (h : b.openTrace = a.openTrace) : b = a ∨ b = a.rev := by
  have ht : b.trace = a.trace := by
    rw [trace_eq_closure_openTrace b, trace_eq_closure_openTrace a, h]
  have hs : b.start ∈ a.trace := ht ▸ (show b.start ∈ b.trace from
    ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)
  have hn : b.start ∉ a.openTrace := by
    rw [← h, Lib.N9_3Fin.openTrace_simple hb]
    simp
  rcases Lib.N9_3Fin.trace_split a hs with ho | he | he
  · exact (hn ho).elim
  · exact Or.inl (Lib.N15_8Fin.ext_trace hb ha he ht)
  · apply Or.inr
    apply Lib.N15_8Fin.ext_trace hb (Lib.N14_1.simple_rev ha)
    · simpa only [Lib.N31_6.start_rev] using he
    · simpa only [Lib.N14_1.trace_rev_eq] using ht

theorem finite_simple_openTrace_fiber (U : Set Sph) :
    {a : Curve | a.Simple ∧ a.openTrace = U}.Finite := by
  by_cases he : ∃ a : Curve, a.Simple ∧ a.openTrace = U
  · obtain ⟨a, ha, hU⟩ := he
    apply ((finite_singleton a.rev).insert a).subset
    intro b hb
    simpa only [mem_insert_iff, mem_singleton_iff] using
      eq_or_rev_of_openTrace ha hb.1 (hb.2.trans hU.symm)
  · have h : {a : Curve | a.Simple ∧ a.openTrace = U} = ∅ := by
      ext a
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact fun ha => he ⟨a, ha⟩
    rw [h]
    exact finite_empty

/-- Every proper component contains a rational-angle point of the boundary
chart, although no global measurable choice of that chart is assumed here. -/
theorem properArc_component_rational {B : Window} {W : Wall} (hW : W.Valid)
    {a : Curve} (ha : ProperArc B W a) :
    ∃ q : ℚ, a.openTrace = connectedComponentIn (W.loop.trace ∩ onSphere B)
      (sideChart W .left (cpt (q : ℝ))) := by
  obtain ⟨s, t, ht, ht', he⟩ := ha.2.2.1
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (show s < s + t by linarith)
  refine ⟨q, Lib.SphereRiemann.isComp_eq_of_mem ha.2.2.2.1 ?_⟩
  rw [he]
  change sideChart W .left (cpt (q : ℝ)) ∈
    (Curve.ofFun (boundaryPath W s t)).openTrace
  rw [boundaryPath_openTrace hW s ht ht']
  exact ⟨q, ⟨hq, hq'⟩, rfl⟩

theorem properArc_openTraces_countable (B : Window) {W : Wall} (hW : W.Valid) :
    (Curve.openTrace '' {a | ProperArc B W a}).Countable := by
  apply (countable_range (fun q : ℚ =>
    connectedComponentIn (W.loop.trace ∩ onSphere B)
      (sideChart W .left (cpt (q : ℝ))))).mono
  rintro U ⟨a, ha, rfl⟩
  obtain ⟨q, hq⟩ := properArc_component_rational hW ha
  exact ⟨q, hq.symm⟩

theorem properArcs_countable (B : Window) {W : Wall} (hW : W.Valid) :
    {a | ProperArc B W a}.Countable := by
  have h := (properArc_openTraces_countable B hW).biUnion
    (fun U _ => (finite_simple_openTrace_fiber U).countable)
  apply h.mono
  intro a ha
  exact mem_iUnion.2 ⟨a.openTrace, mem_iUnion.2
    ⟨⟨a, ha, rfl⟩, ⟨ha.1, rfl⟩⟩⟩

/-- A pointwise enumeration without repetitions exists, including when
there are no proper arcs. Joint measurability is a separate assertion. -/
theorem exists_arcEnumeration (B : Window) {W : Wall} (hW : W.Valid) :
    ∃ F : ℕ → Option Curve, ArcEnumeration B W F := by
  let A := {a : Curve // ProperArc B W a}
  let : Encodable A := (properArcs_countable B hW).toEncodable
  let F := fun n => (Encodable.decode₂ A n).map Subtype.val
  have he (n : ℕ) (a : Curve) : F n = some a ↔
      ∃ h : ProperArc B W a, Encodable.encode (⟨a, h⟩ : A) = n := by
    simp only [F, Option.map_eq_some_iff, Encodable.decode₂_eq_some]
    constructor
    · rintro ⟨⟨b, hb⟩, he, hba⟩
      change b = a at hba
      subst b
      exact ⟨hb, he⟩
    · rintro ⟨ha, hn⟩
      exact ⟨⟨a, ha⟩, hn, rfl⟩
  refine ⟨F, ?_, ?_⟩
  · intro a
    simp only [he]
    exact ⟨fun ha => ⟨_, ha, rfl⟩, fun ⟨_, ha, _⟩ => ha⟩
  · intro n m a hn hm
    obtain ⟨ha, hn⟩ := (he n a).1 hn
    obtain ⟨ha', hm⟩ := (he m a).1 hm
    exact hn.symm.trans hm

end CriticalFK.P204
