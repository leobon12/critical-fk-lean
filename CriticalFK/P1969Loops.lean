import CriticalFK.P1942Defs
import CriticalFK.P38LayerSelector

/-! P1969: the loops of the sphere of a good record are determined by the rest: central loop, charts and the loops of the two sides. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1969
open ST3 S08 S48 P495 P1942 P1699

/-- All loops: those of both sides and the central one (`P1699.loops_split`, without the flag and the lengths). -/
theorem loops_list {r : CutRecord} (hr : RecordGood r) :
    ∃ b : ((Σ side, Occurrence (r.2.2.2 side)) ⊕ Unit) ≃ Occurrence r.1.2.1, occurrenceLoop (b (.inr ())) = r.1.2.2.1 ∧
      ∀ i : Σ side, Occurrence (r.2.2.2 side),
        (occurrenceLoop (b (.inl i))).trace = closureExtension (r.2.2.1 i.1) '' {z | OnePoint.some z ∈ (occurrenceLoop i.2).trace} := by
  obtain ⟨c, hc⟩ := hr.central
  choose b hb using fun side => hr.decoration side
  have hT := sideDomains_twoSides hr.central_simple hr.central_planar
  have hsub : ∀ side i, (occurrenceLoop (b side i).val).trace ⊆ sideDomain r.1.2.2.1 (recordSide r side) := fun side i => (b side i).2
  have hrec : ∀ side side', recordSide r side = recordSide r side' → side = side' := by
    intro s s'; cases s <;> cases s' <;> cases hf : r.1.2.2.2 <;> simp [recordSide, hf]
  have hsurj : ∀ t, ∃ side, recordSide r side = t := by
    intro t; cases t <;> cases hf : r.1.2.2.2
    · exact ⟨false, by simp [recordSide, hf]⟩
    · exact ⟨true, by simp [recordSide, hf]⟩
    · exact ⟨true, by simp [recordSide, hf]⟩
    · exact ⟨false, by simp [recordSide, hf]⟩
  have hne : ∀ j : Occurrence r.1.2.1, (occurrenceLoop j).trace.Nonempty := fun j => P170.trace_nonempty _
  have hdisj : ∀ {z t t'}, z ∈ sideDomain r.1.2.2.1 t → z ∈ sideDomain r.1.2.2.1 t' → t = t' := by
    intro z t t' h h'
    cases t <;> cases t'
    · rfl
    · exact (hT.disj.le_bot ⟨h, h'⟩).elim
    · exact (hT.disj.le_bot ⟨h', h⟩).elim
    · rfl
  have hoff : ∀ side {z}, z ∈ sideDomain r.1.2.2.1 side → z ∉ r.1.2.2.1.trace := fun side z h h' =>
    (sideDomain_disjoint_trace hr.central_simple hr.central_planar side).le_bot ⟨h, h'⟩
  let f : ((Σ side, Occurrence (r.2.2.2 side)) ⊕ Unit) → Occurrence r.1.2.1 := Sum.elim (fun i => (b i.1 i.2).val) fun _ => c
  have hinj : Function.Injective f := by
    rintro (⟨s, i⟩ | u) (⟨s', i'⟩ | u') h
    · have h1 : (b s i).val = (b s' i').val := h
      obtain ⟨z, hz⟩ := hne (b s i).val
      have : s = s' := hrec _ _ (hdisj (hsub s i hz) (hsub s' i' (h1 ▸ hz)))
      subst this
      rw [(b s).injective (Subtype.ext h1)]
    · have h1 : (b s i).val = c := h
      obtain ⟨z, hz⟩ := hne c
      exact (hoff _ (hsub s i (h1 ▸ hz)) (hc ▸ hz)).elim
    · have h1 : c = (b s' i').val := h
      obtain ⟨z, hz⟩ := hne c
      exact (hoff _ (hsub s' i' (h1 ▸ hz)) (hc ▸ hz)).elim
    · rfl
  have hsur : Function.Surjective f := by
    intro j
    by_cases hj : j = c
    · exact ⟨.inr (), hj.symm⟩
    have hd : Disjoint (occurrenceLoop j).trace r.1.2.2.1.trace := hc ▸ hr.simple.2 j c hj
    obtain ⟨t, hs⟩ : ∃ t, (occurrenceLoop j).trace ⊆ sideDomain r.1.2.2.1 t := by
      by_cases h : loopOnSide r.1.2.2.1 false (occurrenceLoop j)
      · exact ⟨false, (loopOnSide_iff hr.central_simple hr.central_planar hd false).1 h⟩
      · refine ⟨true, (loopOnSide_iff hr.central_simple hr.central_planar hd true).1 ?_⟩
        simpa [loopOnSide] using h
    obtain ⟨side, rfl⟩ := hsurj t
    obtain ⟨i, hi⟩ := (b side).surjective ⟨j, hs⟩
    exact ⟨.inl ⟨side, i⟩, congrArg Subtype.val hi⟩
  exact ⟨Equiv.ofBijective f ⟨hinj, hsur⟩, hc, fun ⟨side, i⟩ => hb side i⟩

/-- **Two good records with the same skeleton and the same loops on both sides are equal.** -/
theorem record_ext {r r' : CutRecord} (hr : RecordGood r) (hr' : RecordGood r') (h : skel r = skel r') (hl : r.2.2.2 = r'.2.2.2) : r = r' := by
  obtain ⟨⟨s, Γ, L, c⟩, p, e, Δ⟩ := r
  obtain ⟨⟨s', Γ', L', c'⟩, p', e', Δ'⟩ := r'
  simp only [skel, Prod.mk.injEq] at h hl
  obtain ⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩ := h
  subst hl
  obtain ⟨b, b1, b2⟩ := loops_list hr
  obtain ⟨b', b1', b2'⟩ := loops_list hr'
  have e : Γ = Γ' := P38.collection_eq_of_occurrence_equiv (b.symm.trans b') fun i => by
    obtain ⟨j, rfl⟩ := b.surjective i
    refine P38.simple_loop_eq_of_trace (hr'.simple.1 _) (hr.simple.1 _) ?_
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    rcases j with j | ⟨⟩
    · exact (b2' j).trans (b2 j).symm
    · rw [b1, b1']
  subst e
  rfl

/-- What determines a record: skeleton and loops of the sides. -/
def core (r : CutRecord) : Skel × (Bool → LoopCollection) := (skel r,r.2.2.2)
theorem core_measurable : Measurable core := skel_measurable.prodMk (by fun_prop)

theorem skel_standard : StandardBorelSpace Skel := by
  have := P189.state_standard
  have := P189.closure_standard
  have : PolishSpace ST3.Loop := ST3.loop_polish
  have : StandardBorelSpace (FiniteMeasure ℂ) := P189.finite_standard
  have : StandardBorelSpace S04.StripField := LQGMetric.standardBorelSpace_distOn IGBlueprint.quantumStrip
  have : StandardBorelSpace S04.DiskState := inferInstanceAs (StandardBorelSpace (S04.StripField × FiniteMeasure ℂ × FiniteMeasure ℂ))
  infer_instance

end CriticalFK.P1969
#print axioms CriticalFK.P1969.record_ext
