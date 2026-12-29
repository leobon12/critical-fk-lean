import CriticalFK.P204Slit
import IGBlueprint.Lib.N13_4FinTrf
import IGBlueprint.Lib.N6_3Adjacent
import IGBlueprint.Lib.N7_4FinC

/-! Geometric support of the actual complementary-arm probability law.
The avoidance bound is non-strict and includes kappa = 4. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint

namespace CriticalFK.P204

theorem adjacent_four_middle :
    ∀ᵐ c ∂chordal 4 (Word.adjacent 0 0), Middle c := by
  apply Lib.N13_4Fin.Av.middle (by norm_num [ordinary] : ordinary 4)
  refine ⟨Lib.N6_3.ordered_adjacent 0 0, ?_⟩
  intro s r hr
  rw [Lib.N6_3Adjacent.cum_adjacent 0 0 s hr]
  cases s <;> norm_num [avoid, Side.select]

/-- A chart of the complement of a simple arc is injective on a middle
curve, even though it identifies the two sides of the slit boundary. -/
theorem slitChart_injOn_middle_of_simple {a c : Curve}
    (ha : a.Simple) (hc : Middle c) :
    InjOn (S10.slitChart a) c.trace := by
  have hf := slitChart_spec_of_simple ha
  have hs : a.start ∈ a.trace := ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have ht : a.finish ∈ a.trace := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  have hne : a.start ≠ a.finish := by
    intro he
    exact zero_ne_one (ha ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ he)
  have h0 : S10.slitChart a c.start = a.finish := by rw [hc.1.1]; exact hf.2.1
  have h1 : S10.slitChart a c.finish = a.start := by rw [hc.1.2.1]; exact hf.2.2
  have hi : ∀ z ∈ c.openTrace, S10.slitChart a z ∉ a.trace :=
    fun z hz => hf.1.1.2.2.1.mapsTo (hc.2.2 hz)
  intro x hx y hy he
  rcases Lib.N9_3Fin.trace_split c hx with hx | rfl | rfl <;>
    rcases Lib.N9_3Fin.trace_split c hy with hy | rfl | rfl
  · exact hf.1.1.2.2.1.injOn (hc.2.2 hx) (hc.2.2 hy) he
  · exact False.elim (hi x hx (by rw [he, h0]; exact ht))
  · exact False.elim (hi x hx (by rw [he, h1]; exact hs))
  · exact False.elim (hi y hy (by rw [← he, h0]; exact ht))
  · rfl
  · exact False.elim (hne (by rw [h0, h1] at he; exact he.symm))
  · exact False.elim (hi y hy (by rw [← he, h1]; exact hs))
  · exact False.elim (hne (by rw [h0, h1] at he; exact he))
  · rfl

theorem slitChart_map_middle_of_simple {a c : Curve}
    (ha : a.Simple) (hc : Middle c) :
    (c.map (S10.slitChart a)).Simple ∧
    (c.map (S10.slitChart a)).start = a.finish ∧
    (c.map (S10.slitChart a)).finish = a.start ∧
    (c.map (S10.slitChart a)).openTrace ⊆ a.traceᶜ := by
  have hf := slitChart_spec_of_simple ha
  have hcont := hf.1.2.mono hc.1.2.2
  have hsimple := Lib.N7_4Fin.simple_map' hc.2.1 hcont
    (slitChart_injOn_middle_of_simple ha hc)
  obtain ⟨h0, h1, htrace⟩ := Lib.N7_4Fin.map_facts' hcont
  change (c.map (S10.slitChart a)).start = S10.slitChart a c.start at h0
  change (c.map (S10.slitChart a)).finish = S10.slitChart a c.finish at h1
  rw [hc.1.1, hf.2.1] at h0
  rw [hc.1.2.1, hf.2.2] at h1
  refine ⟨hsimple, h0, h1, ?_⟩
  rw [Lib.N9_3Fin.openTrace_simple hsimple, h0, h1, htrace]
  rintro _ ⟨⟨z, hz, rfl⟩, hn⟩
  simp only [mem_insert_iff, mem_singleton_iff] at hn
  rcases Lib.N9_3Fin.trace_split c hz with hz | rfl | rfl
  · exact hf.1.1.2.2.1.mapsTo (hc.2.2 hz)
  · exact False.elim (hn (Or.inl (by rw [hc.1.1, hf.2.1])))
  · exact False.elim (hn (Or.inr (by rw [hc.1.2.1, hf.2.2])))

theorem complementaryArmLaw_support_of_simple {a : Curve}
    (ha : a.Simple) :
    ∀ᵐ b ∂S10.complementaryArmLaw a,
      b.Simple ∧ b.start = a.finish ∧ b.finish = a.start ∧ b.openTrace ⊆ a.traceᶜ := by
  have hw := Lib.N6_3.ordered_adjacent 0 0
  have hm := Lib.N14_1.aemeasurable_map_chordal
    (by norm_num : (0 : ℝ) < 4) hw (slitChart_spec_of_simple ha).1.2
  have he : S10.complementaryArmLaw a =
      (chordal 4 (Word.adjacent 0 0)).map (fun c => c.map (S10.slitChart a)) := by
    have hm' : AEMeasurable (fun c : Curve => c.map (S10.slitChart a))
        ((paired 4 (Word.adjacent 0 0)).map Prod.fst) := by
      rwa [Lib.N4_5ZT.paired_fst (by norm_num : (0 : ℝ) < 4) hw]
    rw [← Lib.N4_5ZT.paired_fst (by norm_num : (0 : ℝ) < 4) hw,
      AEMeasurable.map_map_of_aemeasurable hm' measurable_fst.aemeasurable]
    rfl
  rw [he]
  let := Lib.StageLaw.isProbabilityMeasure_chordal (by norm_num : (0 : ℝ) < 4) hw
  exact Lib.N13_1Fin.ae_image hm
    (adjacent_four_middle.mono fun c hc => slitChart_map_middle_of_simple ha hc)

theorem slitChart_injOn_middle {a c : Curve}
    (ha : a.Simple) (_hp : pole ∉ a.trace) (hc : Middle c) :
    InjOn (S10.slitChart a) c.trace :=
  slitChart_injOn_middle_of_simple ha hc

theorem slitChart_map_middle {a c : Curve}
    (ha : a.Simple) (_hp : pole ∉ a.trace) (hc : Middle c) :
    (c.map (S10.slitChart a)).Simple ∧
    (c.map (S10.slitChart a)).start = a.finish ∧
    (c.map (S10.slitChart a)).finish = a.start ∧
    (c.map (S10.slitChart a)).openTrace ⊆ a.traceᶜ :=
  slitChart_map_middle_of_simple ha hc

theorem complementaryArmLaw_support {a : Curve}
    (ha : a.Simple) (_hp : pole ∉ a.trace) :
    ∀ᵐ b ∂S10.complementaryArmLaw a,
      b.Simple ∧ b.start = a.finish ∧ b.finish = a.start ∧ b.openTrace ⊆ a.traceᶜ :=
  complementaryArmLaw_support_of_simple ha

theorem properArc_complementaryArmLaw_support
    {B : Window} {W : S10.Wall} {a : Curve}
    (_hB : Bornology.IsBounded (points B)) (ha : S10.ProperArc B W a) :
    ∀ᵐ b ∂S10.complementaryArmLaw a,
      b.Simple ∧ b.start = a.finish ∧ b.finish = a.start ∧ b.openTrace ⊆ a.traceᶜ :=
  complementaryArmLaw_support_of_simple ha.1

end CriticalFK.P204
