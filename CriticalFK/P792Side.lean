import CriticalFK.P617Flip
import CriticalFK.P613Count
import CriticalFK.P91Circle

/-! P792: the two sides of a loop change places under inversion; the root integral. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P792
open S49 ST3 InteractingSLE.WangWu

abbrev ih : Sph ≃ₜ Sph := Lib.SphereTopology.invertHomeo

/-- Inversion of one loop. -/
def flipLoop (L : Loop) : Loop := L.map ih

theorem ih_ih (x : Sph) : ih (ih x) = x := Lib.SphereTopology.invert_invert x
theorem ih_zero : ih (pt 0) = pole := by
  change invert (pt 0) = pole
  simp [pole, invert, pt]
theorem ih_pole : ih pole = pt 0 := by rw [← ih_zero, ih_ih]
theorem ih_pt {z : ℂ} (hz : z ≠ 0) : ih (pt z) = pt z⁻¹ := by
  change invert (pt z) = _
  simpa using Lib.SphereTopology.invert_pt_of_ne hz

theorem flip_flip (L : Loop) : flipLoop (flipLoop L) = L := by
  unfold flipLoop
  rw [← P38.loop_map_trans]
  have h : ih.trans ih = Homeomorph.refl Sphere := Homeomorph.ext ih_ih
  rw [h, P38.loop_map_refl]

theorem mem_flip {L : Loop} {x : Sph} : ih x ∈ (flipLoop L).trace ↔ x ∈ L.trace := by
  rw [flipLoop, P38.loop_map_trace]
  exact ih.injective.mem_set_image

theorem comp_flip {L : Loop} {x : Sph} (hx : x ∉ L.trace) (y : Sph) :
    ih y ∈ connectedComponentIn (flipLoop L).traceᶜ (ih x) ↔
      y ∈ connectedComponentIn L.traceᶜ x := by
  have h := ih.image_connectedComponentIn (s := L.traceᶜ) (x := x) hx
  have he : ih '' L.traceᶜ = (flipLoop L).traceᶜ := by
    rw [flipLoop, P38.loop_map_trace]
    exact image_compl_eq ih.bijective
  rw [← he, ← h]
  exact ih.injective.mem_set_image

/-- A loop around 0 which avoids ∞ is again around 0 after the inversion. -/
theorem surrounds_flip {L : Loop} (h : S08.surroundsZero L) (hp : pole ∉ L.trace) :
    S08.surroundsZero (flipLoop L) := by
  have h' : ¬ (pt 0 ∈ L.trace ∨ pt 0 ∈ connectedComponentIn L.traceᶜ pole) := h
  push Not at h'
  change ¬ (pt 0 ∈ (flipLoop L).trace ∨ pt 0 ∈ connectedComponentIn (flipLoop L).traceᶜ pole)
  rw [← ih_pole, mem_flip]
  rintro (hh | hh)
  · exact hp hh
  · have e : connectedComponentIn (flipLoop L).traceᶜ pole =
        connectedComponentIn (flipLoop L).traceᶜ (ih (pt 0)) := by rw [ih_zero]
    rw [e, comp_flip h'.1] at hh
    exact h'.2 (connectedComponentIn_eq hh ▸ mem_connectedComponentIn h'.1)

theorem zero_notMem {L : Loop} (h : S08.surroundsZero L) : pt 0 ∉ L.trace :=
  fun hh => h (Or.inl hh)

/-- The inside of the inverted loop is the inverted outside. -/
theorem inside_flip {L : Loop} (hs : L.IsSimple) (hp : pole ∉ L.trace)
    (h0 : S08.surroundsZero L) :
    (fun z : ℂ => z⁻¹) ⁻¹' inside (flipLoop L) = outside deletedPlane L := by
  have h0' := zero_notMem h0
  have hJ := P39.planeTrace_jordan hs hp
  have hz : (0 : ℂ) ∈ jordanIn (flat L.trace) := by
    change (0 : ℂ) ∈ jordanIn (P39.planeTrace L)
    rw [← P615.flat_interior hs hp]; exact h0
  have hcc : connectedComponentIn (flat L.trace)ᶜ 0 = jordanIn (flat L.trace) :=
    InteractingSLE.Foundations.ThetaCurve.connectedComponentIn_eq_jordanIn hJ hz
  rw [P613.exterior_domain hs hp h0]
  have hcover := compl_eq_jordanIn_union_jordanOut (Γ := flat L.trace)
  have ho : flat (outer L) = jordanOut (flat L.trace) := P615.flat_outer hs hp
  ext z
  by_cases hz0 : z = 0
  · subst z
    refine iff_of_false (fun h => h.2 inv_zero) (fun h => h.2 hz.2)
  have key : z⁻¹ ∈ flat (loopInterior (flipLoop L)) ↔
      ¬ (pt z ∈ L.trace ∨ pt z ∈ connectedComponentIn L.traceᶜ (pt 0)) := by
    change ¬ (pt z⁻¹ ∈ (flipLoop L).trace ∨
      pt z⁻¹ ∈ connectedComponentIn (flipLoop L).traceᶜ pole) ↔ _
    rw [← ih_pt hz0, ← ih_zero, mem_flip, comp_flip h0']
  have hin : z⁻¹ ∈ inside (flipLoop L) ↔ z⁻¹ ∈ flat (loopInterior (flipLoop L)) :=
    ⟨fun h => h.1, fun h => ⟨h, inv_ne_zero hz0⟩⟩
  rw [mem_preimage, hin, key]
  constructor
  · intro h
    push Not at h
    have hc : z ∈ jordanIn (flat L.trace) ∪ jordanOut (flat L.trace) := hcover ▸ h.1
    refine hc.resolve_left fun hi => h.2 ?_
    have hsub : pt '' connectedComponentIn (flat L.trace)ᶜ 0 ⊆
        connectedComponentIn L.traceᶜ (pt 0) := by
      apply IsPreconnected.subset_connectedComponentIn
      · exact isPreconnected_connectedComponentIn.image _
          (OnePoint.continuous_coe.continuousOn)
      · exact ⟨0, mem_connectedComponentIn h0', rfl⟩
      · rintro _ ⟨w, hw, rfl⟩
        exact connectedComponentIn_subset (flat L.trace)ᶜ 0 hw
    exact hsub ⟨z, hcc ▸ hi, rfl⟩
  · intro h
    have hzo : pt z ∈ connectedComponentIn L.traceᶜ pole := by
      have : z ∈ flat (outer L) := ho ▸ h
      exact this
    rintro (hh | hh)
    · exact connectedComponentIn_subset _ _ hzo hh
    · apply h0
      right
      change pt 0 ∈ connectedComponentIn L.traceᶜ pole
      rw [connectedComponentIn_eq hzo, ← connectedComponentIn_eq hh]
      exact mem_connectedComponentIn h0'

theorem trace_flip {L : Loop} (hp : pole ∉ L.trace) (h0 : pt 0 ∉ L.trace) :
    (fun z : ℂ => z⁻¹) ⁻¹' flat (flipLoop L).trace = flat L.trace := by
  ext z
  change pt z⁻¹ ∈ (flipLoop L).trace ↔ pt z ∈ L.trace
  by_cases hz : z = 0
  · subst z
    rw [inv_zero, ← ih_pole, mem_flip, ih_pole]
    exact iff_of_false hp h0
  · rw [← ih_pt hz, mem_flip]

theorem valid_pole {W : Window} {ρ : Sph} {h : Fld W} {Γ : LoopCollection} {L : Loop}
    {p : ℂ} {O : Rim} {I : Core} (H : LoopHole W ρ h Γ L p O I) : pole ∉ L.trace := by
  intro hp
  obtain ⟨z, -, he⟩ := H.sub hp
  exact OnePoint.coe_ne_infty z he

theorem label_periodic {δ : ℝ} (h : Fld (ringWin δ)) (t : ℝ) :
    label 2 h (1 - t) = label 2 h (-t) := by
  unfold label
  rw [← P91.label_fract, show (1 - t : ℝ) = -t + 1 by ring, Int.fract_add_one, P91.label_fract]

theorem reverse_integral (g : ℝ → ℝ≥0∞) :
    ∫⁻ t in Ico (0 : ℝ) 1, g (1 - t) = ∫⁻ t in Ico (0 : ℝ) 1, g t := by
  rw [← restrict_Ioo_eq_restrict_Ico]
  have hm := Measure.measurePreserving_sub_left (volume : Measure ℝ) 1
  have h := hm.setLIntegral_comp_preimage_emb
    (Homeomorph.subLeft (1 : ℝ)).measurableEmbedding g (Ioo 0 1)
  have he : (fun t : ℝ => 1 - t) ⁻¹' Ioo 0 1 = Ioo 0 1 := by
    ext t
    simp only [mem_preimage, mem_Ioo]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rwa [he] at h

/-- The roots chosen by length from the inside are, after inversion, those of the flipped cut. -/
theorem root_flip {r s : Rec deletedPlane}
    (H : LoopHole deletedPlane pole r.1.1.1 r.1.1.2 r.1.2 r.2.1 r.rim r.core)
    (H' : LoopHole deletedPlane pole s.1.1.1 s.1.1.2 s.1.2 s.2.1 s.rim s.core)
    (hF : Flipped r s) (hL : s.1.2 = flipLoop r.1.2) (F : ℂ → ℝ≥0∞) :
    ∫⁻ t in Ico (0 : ℝ) 1, F (r.chart (label 2 r.core.1 t))⁻¹ =
      ∫⁻ t in Ico (0 : ℝ) 1, F (s.chart (label 2 s.core.1 t)) := by
  have hp := valid_pole H
  have hb : RingChart 0 (inside r.1.2) (flat r.1.2.trace) r.2.1 r.chart :=
    Classical.epsilon_spec (H.inner.imp fun _ h => h.1)
  have hg : RingChart 0 (inside s.1.2) (flat s.1.2.trace) s.2.1 s.chart :=
    Classical.epsilon_spec (H'.inner.imp fun _ h => h.1)
  have ha := P613.ringChart_inv hg (fun h => h.2 rfl) (zero_notMem H'.around)
  rw [hL, inside_flip H.simple hp H.around, trace_flip hp (zero_notMem H.around),
    hF.loop.2, inv_inv] at ha
  have hq := P617.sphere_rim_zero H
  have hn : ‖r.rim.1‖ = 0 := by rw [hq, norm_zero]
  have hm := (H.match_len 0 (by simp [hn, radius])).2 (fun z => (s.chart z)⁻¹) r.chart
    (by rw [hn]; exact ha) hb
  have hc : s.core.1 = r.rim.2.1 0 := congrArg Prod.fst hF.sides.1
  rw [← reverse_integral (fun t => F (s.chart (label 2 s.core.1 t)))]
  apply lintegral_congr
  intro t
  rw [hm t, inv_inv, label_periodic, hc]
  rfl

/-! ## Counting -/

theorem counting_flip {Γ : LoopCollection}
    (h : ∀ i : Occurrence Γ, S08.surroundsZero (occurrenceLoop i) → pole ∉ (occurrenceLoop i).trace)
    (h' : ∀ i : Occurrence (P617.flipLoops Γ), S08.surroundsZero (occurrenceLoop i) →
      pole ∉ (occurrenceLoop i).trace) {A : Set Loop} (hA : MeasurableSet A)
    (hf : Measurable flipLoop) :
    counting S49.around (P617.flipLoops Γ) A = counting S49.around Γ (flipLoop ⁻¹' A) := by
  obtain ⟨e, he⟩ := mapCollection_spec ih Γ
  have he' (i : Occurrence Γ) : occurrenceLoop (e i) = flipLoop (occurrenceLoop i) := he i
  rw [P613.counting_apply P613.measurableSet_around _ hA,
    P613.counting_apply P613.measurableSet_around _ (hf hA)]
  change ∑' i : Occurrence (mapCollection ih Γ), _ = _
  rw [← e.tsum_eq]
  refine tsum_congr fun i => ?_
  have hs : S08.surroundsZero (occurrenceLoop (e i)) ↔ S08.surroundsZero (occurrenceLoop i) := by
    constructor
    · intro hh
      have := surrounds_flip hh (h' (e i) hh)
      rwa [he', flip_flip] at this
    · intro hh
      rw [he']
      exact surrounds_flip hh (h i hh)
  have hs' : ((P617.flipLoops Γ, occurrenceLoop (e i)) ∈ S49.around ∧ occurrenceLoop (e i) ∈ A) ↔
      ((Γ, occurrenceLoop i) ∈ S49.around ∧ occurrenceLoop i ∈ flipLoop ⁻¹' A) := by
    rw [mem_preimage, ← he']
    exact and_congr hs Iff.rfl
  exact if_congr hs' rfl rfl

#print axioms root_flip
#print axioms counting_flip
end CriticalFK.P792
