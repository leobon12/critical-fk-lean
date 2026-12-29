import CriticalFK.P1889Read
import CriticalFK.P1889Limit
import CriticalFK.P1869Plan
import CriticalFK.P1832Main

/-! P1889: **`P1869.Gap3`**. The law of a point on the central loop which is uniform by length is a Borel function of label and central loop. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1889
open I01 P704 K13 P1830 P1869

/-- What the length measure reads, written with the label, the central loop and its bit. -/
def readLabel (c : Label × ST3.Loop → Bool) (p : Label × ST3.Loop) : MarkedTarget := (p.1.1.1,((p.2,c p),p.1.1.2))

theorem readLabel_measurable {c : Label × ST3.Loop → Bool} (hc : Measurable c) : Measurable (readLabel c) :=
  measurable_fst.fst.fst.prodMk ((measurable_snd.prodMk hc).prodMk measurable_fst.fst.snd)

theorem Gap3_of (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9) (h6 : CriticalFK.S10.P6_1) (hd : CriticalFK.S10.U6_1c_disk)
    (hr : CriticalFK.S10.U6_1c_removal) (hs : CriticalFK.S43.U6_1a) (ht : CriticalFK.S43.U6_1a_signs) : CriticalFK.P1869.Gap3 := by
  intro κ Ω _ x hx hn q hq E hE he c hc hca
  have H : P1761.WallInputs := ⟨hs, ht, hC, hd, hr, h6⟩
  obtain ⟨hP, hX⟩ := surface_input hx
  have := hq.markov
  have hΛ : IsProbabilityMeasure (inputLaw x) := (Measure.isProbabilityMeasure_map_iff hX).2 hP
  have eL : x.primary.law.map E = inputLaw x := (Measure.map_congr he).symm
  obtain ⟨F, hF, hF'⟩ := spread_reading H h9 (surface_onSphere hx) hq
  have hm : Measurable fun p => F (readLabel c p) := hF.comp (readLabel_measurable hc)
  let m : Kernel (Label × ST3.Loop) ST1.Sphere := ⟨fun p => (F (readLabel c p)).1, measurable_subtype_coe.comp hm⟩
  refine ⟨m, ⟨fun p => (F (readLabel c p)).2⟩, ?_⟩
  have h1 : ∀ᵐ w ∂drawn x q hE, spread w.2 = F (shadow (E w.1)) := by
    have e : (drawn x q hE).map (fun w => (E w.1,w.2)) = inputLaw x ⊗ₘ q := by
      rw [← eL]; exact P1832.map_draw x.primary.law hE q
    rw [← e] at hF'
    exact ae_of_ae_map (f := fun w : Ω × Data => (E w.1,w.2)) ((hE.comp measurable_fst).prodMk measurable_snd).aemeasurable hF'
  have h2 : ∀ᵐ ω ∂x.primary.law, shadow (E ω) = readLabel c (P704.label .marks x ω,centralLimit x ω) := by
    filter_upwards [he, bit_limit hC h9 hx hn hca] with ω a b
    rw [← a]
    unfold readLabel
    rw [← b]; rfl
  have h3 : ∀ᵐ w ∂drawn x q hE, shadow (E w.1) = readLabel c (P704.label .marks x w.1,centralLimit x w.1) := by
    refine ae_of_ae_map (f := Prod.fst) (p := fun ω => shadow (E ω) = readLabel c (P704.label .marks x ω,centralLimit x ω))
      measurable_fst.aemeasurable ?_
    unfold drawn
    rw [← Measure.fst, Measure.fst_compProd]; exact h2
  filter_upwards [h1, h3] with w a b
  have : (spread w.2).1 = (F (readLabel c (P704.label .marks x w.1,centralLimit x w.1))).1 := by rw [a, b]
  exact this

end CriticalFK.P1889
#print axioms CriticalFK.P1889.Gap3_of
