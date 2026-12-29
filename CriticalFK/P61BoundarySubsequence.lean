import CriticalFK.P61BoundaryNearBasic
import CriticalFK.P62BoundaryVague

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P61.Boundary
open S32 MoT.S03A2

/-- One deterministic subsequence works for a countable family of disk fields. -/
theorem disk_family_subsequence (hE : E4_NearCritical)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {ι : Type} [Countable ι] (z r : ι → ℝ) (hr : ∀ i, 0 < r i)
    (Z : ∀ i, Ω → Fld (S01.diskWindow (z i) (r i)))
    (hZ : ∀ i, Measurable (Z i)) (hLaw : ∀ i, P.map (Z i) = S01.diskLaw (z i) (r i))
    (a : ℕ → ℕ) (ha : StrictMono a) :
    ∃ b : ℕ → ℕ, StrictMono b ∧ ∀ᵐ ω ∂P, ∀ i,
      Vg (edgeInterval (z i) (r i))
        (fun n => normalizedChaos (nearParameter (a (b n))) (z i) (r i) (Z i ω))
        (diskChaos (z i) (r i) (Z i ω)) := by
  choose F hFc hFt hF using fun i => P62.Boundary.exists_family
    (isOpen_Ioo (a := z i - r i) (b := z i + r i))
  haveI (i : ι) : Countable (F i) := (hFc i).to_subtype
  let J := Σ i, F i
  have hfg (j : J) : TendstoInMeasure P
      (fun n ω => ∫ x, j.2.val x ∂normalizedChaos (nearParameter (a n)) (z j.1) (r j.1) (Z j.1 ω))
      atTop (fun ω => ∫ x, j.2.val x ∂diskChaos (z j.1) (r j.1) (Z j.1 ω)) := by
    have hf := hFt j.1 j.2.val j.2.property
    have H := (signed_near hE (hr j.1) (f := ⟨j.2.val, hf.1⟩) ⟨hf.2.1, hf.2.2⟩).comp
      (nearParameter_tendsto.comp ha.tendsto_atTop)
    rw [← hLaw j.1] at H
    exact P62.inMeasure_pullback
      (f := fun n h => ∫ x, j.2.val x ∂normalizedChaos (nearParameter (a n)) (z j.1) (r j.1) h)
      (g := fun h => ∫ x, j.2.val x ∂diskChaos (z j.1) (r j.1) h) (hZ j.1).aemeasurable H
  obtain ⟨b, hb, hconv⟩ := LQGMetric.DFGPS.T12.exists_subseq_ae_tendsto_all hfg
  have hl : ∀ i, ∀ᵐ ω ∂P, S04.LocalFiniteOn (edgeInterval (z i) (r i))
      (diskChaos (z i) (r i) (Z i ω)) := by
    intro i
    have H := diskChaos_local (z i) (r i)
    rw [← hLaw i] at H
    exact ae_of_ae_map (hZ i).aemeasurable H
  refine ⟨b, hb, ?_⟩
  filter_upwards [hconv, ae_all_iff.2 hl] with ω hω hl i
  apply hF i _ _ (fun K hK hKI => Eventually.of_forall fun n =>
    (normalized_local (nearParameter_mem _).2 _ _ _).2 K hK hKI) (hl i).1
    (fun K hKI hK => (hl i).2 K hK hKI)
  exact fun f hf => hω ⟨i, f, hf⟩

lemma vague_subseq {I : Set ℝ} {m : ℕ → Measure ℝ} {μ : Measure ℝ}
    (H : Vg I m μ) {b : ℕ → ℕ} (hb : StrictMono b) :
    Vg I (m ∘ b) μ :=
  ⟨H.1, H.2.1, fun f hf hc hs => (H.2.2 f hf hc hs).comp hb.tendsto_atTop⟩

end CriticalFK.P61.Boundary
