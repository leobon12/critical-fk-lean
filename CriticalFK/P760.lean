import CriticalFK.P760Law
import CriticalFK.P760Side
import CriticalFK.P760Nest
import CriticalFK.P621Plan

/-! P760: `P621.Gap3`, the kernel which gives a core its side as a disk of S04. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P760
open S04 S49 P621
open ST3 (LoopCollection Occurrence occurrenceLoop mapCollection)
attribute [local irreducible] chg

local instance : StandardBorelSpace S04.StripField := LQGMetric.standardBorelSpace_distOn _
local instance : StandardBorelSpace PField := LQGMetric.standardBorelSpace_distOn _
local instance : StandardBorelSpace (FiniteMeasure ℂ) := P189.finite_standard
local instance : StandardBorelSpace LoopCollection := P39.collection_standardBorel

theorem Gap3_of : CriticalFK.P621.Gap3 := by
  rintro ⟨T, hT, hE⟩ - hn
  refine ⟨sideKernel hT, sideKernel_markov hT, fun l hl => ?_⟩
  obtain ⟨hlaw, hae⟩ := hE l hl
  change (S08.phaseLaw.prod (discLaw 2 l)).map T = markedDisk 2 l at hlaw
  change ∀ᵐ x ∂S08.phaseLaw.prod (discLaw 2 l), _ at hae
  haveI := (P601.disc_basic hl).1
  haveI : SFinite (coreLaw l) := by unfold coreLaw; infer_instance
  have hS := measurable_side hT
  have hm : Measurable fun x : Core × Seed => (x.1, side T x) := measurable_fst.prodMk hS
  rw [coupling_eq hT]
  constructor
  · rw [Measure.map_map measurable_snd hm]
    exact side_law hT hn hl hlaw
  · apply ae_image hm.aemeasurable
    have q1 : ∀ᵐ x ∂(coreLaw l).prod seedLaw,
        CircleLength (circleLen 2 x.1.1) l ∧ Turns x.1.1 := by
      have h0 : ∀ᵐ c ∂coreLaw l, CircleLength (circleLen 2 c.1) l ∧ Turns c.1 :=
        Measure.quasiMeasurePreserving_fst.ae
          (((P601.disc_basic hl).2.mono fun _ h => h.1).and (disc_turns hl))
      exact Measure.quasiMeasurePreserving_fst.ae h0
    have q2 : ∀ᵐ x ∂(coreLaw l).prod seedLaw, x.1.2.IsSimpleDisjoint ∧
        ∀ i : Occurrence x.1.2, (occurrenceLoop i).trace ⊆ S43.disk 1 := by
      have h0 : ∀ᵐ c ∂coreLaw l, c.2.IsSimpleDisjoint ∧
          ∀ i : Occurrence c.2, (occurrenceLoop i).trace ⊆ S43.disk 1 :=
        Measure.quasiMeasurePreserving_snd.ae (nest_inside hn)
      exact Measure.quasiMeasurePreserving_fst.ae h0
    have q3 : ∀ᵐ x ∂(coreLaw l).prod seedLaw, Read (disk T x.1.1 x.2) ∧
        discOf 2 (disk T x.1.1 x.2) = turnRoot (x.2.2, x.1.1) := by
      have h1 : ∀ᵐ p ∂S08.phaseLaw.prod (discLaw 2 l), Read (T p) :=
        ae_of_ae_map hT.aemeasurable (by rw [hlaw]; exact marked_read hl)
      have h2 := h1.and (hae.mono fun _ h => h.1)
      rw [← root_law hl] at h2
      exact ae_of_ae_map (measurable_snd.fst.prodMk (measurable_turnRoot.comp
        (measurable_snd.snd.prodMk measurable_fst.fst))).aemeasurable h2
    filter_upwards [q1, q2, q3] with x h1 h2 h3
    exact ⟨_, side_of h1.1 h1.2 h3.1 h3.2 h2.1 h2.2⟩

#print axioms Gap3_of
end CriticalFK.P760
