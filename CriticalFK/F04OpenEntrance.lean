import CriticalFK.F04StrongMarkov
import Mathlib.Probability.Process.HittingTime

/-! # First entrance into an open set for a right-continuous process.

Strict sublevel events use countably many observations. At a finite entrance
the process lies in the closure of the open set; no continuity across jumps
is assumed.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace CriticalFK.F04.Entrance

variable {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E]
  [MeasurableSpace E] [BorelSpace E]
  {X : ℝ≥0 → Ω → E} {U : Set E} {M : ℝ≥0}

lemma dense_hit_iff (hc : ∀ ω, IsRightContinuous (fun t => X t ω))
    (hU : IsOpen U) (ω : Ω) (t : ℝ≥0) :
    (∃ s < t, X s ω ∈ U) ↔
      ∃ n : ℕ, TopologicalSpace.denseSeq ℝ≥0 n < t ∧
        X (TopologicalSpace.denseSeq ℝ≥0 n) ω ∈ U := by
  constructor
  · rintro ⟨s, hst, hs⟩
    have hn : (fun r => X r ω) ⁻¹' U ∈ 𝓝[>] s := (hc ω s) (hU.mem_nhds hs)
    obtain ⟨b, hb, hsub⟩ := (mem_nhdsGT_iff_exists_mem_Ioc_Ioo_subset hst).mp hn
    obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_mem_open
      isOpen_Ioo (nonempty_Ioo.mpr hb.1)
    exact ⟨n, hn.2.trans_le hb.2, hsub hn⟩
  · rintro ⟨n, hn, hU⟩
    exact ⟨_, hn, hU⟩

lemma measurableSet_hit_lt {𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    (hm : ∀ t, Measurable[𝓕 t] (X t))
    (hc : ∀ ω, IsRightContinuous (fun t => X t ω)) (hU : IsOpen U) (t : ℝ≥0) :
    MeasurableSet[𝓕 t] {ω | hittingBtwn X U 0 M ω < t} := by
  by_cases ht : t ≤ M
  · have he : {ω | hittingBtwn X U 0 M ω < t} =
        ⋃ n : {n : ℕ // TopologicalSpace.denseSeq ℝ≥0 n < t},
          {ω | X (TopologicalSpace.denseSeq ℝ≥0 n) ω ∈ U} := by
      ext ω
      simp only [mem_ofPred_eq, mem_iUnion, Subtype.exists]
      rw [hittingBtwn_lt_iff t ht]
      simp only [mem_Ico, zero_le, true_and]
      simpa only [exists_prop] using dense_hit_iff hc hU ω t
    rw [he]
    exact MeasurableSet.iUnion fun n =>
      𝓕.mono n.2.le _ (hm _ hU.measurableSet)
  · have he : {ω | hittingBtwn X U 0 M ω < t} = univ := by
      ext ω
      simp only [mem_ofPred_eq, mem_univ, iff_true]
      exact (hittingBtwn_le ω).trans_lt (lt_of_not_ge ht)
    rw [he]
    exact .univ

lemma measurable_hit {𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    (hm : ∀ t, Measurable[𝓕 t] (X t))
    (hc : ∀ ω, IsRightContinuous (fun t => X t ω)) (hU : IsOpen U) :
    Measurable (hittingBtwn X U 0 M) := by
  apply measurable_of_Iio
  intro t
  exact 𝓕.le t _ (measurableSet_hit_lt hm hc hU t)

lemma value_mem_closure (hc : ∀ ω, IsRightContinuous (fun t => X t ω))
    {ω : Ω} (hh : hittingBtwn X U 0 M ω < M) :
    X (hittingBtwn X U 0 M ω) ω ∈ closure U := by
  obtain ⟨s, hs, hUs⟩ := (hittingBtwn_lt_iff M le_rfl).mp hh
  have hex : ∃ j ∈ Icc 0 M, X j ω ∈ U := ⟨s, ⟨hs.1, hs.2.le⟩, hUs⟩
  simp only [hittingBtwn_def, hex, ite_true]
  let A := Icc (0 : ℝ≥0) M ∩ {t | X t ω ∈ U}
  have hA : A.Nonempty := ⟨s, ⟨hs.1, hs.2.le⟩, hUs⟩
  have hB : BddBelow A := ⟨0, fun _ _ => zero_le⟩
  have hsub : A ⊆ Ici (sInf A) := fun t ht => csInf_le hB ht
  have hc' : ContinuousWithinAt (fun t => X t ω) (Ici (sInf A)) (sInf A) := by
    have he : insert (sInf A) (Ioi (sInf A)) = Ici (sInf A) := by
      ext y
      simp [le_iff_eq_or_lt, eq_comm]
    rw [← he]
    exact (hc ω (sInf A)).insert
  exact (hc'.mono hsub).mem_closure (csInf_mem_closure hA hB) (fun _ h => h.2)

#print axioms measurable_hit
#print axioms value_mem_closure

end CriticalFK.F04.Entrance
