import CriticalFK.P30RingEL3
import IGBlueprint.Lib.N79_1RingUnique

/-! P335: uniform boundary collars for changes of annulus parametrization. -/

noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal
namespace CriticalFK.P335
open CriticalFK.S15 CriticalFK.P30

theorem compact_uniform_gap {X : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) {f : X → ℝ} (hf : ContinuousOn f K)
    (hp : ∀ x ∈ K, 0 < f x) : ∃ δ > 0, ∀ x ∈ K, δ ≤ f x := by
  by_cases hn : K.Nonempty
  · obtain ⟨x, hx, hm⟩ := hK.exists_isMinOn hn hf
    exact ⟨f x, hp x hx, hm⟩
  · exact ⟨1, one_pos, fun x hx => (hn ⟨x, hx⟩).elim⟩

variable {L : ℝ} {h k : ℂ → ℂ} {D Γa Γb : Set ℂ}

theorem ring_inner_collar (H : RingPar L h D Γa Γb) (K : RingPar L k D Γa Γb)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ z ∈ ann (Real.exp (-L)), ∀ w ∈ ann (Real.exp (-L)),
      h z = k w → ‖z‖ < Real.exp (-L) + δ → ‖w‖ < Real.exp (-L) + ε := by
  let A := cann (Real.exp (-L))
  letI : CompactSpace A := isCompact_iff_compactSpace.1 (isCompact_cann _)
  have hc : Continuous fun q : A × A => h (q.1 : ℂ) :=
    (continuousOn_iff_continuous_restrict.1 H.cont).comp continuous_fst
  have hd : Continuous fun q : A × A => k (q.2 : ℂ) :=
    (continuousOn_iff_continuous_restrict.1 K.cont).comp continuous_snd
  let B : Set (A × A) := {q | h (q.1 : ℂ) = k (q.2 : ℂ) ∧
    Real.exp (-L) + ε ≤ ‖(q.2 : ℂ)‖}
  have hB : IsCompact B := ((isClosed_eq hc hd).inter
    (isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd).norm)).isCompact
  obtain ⟨δ, hδ, hmin⟩ := compact_uniform_gap hB
    (f := fun q : A × A => ‖(q.1 : ℂ)‖ - Real.exp (-L)) (by fun_prop) (by
      intro q hq
      apply sub_pos.2
      by_contra hn
      have he : ‖(q.1 : ℂ)‖ = Real.exp (-L) := le_antisymm (not_lt.1 hn) q.1.2.1
      have hi := H.inner _ he
      rw [hq.1] at hi
      rcases eq_or_lt_of_le q.2.2.2 with ho | ho
      · exact disjoint_left.1 K.ab hi (K.outer _ ho)
      · exact disjoint_left.1 K.da (K.bij.mapsTo ⟨by linarith [hq.2], ho⟩) hi)
  refine ⟨δ, hδ, fun z hz w hw he hnear => ?_⟩
  by_contra hn
  have hm := hmin (⟨z, hz.1.le, hz.2.le⟩, ⟨w, hw.1.le, hw.2.le⟩) ⟨he, not_lt.1 hn⟩
  dsimp only at hm
  linarith

theorem ring_outer_collar (H : RingPar L h D Γa Γb) (K : RingPar L k D Γa Γb)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ z ∈ ann (Real.exp (-L)), ∀ w ∈ ann (Real.exp (-L)),
      h z = k w → 1 - δ < ‖z‖ → 1 - ε < ‖w‖ := by
  let A := cann (Real.exp (-L))
  letI : CompactSpace A := isCompact_iff_compactSpace.1 (isCompact_cann _)
  have hc : Continuous fun q : A × A => h (q.1 : ℂ) :=
    (continuousOn_iff_continuous_restrict.1 H.cont).comp continuous_fst
  have hd : Continuous fun q : A × A => k (q.2 : ℂ) :=
    (continuousOn_iff_continuous_restrict.1 K.cont).comp continuous_snd
  let B : Set (A × A) := {q | h (q.1 : ℂ) = k (q.2 : ℂ) ∧ ‖(q.2 : ℂ)‖ ≤ 1 - ε}
  have hB : IsCompact B := ((isClosed_eq hc hd).inter
    (isClosed_le (continuous_subtype_val.comp continuous_snd).norm continuous_const)).isCompact
  obtain ⟨δ, hδ, hmin⟩ := compact_uniform_gap hB
    (f := fun q : A × A => 1 - ‖(q.1 : ℂ)‖) (by fun_prop) (by
      intro q hq
      apply sub_pos.2
      by_contra hn
      have he : ‖(q.1 : ℂ)‖ = 1 := le_antisymm q.1.2.2 (not_lt.1 hn)
      have hi := H.outer _ he
      rw [hq.1] at hi
      rcases eq_or_lt_of_le q.2.2.1 with ho | ho
      · exact disjoint_left.1 K.ab (K.inner _ ho.symm) hi
      · exact disjoint_left.1 K.db (K.bij.mapsTo ⟨ho, by linarith [hq.2]⟩) hi)
  refine ⟨δ, hδ, fun z hz w hw he hnear => ?_⟩
  by_contra hn
  have hm := hmin (⟨z, hz.1.le, hz.2.le⟩, ⟨w, hw.1.le, hw.2.le⟩) ⟨he, not_lt.1 hn⟩
  dsimp only at hm
  linarith

theorem ring_change_norm_le (H : RingPar L h D Γa Γb) (K : RingPar L k D Γa Γb)
    {f : ℂ → ℂ} (hf : ∀ z ∈ ann (Real.exp (-L)),
      f z ∈ ann (Real.exp (-L)) ∧ h z = k (f z))
    (hd : DifferentiableOn ℂ f (ann (Real.exp (-L))))
    {z : ℂ} (hz : z ∈ ann (Real.exp (-L))) : ‖f z‖ ≤ ‖z‖ := by
  apply IGBlueprint.Lib.N79_1Ring.norm_le_of_edges (Real.exp_pos _)
    (fun z hz => (hf z hz).1) hd _ hz
  intro ε hε
  obtain ⟨δi, hi, hinner⟩ := ring_inner_collar H K hε
  obtain ⟨δo, ho, houter⟩ := ring_outer_collar H K hε
  refine ⟨min δi δo, lt_min hi ho, fun z hz => ⟨?_, ?_⟩⟩
  · intro hnear
    apply houter z hz (f z) (hf z hz).1 (hf z hz).2
    linarith [min_le_right δi δo]
  · intro hnear
    apply hinner z hz (f z) (hf z hz).1 (hf z hz).2
    linarith [min_le_left δi δo]

end CriticalFK.P335
