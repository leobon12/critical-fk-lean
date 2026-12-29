import CriticalFK.P31SignedAtoms
import CriticalFK.P31TransportIntensity

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.P31

lemma markMeasure_time_zero {J : Set ℝ≥0} {m : ℝ≥0 → ℝ} {t : ℝ≥0}
    (ht : t ∉ J) : MoT.Lev.markMeasure J m ({t} ×ˢ univ) = 0 := by
  rw [MoT.Lev.markMeasure, Measure.sum_apply _ ((measurableSet_singleton _).prod .univ)]
  apply ENNReal.tsum_eq_zero.mpr
  intro j
  rw [Measure.dirac_apply' _ ((measurableSet_singleton _).prod .univ), indicator_of_notMem]
  exact fun h => ht (h.1 ▸ j.property)

lemma markMeasure_identify {J K : Set ℝ≥0} {m n : ℝ≥0 → ℝ}
    (he : MoT.Lev.markMeasure J m = MoT.Lev.markMeasure K n)
    {t : ℝ≥0} (ht : t ∈ J) : t ∈ K ∧ n t = m t := by
  have hmass : MoT.Lev.markMeasure K n ({t} ×ˢ univ) = 1 := by
    rw [← he, MoT.POIA.markMeasure_singleton ht MeasurableSet.univ]
    simp
  have hK : t ∈ K := by
    by_contra h
    rw [markMeasure_time_zero h] at hmass
    exact zero_ne_one hmass
  refine ⟨hK, ?_⟩
  have h := congrArg (fun ν : Measure JumpSpace => ν ({t} ×ˢ {m t})) he
  rw [MoT.POIA.markMeasure_singleton ht (measurableSet_singleton _),
    MoT.POIA.markMeasure_singleton hK (measurableSet_singleton _)] at h
  by_contra hn
  simpa [hn] using h

lemma transport_jump {ν : Measure JumpSpace} {v w : Path} (r : Index) (skew : Bool)
    (hv : ν = jumpMeasure v) (hw : transportAtoms r skew ν = jumpMeasure w)
    {t : ℝ≥0} (ht : MoT.Lev.jump (eval v) t ≠ 0) :
    MoT.Lev.jump (eval w) t = transportSize r skew (MoT.Lev.jump (eval v) t) := by
  rw [hv, transportAtoms] at hw
  change (jumpMeasure v).map (Prod.map id (transportSize r skew)) = jumpMeasure w at hw
  rw [jumpMeasure, MoT.S32L5.map_markMeasure _ _ (measurable_transportSize r skew)] at hw
  exact (markMeasure_identify hw ht).2

theorem matched_jumps_from_atoms {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure JumpSpace} {Y : ℕ → Ω → Path} {Y₀ : Ω → Path}
    (skew : Bool) (r : ℕ → Index)
    (hr : Tendsto (fun n => (r n : ℝ)) atTop (𝓝 1))
    (h0 : ∀ᵐ ω ∂P, N ω = jumpMeasure (Y₀ ω))
    (h : ∀ n, ∀ᵐ ω ∂P, transportAtoms (r n) skew (N ω) = jumpMeasure (Y n ω)) :
    ∀ᵐ ω ∂P, ∀ t, MoT.Lev.jump (eval (Y₀ ω)) t ≠ 0 →
      (∀ n, MoT.Lev.jump (eval (Y n ω)) t =
        transportSize (r n) skew (MoT.Lev.jump (eval (Y₀ ω)) t)) ∧
      Tendsto (fun n => MoT.Lev.jump (eval (Y n ω)) t) atTop
        (𝓝 (MoT.Lev.jump (eval (Y₀ ω)) t)) := by
  filter_upwards [h0, ae_all_iff.mpr h] with ω h0 h t ht
  have he := fun n => transport_jump (r n) skew h0 (h n) ht
  exact ⟨he, (transportSize_limit_sequence skew r hr _).congr (fun n => (he n).symm)⟩

end CriticalFK.P31
