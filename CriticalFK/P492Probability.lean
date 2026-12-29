import CriticalFK.P492NearEvent
import CriticalFK.P492Subsequence

/-! Passing from an almost-sure sequence coupling to couplings with a
prescribed probability of failure. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P492
open S48

theorem measure_bad_tendsto {W : Type*} [MeasurableSpace W] {Q : Measure W}
    [IsFiniteMeasure Q] {p : ℕ → W → Prop}
    (hm : ∀ n, NullMeasurableSet {z | p n z} Q)
    (h : ∀ᵐ z ∂Q, ∀ᶠ n in atTop, p n z) :
    Tendsto (fun n => Q {z | ¬ p n z}) atTop (𝓝 0) := by
  let B (n : ℕ) : Set W := ⋃ m ≥ n, {z | ¬ p m z}
  have hB (n : ℕ) : NullMeasurableSet (B n) Q :=
    NullMeasurableSet.iUnion fun m => NullMeasurableSet.iUnion fun _ => (hm m).compl
  have hanti : Antitone B := by
    intro n m hnm z hz
    obtain ⟨i, hi, hz⟩ := mem_iUnion₂.1 hz
    exact mem_iUnion₂.2 ⟨i, hnm.trans hi, hz⟩
  have hzero : Q (⋂ n, B n) = 0 := by
    apply measure_mono_null _ (ae_iff.1 h)
    intro z hz hz'
    obtain ⟨N, hN⟩ := eventually_atTop.1 hz'
    obtain ⟨i, hi, hbad⟩ := mem_iUnion₂.1 (mem_iInter.1 hz N)
    exact hbad (hN i hi)
  have ht := tendsto_measure_iInter_atTop hB hanti ⟨0, measure_ne_top _ _⟩
  rw [hzero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => bot_le)
  intro n
  apply measure_mono
  intro z hz
  exact mem_iUnion₂.2 ⟨n, le_rfl, hz⟩

theorem coupledUpTo_of_sequence (hmeas : S48.NearMeasurable)
    {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω} (hT : IsDiskTree T)
    {k : ℕ → ℕ} {Q : Measure ((ℕ → FDisk) × Ω)} (hQ : SequenceCoupling T k Q)
    {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    (h : ∀ᵐ z ∂Q, ∀ᶠ n in atTop, Near T d ε (z.1 n) z.2) :
    ∀ᶠ n in atTop, P191.CoupledUpTo ε (finiteLaw (k n)) T.law (Near T d ε) := by
  haveI := hQ.1
  have hm (n : ℕ) : Measurable (fun z : (ℕ → FDisk) × Ω => (z.1 n, z.2)) := by fun_prop
  have hevent (n : ℕ) := near_event hmeas hT
    (show Measurable (fun z : (ℕ → FDisk) × Ω => z.1 n) by fun_prop)
    measurable_snd hQ.2.2 d hε
  have hbad := (measure_bad_tendsto hevent h).eventually_lt_const (ENNReal.ofReal_pos.2 hε)
  filter_upwards [hbad] with n hn
  let R := Q.map (fun z => (z.1 n, z.2))
  have hR1 : R.map Prod.fst = finiteLaw (k n) := by
    rw [Measure.map_map measurable_fst (hm n)]
    exact hQ.2.1 n
  have hR2 : R.map Prod.snd = T.law := by
    rw [Measure.map_map measurable_snd (hm n)]
    exact hQ.2.2
  refine ⟨R, (Measure.isProbabilityMeasure_map_iff (hm n).aemeasurable).2 inferInstance,
    hR1, hR2, ?_⟩
  change (Q.map (fun z => (z.1 n, z.2))) {z | Near T d ε z.1 z.2}ᶜ ≤ _
  rw [Measure.map_apply₀ (hm n).aemeasurable
    (near_event hmeas hT measurable_fst measurable_snd hR2 d hε).compl]
  exact hn.le

#print axioms coupledUpTo_of_sequence
end CriticalFK.P492
