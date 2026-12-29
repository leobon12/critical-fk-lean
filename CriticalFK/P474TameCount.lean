import CriticalFK.P474TameClock
import CriticalFK.P106Side
import CriticalFK.P100Match

/-! Joint counting clocks and completed measurability of their duration. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P474.TameSamples
open S05
variable {X : Type} [MeasurableSpace X] (P : TameSamples X)

theorem positive_meas {T : X → ℝ≥0} (hT : Measurable T) :
    MeasurableSet {x | isPositiveBirth (P.geo x) (T x)} := by
  have he : {x | isPositiveBirth (P.geo x) (T x)} =
      ⋃ m, ({x | P106.has m (P.geo x)} ∩ {x | (P106.ends m (P.geo x)).2 = T x}) := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    exact P106.positive_iff _ _
  rw [he]
  exact MeasurableSet.iUnion fun m => (P.geo_meas (P106.has_meas m)).inter
    (measurableSet_eq_fun ((P106.ends_meas m).comp P.geo_meas).snd hT)

theorem cut_iff (γ : ℝ) (n : ℕ) (x : X) :
    (P.valid n x ∧ ∃ ch, rawCut γ (P.disk x) (P.geo x) n = some ch ∧
      ch.time = P.rawTime (rationalPoint n) x ∧
      ch.positive = decide (isPositiveBirth (P.geo x) (P.rawTime (rationalPoint n) x)) ∧
      ch.perimeter = P.size γ n x) ∨
    (¬ P.valid n x ∧ rawCut γ (P.disk x) (P.geo x) n = none) := by
  by_cases hv : P.valid n x
  · have hc := (P.valid_iff n x).1 hv
    have ht : (birthTime (P.disk x) (P.geo x) (rationalPoint n)).toNNReal =
        P.rawTime (rationalPoint n) x := congrArg ENNReal.toNNReal (P.birth_eq (rationalPoint n) x)
    refine Or.inl ⟨hv, P100.recd γ (P.disk x) (P.geo x) (rationalPoint n),
      P100.raw_iff.2 ⟨hc.1, hc.2, rfl⟩, ht, ?_, ?_⟩
    · exact congrArg (fun s => decide (isPositiveBirth (P.geo x) s)) ht
    · change ((pulledDisk γ (P.disk x).1.1
        (componentChart (bornRegion (P.disk x) (P.geo x) (rationalPoint n)))).2.2 univ).toReal = _
      exact (P.size_eq γ hv).symm
  · refine Or.inr ⟨hv, Option.eq_none_iff_forall_not_mem.2 ?_⟩
    intro ch hc
    obtain ⟨h1, h2, -⟩ := P100.raw_iff.1 hc
    exact hv ((P.valid_iff n x).2 ⟨h1, h2⟩)

def count (γ : ℝ) (k : ℕ) (p : X × ℝ≥0) : ℝ :=
  ({n | P.valid n p.1 ∧ isPositiveBirth (P.geo p.1) (P.rawTime (rationalPoint n) p.1) ∧
    P.rawTime (rationalPoint n) p.1 ∈ Ioc (0 : ℝ≥0) p.2 ∧
    P.size γ n p.1 ∈ Ioc ((1 / 2 : ℝ) ^ k) (2 * (1 / 2 : ℝ) ^ k)}.ncard : ℝ)

def clock (γ : ℝ) (p : X × ℝ≥0) : ℝ :=
  limUnder atTop fun k : ℕ => P.count γ k p / countRate γ ((1 / 2 : ℝ) ^ k)

theorem clock_meas (γ : ℝ) : Measurable (P.clock γ) := by
  have hm (k : ℕ) : Measurable (P.count γ k) := by
    refine MoT.S08I.measurable_ncard fun n => ?_
    have ht : Measurable fun p : X × ℝ≥0 => P.rawTime (rationalPoint n) p.1 :=
      (P.rawTime_meas (rationalPoint n)).comp measurable_fst
    exact (measurable_fst (P.valid_meas n)).inter
      ((measurable_fst (P.positive_meas (P.rawTime_meas _))).inter
        (((measurableSet_lt measurable_const ht).inter
          (measurableSet_le ht measurable_snd)).inter
          (((P.size_meas γ n).comp measurable_fst) measurableSet_Ioc)))
  exact measurable_limUnder fun k => (hm k).div_const _

theorem clock_eq (γ : ℝ) (x : X) (s : ℝ≥0) :
    quantumClock γ (P.disk x) (P.geo x) s = P.clock γ (x, s) := by
  unfold quantumClock recoveredClock clock
  congr 1
  funext k
  congr 1
  unfold positiveCount count
  congr 2
  ext n
  constructor
  · rintro ⟨ch, hc, hp, hw⟩
    rcases P.cut_iff γ n x with ⟨hv, ch', hc', ht, hpos, hl⟩ | ⟨-, hnone⟩
    · obtain rfl : ch' = ch := Option.some.inj (hc'.symm.trans hc)
      refine ⟨hv, ?_, ?_, ?_⟩
      · rw [hpos] at hp; exact of_decide_eq_true hp
      · rw [← ht]; exact hw.1
      · rw [← hl]; exact hw.2
    · rw [hc] at hnone; cases hnone
  · rintro ⟨hv, hp, ht, hl⟩
    rcases P.cut_iff γ n x with ⟨-, ch, hc, htime, hpos, hsize⟩ | ⟨hn, -⟩
    · refine ⟨ch, hc, ?_, ?_, ?_⟩
      · rw [hpos]; exact decide_eq_true hp
      · rwa [htime]
      · rwa [hsize]
    · exact (hn hv).elim

theorem duration_aemeasurable (γ : ℝ) (μ : Measure X) [SFinite μ] :
    AEMeasurable (fun x => duration γ (P.disk x) (P.geo x)) μ := by
  have hn : NullMeasurable (fun x => duration γ (P.disk x) (P.geo x)) μ := by
    refine @measurable_of_Ioi ℝ≥0∞ (NullMeasurableSpace X μ) _ _ _ _ _ _ _ _ fun a => ?_
    change NullMeasurableSet {x | a < duration γ (P.disk x) (P.geo x)} μ
    have he : {x | a < duration γ (P.disk x) (P.geo x)} =
        {x | ∃ s, a < ENNReal.ofReal (P.clock γ (x, s))} := by
      ext x
      simp only [mem_ofPred_eq, duration, lt_iSup_iff, P.clock_eq]
    rw [he]
    exact P106.null_exists μ (measurableSet_lt measurable_const (P.clock_meas γ).ennreal_ofReal)
  exact hn.aemeasurable

end CriticalFK.P474.TameSamples
