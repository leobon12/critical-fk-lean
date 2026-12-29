import CriticalFK.S05DefsStable
import CriticalFK.S05DefsTransfer

/-! The reference projection: finite mass of every window, no mass outside, sigma-finite.
For any value `c` of the disk constant, so for the frozen and for the repaired lifts. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P100
open CriticalFK.S05

def refDens (γ c : ℝ) (t : ℝ≥0) (p : Split × LengthPath) : ℝ≥0∞ :=
  if positiveThrough p.1 t p.2 then
    ENNReal.ofReal (c * total (p.1 + p.2.val t) ^ (-1 - index γ)) else 0

def referenceWith (γ c : ℝ) (t : ℝ≥0) : Measure LengthProjection :=
  (((volume : Measure Split).prod (stableLaw γ)).withDensity (refDens γ c t)).map
    (fun p => (p.1, stoppedPath p.2 t))

theorem reference_eq (γ : ℝ) (t : ℝ≥0) :
    referenceProjection γ t = referenceWith γ (diskConstant γ) t := rfl

theorem measurable_side (i : Bool) : Measurable fun z : Split => sideValue z i := by
  cases i
  · exact measurable_fst
  · exact measurable_snd

theorem measurableSet_window (t : ℝ≥0) (n : ℕ) : MeasurableSet (projectionWindow t n) := by
  have e : projectionWindow t n = ⋂ i : Bool,
      {p : LengthProjection | sideValue p.1 i ∈ Icc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)} ∩
      {p | sideValue (p.1 + p.2 t) i ∈ Icc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)} := by
    ext p; simp [projectionWindow]
  rw [e]
  exact MeasurableSet.iInter fun i =>
    (((measurable_side i).comp measurable_fst) measurableSet_Icc).inter
      (((measurable_side i).comp (measurable_fst.add ((measurable_pi_apply t).comp measurable_snd)))
        measurableSet_Icc)

theorem measurable_project (t : ℝ≥0) :
    Measurable fun p : Split × LengthPath => ((p.1, stoppedPath p.2 t) : LengthProjection) :=
  measurable_fst.prodMk (measurable_pi_iff.2 fun s =>
    ((measurable_pi_apply (min s t)).comp measurable_subtype_coe).comp measurable_snd)

theorem index_pos' {γ : ℝ} (h : Subcritical γ) : 0 < index γ := by
  have := h.1
  unfold index kappa; positivity

theorem window_finite {γ c : ℝ} (h : Subcritical γ) (hc : 0 < c) (hP : IsProbabilityMeasure (stableLaw γ))
    (t : ℝ≥0) (n : ℕ) : referenceWith γ c t (projectionWindow t n) < ⊤ := by
  have mS := measurable_project t (measurableSet_window t n)
  have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  set B : Set Split := Icc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) ×ˢ Icc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)
  unfold referenceWith
  rw [Measure.map_apply (measurable_project t) (measurableSet_window t n), withDensity_apply _ mS]
  set K : ℝ≥0∞ := ENNReal.ofReal (c * (1 / ((n : ℝ) + 1)) ^ (-1 - index γ))
  calc _ ≤ ∫⁻ _ in (fun p : Split × LengthPath => ((p.1, stoppedPath p.2 t) : LengthProjection)) ⁻¹'
          projectionWindow t n, K ∂(volume : Measure Split).prod (stableLaw γ) := by
        refine setLIntegral_mono' mS fun p hp => ?_
        unfold refDens
        split_ifs with hpos
        · refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hc.le)
          refine Real.rpow_le_rpow_of_nonpos hn ?_ (by linarith [index_pos' h])
          have h0 := (hp false).2.1
          have h1 := (hp true).2.1
          have e : stoppedPath p.2 t t = p.2.val t := by simp [stoppedPath]
          simp only [e, sideValue, ite_true, Bool.false_eq_true, ite_false] at h0 h1
          unfold total
          linarith
        · exact bot_le
    _ ≤ K * ((volume : Measure Split).prod (stableLaw γ)) (B ×ˢ univ) := by
        rw [setLIntegral_const]
        gcongr
        intro p hp
        have h0 := (hp false).1
        have h1 := (hp true).1
        simp only [sideValue, ite_true, Bool.false_eq_true, ite_false] at h0 h1
        exact ⟨⟨h0, h1⟩, mem_univ _⟩
    _ < ⊤ := by
        rw [Measure.prod_prod, measure_univ, mul_one]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (isCompact_Icc.prod isCompact_Icc).measure_lt_top

theorem exists_window {a : ℝ} (h : 0 < a) :
    ∃ N : ℕ, ∀ n ≥ N, a ∈ Icc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) := by
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt h
  obtain ⟨k, hk⟩ := exists_nat_ge a
  refine ⟨max m k, fun n hn => ⟨le_trans ?_ hm.le, ?_⟩⟩
  · have : (m : ℝ) ≤ n := by exact_mod_cast (le_max_left m k).trans hn
    gcongr
  · have : (k : ℝ) ≤ n := by exact_mod_cast (le_max_right m k).trans hn
    linarith

theorem mem_windows {t : ℝ≥0} {p : LengthProjection} (h0 : p.1 ∈ positiveSplits)
    (h1 : p.1 + p.2 t ∈ positiveSplits) : p ∈ ⋃ n, projectionWindow t n := by
  obtain ⟨a, ha⟩ := exists_window h0.1
  obtain ⟨b, hb⟩ := exists_window h0.2
  obtain ⟨c, hc⟩ := exists_window h1.1
  obtain ⟨d, hd⟩ := exists_window h1.2
  refine mem_iUnion.2 ⟨a + b + c + d, fun i => ?_⟩
  cases i
  · exact ⟨ha _ (by omega), hc _ (by omega)⟩
  · exact ⟨hb _ (by omega), hd _ (by omega)⟩

theorem windows_full {γ : ℝ} (c : ℝ) (t : ℝ≥0) (hP : IsProbabilityMeasure (stableLaw γ))
    (h0 : ∀ᵐ w ∂stableLaw γ, w.val 0 = 0) :
    referenceWith γ c t (⋃ n, projectionWindow t n)ᶜ = 0 := by
  have mU : MeasurableSet (⋃ n, projectionWindow t n)ᶜ :=
    (MeasurableSet.iUnion fun n => measurableSet_window t n).compl
  have mS := measurable_project t mU
  unfold referenceWith
  rw [Measure.map_apply (measurable_project t) mU, withDensity_apply _ mS]
  have ae : ∀ᵐ p ∂(volume : Measure Split).prod (stableLaw γ), p.2.val 0 = 0 :=
    Measure.quasiMeasurePreserving_snd.ae h0
  refine (setLIntegral_congr_fun_ae mS (g := fun _ => 0) ?_).trans (by simp)
  filter_upwards [ae] with p hp hmem
  unfold refDens
  refine ite_eq_right fun hpos => hmem (mem_windows ?_ ?_)
  · have := hpos 0 ⟨le_rfl, bot_le⟩
    rwa [hp, add_zero] at this
  · have := hpos t ⟨bot_le, le_rfl⟩
    simpa [stoppedPath] using this

/-- Clauses 5, 6 and 7 of the saturation statement. -/
theorem reference_exhaustion {γ c : ℝ} (h : Subcritical γ) (hc : 0 < c) (t : ℝ≥0)
    (hP : IsProbabilityMeasure (stableLaw γ)) (h0 : ∀ᵐ w ∂stableLaw γ, w.val 0 = 0) :
    SigmaFinite (referenceWith γ c t) ∧
    (∀ n, referenceWith γ c t (projectionWindow t n) < ⊤) ∧
    referenceWith γ c t (⋃ n, projectionWindow t n)ᶜ = 0 := by
  have hf := window_finite h hc hP t
  have hz := windows_full c t hP h0
  refine ⟨⟨⟨⟨fun n => projectionWindow t n ∪ (⋃ n, projectionWindow t n)ᶜ, fun _ => trivial,
    fun n => (measure_union_le _ _).trans_lt (by rw [hz, add_zero]; exact hf n), ?_⟩⟩⟩, hf, hz⟩
  rw [← iUnion_union, union_compl_self]

end CriticalFK.P100
#print axioms CriticalFK.P100.reference_exhaustion
