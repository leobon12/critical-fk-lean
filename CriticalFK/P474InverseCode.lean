import CriticalFK.P474SamplePost

/-! Countable reconstruction of the inverse clock, including its empty-set value. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P474
open S05

def inverseInf (K : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ≥0∞ :=
  ⨅ s : {s : ℝ≥0 // (t : ℝ) < K s}, (s.val : ℝ≥0∞)

theorem inverseInf_toNNReal (K : ℝ≥0 → ℝ) (t : ℝ≥0) :
    (inverseInf K t).toNNReal = sInf {s | (t : ℝ) < K s} := by
  rw [inverseInf, ENNReal.toNNReal_iInf (fun _ => ENNReal.coe_ne_top)]
  simp only [ENNReal.toNNReal_coe, ← sInf_range, Subtype.range_coe_subtype]

theorem inverseInf_value (K : ℝ≥0 → ℝ) (t : ℝ≥0) :
    inverseInf K t = if (t : ℝ≥0∞) < ⨆ s, ENNReal.ofReal (K s)
      then ((sInf {s | (t : ℝ) < K s} : ℝ≥0) : ℝ≥0∞) else ⊤ := by
  have he : (t : ℝ≥0∞) < ⨆ s, ENNReal.ofReal (K s) ↔ ∃ s, (t : ℝ) < K s := by
    rw [lt_iSup_iff]
    simp only [ENNReal.coe_lt_ofReal]
  by_cases h : ∃ s, (t : ℝ) < K s
  · rw [ite_eq_left (he.2 h)]
    change (⨅ s : {s : ℝ≥0 // (t : ℝ) < K s}, (s.val : ℝ≥0∞)) = _
    calc
      _ = ⨅ s ∈ {s : ℝ≥0 | (t : ℝ) < K s}, (s : ℝ≥0∞) := iInf_subtype
      _ = _ := (ENNReal.coe_sInf (s := {s : ℝ≥0 | (t : ℝ) < K s}) h).symm
  · rw [ite_eq_right (fun ht => h (he.1 ht))]
    unfold inverseInf
    exact iInf_eq_top.2 fun s => (h ⟨s.val, s.property⟩).elim

theorem inverseInf_rat (K : ℝ≥0 → ℝ) (t : ℝ≥0) :
    inverseInf K t = ⨅ n : ℕ, if t < rationalTime n
      then inverseInf K (rationalTime n) else ⊤ := by
  apply le_antisymm
  · refine le_iInf fun n => ?_
    split_ifs with hn
    · refine le_iInf fun s => ?_
      exact iInf_le_of_le ⟨s.val, (NNReal.coe_lt_coe.2 hn).trans s.property⟩ le_rfl
    · exact le_top
  · refine le_iInf fun s => ?_
    have ht : t < (K s.val).toNNReal :=
      (Real.lt_toNNReal_iff_coe_lt).2 s.property
    obtain ⟨n, hn⟩ := P105.rational_dense.exists_mem_open isOpen_Ioo (nonempty_Ioo.2 ht)
    refine iInf_le_of_le n ?_
    rw [ite_eq_left hn.1]
    refine iInf_le_of_le ⟨s.val, ?_⟩ le_rfl
    exact (Real.lt_toNNReal_iff_coe_lt).1 hn.2

def inverseCode (v : ℝ≥0∞ × (ℕ → ℝ≥0)) (t : ℝ≥0) : ℝ≥0 :=
  (⨅ n : ℕ, if t < rationalTime n ∧ (rationalTime n : ℝ≥0∞) < v.1
    then (v.2 n : ℝ≥0∞) else ⊤).toNNReal

theorem inverseCode_measurable :
    Measurable fun p : (ℝ≥0∞ × (ℕ → ℝ≥0)) × ℝ≥0 => inverseCode p.1 p.2 := by
  refine (Measurable.iInf fun n => ?_).ennreal_toNNReal
  exact Measurable.ite
    ((measurableSet_lt measurable_snd measurable_const).inter
      (measurableSet_lt measurable_const measurable_fst.fst))
    ((measurable_pi_apply n).comp measurable_fst.snd).coe_nnreal_ennreal measurable_const

theorem completeAt_code (γ : ℝ) (d : MarkedD) (g : Geometry) (t : ℝ≥0) :
    completeAt γ d g t = inverseCode
      (duration γ d g, fun n => completeAt γ d g (rationalTime n)) t := by
  rw [completeAt, ← inverseInf_toNNReal, inverseInf_rat]
  unfold inverseCode
  congr 1
  apply iInf_congr
  intro n
  rw [inverseInf_value]
  change (if t < rationalTime n then
    (if (rationalTime n : ℝ≥0∞) < duration γ d g then
      (completeAt γ d g (rationalTime n) : ℝ≥0∞) else ⊤) else ⊤) = _
  by_cases h1 : t < rationalTime n <;>
    by_cases h2 : (rationalTime n : ℝ≥0∞) < duration γ d g <;> simp [h1, h2]

namespace RawSamples
variable {X : Type} [MeasurableSpace X] (P : RawSamples X)

/-- A Borel inverse clock agreeing at every requested time on one full-measure set. -/
theorem complete_version (γ : ℝ) (μ : Measure X) [SFinite μ] :
    ∃ C : X → ℝ≥0 → ℝ≥0, Measurable (Function.uncurry C) ∧
      ∀ᵐ x ∂μ, ∀ t, C x t = completeAt γ (P.disk x) (P.geo x) t := by
  have hm : AEMeasurable (fun x => (duration γ (P.disk x) (P.geo x),
      fun n => completeAt γ (P.disk x) (P.geo x) (rationalTime n))) μ :=
    (P.duration_aemeasurable γ μ).prodMk
      (aemeasurable_pi_iff.2 fun n => P.complete_aemeasurable γ μ measurable_const)
  refine ⟨fun x t => inverseCode (hm.mk _ x) t, ?_, ?_⟩
  · exact inverseCode_measurable.comp
      ((hm.measurable_mk.comp measurable_fst).prodMk measurable_snd)
  · filter_upwards [hm.ae_eq_mk] with x hx t
    rw [← hx, completeAt_code]

end RawSamples
end CriticalFK.P474
