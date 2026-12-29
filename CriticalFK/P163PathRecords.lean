import CriticalFK.P163Boxes
import Mathlib.Topology.MetricSpace.PiNat

/-! A countable family of continuous compact-prefix observations. Each box
has one mass coordinate and the coordinates of a Hilbert-cube path embedding. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P163
open S08
attribute [local instance] vectorMetric
local instance : MetricSpace VectorPath := MetricSpace.ofT0PseudoMetricSpace _

def pathCode : VectorPath → ℕ → unitInterval :=
  Metric.PiNatEmbed.exists_embedding_to_hilbert_cube.choose

lemma pathCode_embedding : Topology.IsEmbedding pathCode :=
  Metric.PiNatEmbed.exists_embedding_to_hilbert_cube.choose_spec

abbrev RecordIndex := ℚ × ℕ × Option ℕ

def recordCut (i : RecordIndex) : ℝ≥0 := Real.toNNReal (i.1 : ℝ)
def recordLower (i : RecordIndex) : ℝ := ((i.2.1 : ℝ) + 2)⁻¹
def recordUpper (i : RecordIndex) : ℝ := (i.2.1 : ℝ) + 2

lemma recordLower_pos (i : RecordIndex) : 0 < recordLower i := by
  unfold recordLower
  positivity

lemma recordLower_lt_upper (i : RecordIndex) : recordLower i < recordUpper i := by
  have hk : 1 < (i.2.1 : ℝ) + 2 := by have := Nat.cast_nonneg (α := ℝ) i.2.1; linarith
  exact (inv_lt_one_of_one_lt₀ hk).trans hk

def recordTest (i : RecordIndex) (p : VectorPath) : ℝ :=
  boxBump (recordCut i) (recordLower i) (recordUpper i) p *
    match i.2.2 with | none => 1 | some n => (pathCode p n : ℝ)

lemma continuous_recordTest (i : RecordIndex) : Continuous (recordTest i) := by
  apply (continuous_boxBump _ _ _).mul
  cases hi : i.2.2 with
  | none => simpa only [hi] using (continuous_const (y := (1 : ℝ)))
  | some n =>
      simpa only [hi, Function.comp_def] using continuous_subtype_val.comp
        ((continuous_apply n).comp pathCode_embedding.continuous)

lemma recordTest_mem (i : RecordIndex) (p : VectorPath) : recordTest i p ∈ Icc 0 1 := by
  have hb := boxBump_mem (recordCut i) (recordLower i) (recordUpper i) p
  unfold recordTest
  cases hi : i.2.2 with
  | none => simpa using hb
  | some n =>
      have hp := (pathCode p n).property
      exact ⟨mul_nonneg hb.1 hp.1, mul_le_one₀ hb.2 hp.1 hp.2⟩

lemma recordTest_support (i : RecordIndex) (p : VectorPath) (hp : recordTest i p ≠ 0) :
    CompactSurvival (recordCut i) (recordLower i) (recordUpper i) p := by
  by_contra hb
  apply hp
  simp [recordTest, boxBump_eq_zero hb]

lemma pathCode_tendsto {X : ℕ → VectorPath} {x : VectorPath}
    (hc : ∀ j, Tendsto (fun n => (pathCode (X n) j : ℝ)) atTop
      (𝓝 (pathCode x j : ℝ))) : Tendsto X atTop (𝓝 x) := by
  apply pathCode_embedding.isInducing.tendsto_nhds_iff.mpr
  apply tendsto_pi_nhds.mpr
  intro j
  exact tendsto_subtype_rng.mpr (hc j)

/-- The mass coordinate removes the vanishing-box ambiguity. -/
lemma weighted_pathCode_tendsto {X : ℕ → VectorPath} {x : VectorPath}
    {a : ℕ → ℝ} {a₀ : ℝ} (ha : Tendsto a atTop (𝓝 a₀)) (ha₀ : a₀ ≠ 0)
    (hc : ∀ j, Tendsto (fun n => a n * (pathCode (X n) j : ℝ)) atTop
      (𝓝 (a₀ * (pathCode x j : ℝ)))) : Tendsto X atTop (𝓝 x) := by
  apply pathCode_tendsto
  intro j
  have ht := (hc j).div ha ha₀
  rw [mul_div_cancel_left₀ _ ha₀] at ht
  apply ht.congr'
  filter_upwards [ha.eventually_ne ha₀] with n hn
  exact mul_div_cancel_left₀ _ hn

#print axioms pathCode_embedding
#print axioms weighted_pathCode_tendsto
end CriticalFK.P163
