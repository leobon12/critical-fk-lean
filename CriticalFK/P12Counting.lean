import CriticalFK.P12ConfigPolish
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace CriticalFK.P12
variable {α : Type*} [MetricSpace α] {W : Weight α}

def pointTest (φ : Pos W → ℝ≥0∞) : Pointed W → ℝ≥0∞ :=
  Function.extend Pointed.some φ (fun _ => 0)

lemma pointTest_some (φ : Pos W → ℝ≥0∞) (a : Pos W) : pointTest φ (Pointed.some a) = φ a :=
  Function.Injective.extend_apply (f := (Pointed.some : Pos W → Pointed W))
    (fun _ _ h => Pointed.some.inj h) φ (fun _ => 0) a

lemma pointTest_zero (φ : Pos W → ℝ≥0∞) : pointTest φ 0 = 0 := by
  apply Function.extend_apply'
  rintro ⟨a, h⟩
  cases h

lemma representation_sum {m : Config W} {f : Seq W} (R : Representation m f) (φ : Pos W → ℝ≥0∞) :
    (∑' i : Occ m.mult, φ i.val.1) = ∑' n, pointTest φ (f n) := by
  have h := R.injective.tsum_eq (f := fun n => pointTest φ (f n)) (fun n hn =>
    R.covers n (fun hzero => hn (by change pointTest φ (f n) = 0; rw [hzero, pointTest_zero])))
  simpa only [R.value, pointTest_some] using h

lemma pointTest_measurable [CompleteSpace α] [SecondCountableTopology α]
    (a₀ : α) (ha₀ : W.w a₀ = 0) (φ : Pos W → ℝ≥0∞)
    (hφ : @Measurable _ _ (borel (Pos W)) _ φ) :
    @Measurable _ _ (borel (Pointed W)) _ (pointTest φ) := by
  borelize α (Pos W) (Pointed W)
  letI := Pointed.secondCountable W a₀ ha₀
  have hw : LipschitzWith 2 W.w := LipschitzWith.of_dist_le_mul (fun a b => W.lip a b)
  haveI : PolishSpace (Pos W) := (isOpen_lt continuous_const hw.continuous).polishSpace
  have hs : LipschitzWith 2 (Pointed.some : Pos W → Pointed W) :=
    LipschitzWith.of_dist_le_mul (fun a b => Pointed.dist_some_le W a b)
  exact (hs.continuous.measurableEmbedding (fun _ _ h => Pointed.some.inj h)).measurable_extend
    hφ measurable_const

lemma config_sum_measurable [CompleteSpace α] [SecondCountableTopology α]
    (a₀ : α) (ha₀ : W.w a₀ = 0) (φ : Pos W → ℝ≥0∞)
    (hφ : @Measurable _ _ (borel (Pos W)) _ φ) :
    @Measurable _ _ (borel (Config W)) _ (fun m : Config W => ∑' i : Occ m.mult, φ i.val.1) := by
  borelize α (Pos W) (Pointed W) (Seq W) (Config W)
  letI := Pointed.complete W a₀ ha₀
  letI := seq_secondCountable a₀ ha₀
  letI := config_secondCountable a₀ ha₀
  have hp := pointTest_measurable a₀ ha₀ φ hφ
  apply (decode_lipschitz.continuous.measurable.measurable_comp_iff_of_surjective decode_surjective).mp
  have hsum : Measurable (fun f : Seq W => ∑' n, pointTest φ (f n)) := by
    apply Measurable.ennreal_tsum
    intro n
    have he : LipschitzWith 1 (fun f : Seq W => f n) := by
      apply LipschitzWith.of_dist_le_mul
      intro f g
      exact (seq_dist_apply_le f g n).trans_eq (by simp)
    exact hp.comp he.continuous.measurable
  convert hsum using 1
  funext f
  exact representation_sum (decodeRep f) φ

end CriticalFK.P12
