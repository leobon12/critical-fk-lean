import CriticalFK.P61BoundaryBasic
import CriticalFK.P58BoundaryBasic
import CriticalFK.S31StatementsCircles
import IGBlueprint.Lib.N76_1ScalarReadings
import Mathlib.Topology.DenseEmbedding
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P61.Boundary
open S32

lemma measurable_circle_pair {U : Window} (T : ℝ) :
    Measurable (fun p : Fld U × ℝ => circle p.1 p.2 T) :=
  P58.Boundary.measurable_circle_fixed_time U T

lemma measurable_deficit_pair {U : Window} (b T : ℝ) :
    Measurable (fun p : Fld U × ℝ => deficit b p.1 p.2 T) :=
  measurable_const.sub (measurable_circle_pair T)

lemma weighted_zero_bound {U : Window} (b T : ℝ) (h : Fld U) (x : ℝ)
    (hR : 0 ≤ deficit b h x T) :
    0 ≤ exponential criticalExponent T h x * weight 0 (deficit b h x T) ∧
    exponential criticalExponent T h x * weight 0 (deficit b h x T) ≤
      2 * Real.exp (T + criticalExponent * b) := by
  let R := deficit b h x T
  have he : exponential criticalExponent T h x = Real.exp (T + criticalExponent * b) * Real.exp (-(criticalExponent * R)) := by
    unfold exponential Kernel.exponential
    rw [← Real.exp_add]
    congr 1
    dsimp [R, deficit, Kernel.deficit]
    nlinarith [congrArg (fun v : ℝ => v * T) criticalExponent_sq]
  have hRexp : R ≤ Real.exp (criticalExponent * R) :=
    (by nlinarith [show (1 : ℝ) < criticalExponent by nlinarith [criticalExponent_sq, criticalExponent_pos]] : R ≤ criticalExponent * R + 1).trans (Real.add_one_le_exp (criticalExponent * R))
  have hsmall : R * Real.exp (-(criticalExponent * R)) ≤ 1 := by
    calc
      _ ≤ Real.exp (criticalExponent * R) * Real.exp (-(criticalExponent * R)) :=
        mul_le_mul_of_nonneg_right hRexp (Real.exp_nonneg _)
      _ = 1 := by rw [← Real.exp_add]; simp
  rw [he]
  simp only [S31.weight, ite_true]
  change 0 ≤ Real.exp (T + criticalExponent * b) * Real.exp (-(criticalExponent * R)) * (2 * R) ∧
    Real.exp (T + criticalExponent * b) * Real.exp (-(criticalExponent * R)) * (2 * R) ≤
      2 * Real.exp (T + criticalExponent * b)
  have hR0 : 0 ≤ R := hR
  constructor
  · positivity
  · nlinarith [Real.exp_pos (T + criticalExponent * b),
      mul_le_mul_of_nonneg_left hsmall (by positivity : 0 ≤ 2 * Real.exp (T + criticalExponent * b))]

/-- A jointly measurable version retaining the terminal barrier even on exceptional fields. -/
lemma exists_good_version (hreg : S31.A3_Regularity)
    {z : ℝ} {r : ℝ} {K : Set ℝ} {t₀ b n T : ℝ}
    (hA : Admissible z r K t₀) (hn : t₀ ≤ n) (hT : n ≤ T) :
    ∃ N : Fld (S01.diskWindow z r) → ℝ → ℝ,
      Measurable (Function.uncurry N) ∧
      (∀ᵐ h ∂S01.diskLaw z r, ∀ x ∈ K, N h x = goodDensity b n 0 T h x) ∧
      ∀ h x, 0 ≤ N h x ∧ N h x ≤ 2 * Real.exp (T + criticalExponent * b) := by
  letI : Nonempty (Icc n T) := ⟨⟨n, le_rfl, hT⟩⟩
  let u := TopologicalSpace.denseSeq (Icc n T)
  let E : Fld (S01.diskWindow z r) × ℝ → Prop := fun p =>
    barrier T ≤ deficit b p.1 p.2 T ∧
      ∀ i : ℕ, barrier (u i) ≤ deficit b p.1 p.2 (u i)
  have hEm : MeasurableSet {p | E p} := by
    apply (measurableSet_le measurable_const (measurable_deficit_pair b T)).inter
    change MeasurableSet {p : Fld (S01.diskWindow z r) × ℝ |
      ∀ i : ℕ, barrier (u i) ≤ deficit b p.1 p.2 (u i)}
    simp only [setOf_forall]
    exact MeasurableSet.iInter fun i =>
      measurableSet_le measurable_const (measurable_deficit_pair b (u i))
  let N : Fld (S01.diskWindow z r) → ℝ → ℝ := fun h x =>
    if E (h, x) then exponential criticalExponent T h x * weight 0 (deficit b h x T) else 0
  refine ⟨N, ?_, ?_, ?_⟩
  · have hm : Measurable (fun p : Fld (S01.diskWindow z r) × ℝ =>
        exponential criticalExponent T p.1 p.2 * weight 0 (deficit b p.1 p.2 T)) := by
      simp only [exponential, Kernel.exponential, S31.weight, ite_true]
      exact ((measurable_const.mul (measurable_circle_pair T)).sub measurable_const).exp.mul
        (measurable_const.mul (measurable_deficit_pair b T))
    exact hm.ite hEm measurable_const
  · filter_upwards [(hreg z r hA.1).2 _ t₀ (admissible_real_image hA)] with h hh
    intro x hx
    have hc : Continuous (fun s : Icc n T => circle h x s) := by
      apply hh.comp_continuous (continuous_const.prodMk continuous_subtype_val)
      intro s
      exact ⟨⟨x, hx, rfl⟩, hn.trans s.property.1⟩
    have hd : Continuous (fun s : Icc n T => deficit b h x s) := by
      exact (continuous_const.add (continuous_const.mul continuous_subtype_val)).sub hc
    have hb : Continuous (fun s : Icc n T => barrier (s : ℝ)) :=
      (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 8)).comp continuous_subtype_val
    have he : E (h, x) ↔ goodEvent b n T h x := by
      constructor
      · intro hE s hs
        exact (TopologicalSpace.denseRange_denseSeq (Icc n T)).induction_on
          (p := fun s : Icc n T => barrier (s : ℝ) ≤ deficit b h x s)
          ⟨s, hs⟩ (isClosed_le hb hd) hE.2
      · intro hE
        exact ⟨hE T ⟨hT, le_rfl⟩, fun i => hE (u i) (u i).property⟩
    simp only [N, goodDensity, Kernel.goodDensity, sub_zero, he]
  · intro h x
    dsimp [N]
    split_ifs with hE
    · exact weighted_zero_bound b T h x
        ((Real.rpow_nonneg (by linarith [hA.2.2.2.1] : 0 ≤ T) _).trans hE.1)
    · exact ⟨le_rfl, by positivity⟩

end CriticalFK.P61.Boundary
