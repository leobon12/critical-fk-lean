import CriticalFK.P59BoundaryBasic
import Mathlib.Topology.DenseEmbedding

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint TopologicalSpace
open scoped ENNReal NNReal Classical
namespace CriticalFK.P59.Boundary
open S32

/-- A countable, measurable test for strict positivity of a continuous path
on a compact time interval. -/
def aliveCountable {U : Window} (b t₀ T : ℝ) [Nonempty (Icc t₀ T)]
    (h : Fld U) (x : ℝ) : Prop :=
  ∃ m : ℕ, ∀ j : ℕ,
    1 / ((m : ℝ) + 1) ≤ deficit b h x (denseSeq (Icc t₀ T) j)

lemma measurableSet_aliveCountable {U : Window} (b t₀ T : ℝ) [Nonempty (Icc t₀ T)] :
    MeasurableSet {p : Fld U × ℝ | aliveCountable b t₀ T p.1 p.2} := by
  simp only [aliveCountable, setOf_exists, setOf_forall]
  exact MeasurableSet.iUnion fun m => MeasurableSet.iInter fun j =>
    measurableSet_le measurable_const
      (measurable_const.sub (measurable_circle_fixed (U := U) (denseSeq (Icc t₀ T) j)))

lemma aliveCountable_iff {U : Window} {b t₀ T : ℝ} [Nonempty (Icc t₀ T)]
    {h : Fld U} {x : ℝ}
    (hc : ContinuousOn (fun s => circle h x s) (Icc t₀ T)) :
    aliveCountable b t₀ T h x ↔ aliveEvent b t₀ T h x := by
  have hd : ContinuousOn (fun s => deficit b h x s) (Icc t₀ T) :=
    (continuousOn_const.add (continuousOn_const.mul continuousOn_id)).sub hc
  constructor
  · rintro ⟨m, hm⟩ s hs
    have hbound : 1 / ((m : ℝ) + 1) ≤ deficit b h x s := by
      exact (denseRange_denseSeq (Icc t₀ T)).induction_on (⟨s, hs⟩ : Icc t₀ T)
        (p := fun u : Icc t₀ T => 1 / ((m : ℝ) + 1) ≤ deficit b h x u)
        (isClosed_le continuous_const hd.domRestrict) hm
    exact lt_of_lt_of_le (by positivity) hbound
  · intro hp
    have hne : (Icc t₀ T).Nonempty := by
      obtain ⟨s⟩ := ‹Nonempty (Icc t₀ T)›
      exact ⟨s, s.property⟩
    obtain ⟨s, hs, hmin⟩ := isCompact_Icc.exists_isMinOn hne hd
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (hp s hs)
    exact ⟨m, fun j => hm.le.trans (hmin (denseSeq (Icc t₀ T) j).property)⟩

lemma test_eq_zero_off {K : Set ℝ} {f : C(ℝ, ℝ)} (hf : NonnegTest K f)
    {x : ℝ} (hx : x ∉ K) : f x = 0 :=
  image_eq_zero_of_notMem_tsupport (fun h => hx (hf.1 h))

lemma continuousOn_time_section {c : ℝ × ℝ → ℝ} {K : Set ℝ} {x : ℝ}
    {t₀ T : ℝ} (hc : ContinuousOn c (K ×ˢ Ici t₀)) (hx : x ∈ K) :
    ContinuousOn (fun s => c (x, s)) (Icc t₀ T) := by
  have hm : ContinuousOn (fun s : ℝ => (x, s)) (Icc t₀ T) :=
    (continuous_const.prodMk continuous_id).continuousOn
  exact hc.comp hm (fun s hs => ⟨hx, hs.1⟩)

lemma killedMass_aemeasurable (hR : S31.A3_Regularity)
    {z : ℝ} {r : ℝ} {K : Set ℝ} {t₀ b T δ : ℝ}
    (ha : Admissible z r K t₀) (hT : t₀ ≤ T)
    (f : C(ℝ, ℝ)) (hf : NonnegTest K f) :
    AEMeasurable (mass f (fun h x => if aliveEvent b t₀ T h x then
      exponential (U := S01.diskWindow z r) (criticalExponent - δ) T h x else 0)) (S01.diskLaw z r) := by
  letI : Nonempty (Icc t₀ T) := ⟨⟨t₀, le_rfl, hT⟩⟩
  have hm := measurable_mass (U := S01.diskWindow z r) f
    (N := fun h x => if aliveCountable b t₀ T h x then exponential (criticalExponent - δ) T h x else 0)
    ((measurable_exponential (U := S01.diskWindow z r) (criticalExponent - δ) T).ite
      (measurableSet_aliveCountable b t₀ T) measurable_const)
  apply hm.aemeasurable.congr
  filter_upwards [line_continuous hR ha] with h hc
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    by_cases hx : x ∈ K
    · have hc' := continuousOn_time_section (T := T) hc hx
      simp only [aliveCountable_iff (U := S01.diskWindow z r) hc']
    · simp only [test_eq_zero_off hf hx, zero_mul]

lemma killedMass_nonneg {U : Window} {K : Set ℝ} {f : C(ℝ, ℝ)}
    (hf : NonnegTest K f) (b t₀ T δ : ℝ) (h : Fld U) :
    0 ≤ mass f (fun h x => if aliveEvent b t₀ T h x then
      exponential (criticalExponent - δ) T h x else 0) h := by
  apply integral_nonneg
  intro x
  dsimp only
  split_ifs
  · exact mul_nonneg (hf.2 x) (Real.exp_pos _).le
  · simp

lemma killedMass_le_addMass {U : Window} {K : Set ℝ} {f : C(ℝ, ℝ)}
    (hf : NonnegTest K f) (b t₀ T δ : ℝ) (h : Fld U)
    (hi : Integrable (fun x => f x * exponential (criticalExponent - δ) T h x)) :
    mass f (fun h x => if aliveEvent b t₀ T h x then
      exponential (criticalExponent - δ) T h x else 0) h ≤ addMass δ T f h := by
  apply integral_mono_of_nonneg _ hi
  · exact Filter.Eventually.of_forall fun x => by
      dsimp only
      split_ifs
      · exact le_rfl
      · simp only [mul_zero, S32.Kernel.exponential]
        exact mul_nonneg (hf.2 x) (Real.exp_pos _).le
  · exact Filter.Eventually.of_forall fun x => by
      dsimp only
      split_ifs
      · exact mul_nonneg (hf.2 x) (Real.exp_pos _).le
      · simp

end CriticalFK.P59.Boundary
