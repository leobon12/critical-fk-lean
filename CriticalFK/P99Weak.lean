import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-! P99: a countable family of bounded continuous functions decides weak convergence of finite
measures on a separable metrizable space. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal BoundedContinuousFunction

namespace CriticalFK.P99

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [HasOuterApproxClosed X]

/-- The closed set whose complement is a finite union of sets of the countable basis. -/
def testClosed (X : Type) [TopologicalSpace X] [SecondCountableTopology X]
    (s : Finset (countableBasis X)) : Set X := (⋃ b ∈ s, (b : Set X))ᶜ

omit [MeasurableSpace X] [BorelSpace X] [HasOuterApproxClosed X] in
theorem testClosed_closed (s : Finset (countableBasis X)) : IsClosed (testClosed X s) :=
  (isOpen_biUnion fun b _ => isOpen_of_mem_countableBasis b.2).isClosed_compl

/-- The index set of the family; `none` is the constant one. -/
abbrev TestIndex (X : Type) [TopologicalSpace X] [SecondCountableTopology X] : Type :=
  Option (Finset (countableBasis X) × ℕ)

instance : Countable (TestIndex X) := inferInstance

def testFamily : TestIndex X → X →ᵇ ℝ≥0
  | none => BoundedContinuousFunction.const X 1
  | some p => (testClosed_closed p.1).apprSeq p.2

omit [BorelSpace X] [HasOuterApproxClosed X] in
theorem measure_closed_eq {F : Set X} (hF : IsClosed F) (μ : Measure X) [IsFiniteMeasure μ]
    [OpensMeasurableSpace X] {c : ℝ≥0∞} (hc : μ F < c) :
    ∃ s : Finset (countableBasis X), F ⊆ testClosed X s ∧ μ (testClosed X s) < c := by
  classical
  let S : Set (countableBasis X) := {b | (b : Set X) ⊆ Fᶜ}
  have hU : Fᶜ = ⋃ b ∈ S, (b : Set X) := by
    refine Subset.antisymm (fun x hx => ?_) (iUnion₂_subset fun b hb => hb)
    obtain ⟨b, hb, hxb, hbF⟩ := (isBasis_countableBasis X).exists_subset_of_mem_open hx hF.isOpen_compl
    exact mem_iUnion₂.2 ⟨⟨b, hb⟩, hbF, hxb⟩
  have hdir : Directed (· ⊇ ·) fun s : Finset S => testClosed X (s.map ⟨Subtype.val, Subtype.val_injective⟩) := by
    intro s t
    refine ⟨s ∪ t, compl_subset_compl.2 (biUnion_subset_biUnion_left ?_),
      compl_subset_compl.2 (biUnion_subset_biUnion_left ?_)⟩ <;>
    · intro b hb
      simp only [Finset.mem_coe, Finset.mem_map, Finset.mem_union, Function.Embedding.coeFn_mk] at hb ⊢
      obtain ⟨a, ha, rfl⟩ := hb
      exact ⟨a, by simp [ha], rfl⟩
  have hF' : F = ⋂ s : Finset S, testClosed X (s.map ⟨Subtype.val, Subtype.val_injective⟩) := by
    rw [← compl_inj_iff, compl_iInter, hU]
    ext x
    simp only [testClosed, compl_compl, mem_iUnion, Finset.mem_map, Function.Embedding.coeFn_mk, exists_prop]
    constructor
    · rintro ⟨b, hb, hx⟩
      exact ⟨{⟨b, hb⟩}, b, ⟨⟨b, hb⟩, by simp, rfl⟩, hx⟩
    · rintro ⟨s, b, ⟨a, -, rfl⟩, hx⟩
      exact ⟨a, a.2, hx⟩
  have hm : μ F = ⨅ s : Finset S, μ (testClosed X (s.map ⟨Subtype.val, Subtype.val_injective⟩)) := by
    conv_lhs => rw [hF']
    exact hdir.measure_iInter (fun s => (testClosed_closed _).measurableSet.nullMeasurableSet)
      ⟨∅, measure_ne_top _ _⟩
  rw [hm, iInf_lt_iff] at hc
  obtain ⟨s, hs⟩ := hc
  exact ⟨_, by conv_lhs => rw [hF']
               exact iInter_subset _ s, hs⟩

/-- **The family decides weak convergence.** -/
theorem tendsto_of_testFamily {ι : Type} {L : Filter ι} [L.IsCountablyGenerated] {m : ι → FiniteMeasure X} {μ : FiniteMeasure X}
    (H : ∀ i : TestIndex X, Tendsto (fun n => ∫⁻ x, testFamily i x ∂(m n : Measure X)) L
      (𝓝 (∫⁻ x, testFamily i x ∂(μ : Measure X)))) : Tendsto m L (𝓝 μ) := by
  by_cases hL : L.NeBot
  swap
  · rw [not_neBot] at hL; rw [hL]; exact tendsto_bot
  have hmass : Tendsto (fun n => (m n).mass) L (𝓝 μ.mass) := by
    have h := H none
    simp only [testFamily, BoundedContinuousFunction.const_apply, ENNReal.coe_one, lintegral_one] at h
    rw [← ENNReal.tendsto_coe]
    simpa only [FiniteMeasure.ennreal_mass] using h
  by_cases h0 : μ = 0
  · rw [h0] at hmass ⊢
    rw [FiniteMeasure.zero_mass] at hmass
    exact FiniteMeasure.tendsto_zero_of_tendsto_zero_mass hmass
  have h0' : μ.mass ≠ 0 := μ.mass_nonzero_iff.2 h0
  have hX : Nonempty X := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact h0 (FiniteMeasure.eq_of_forall_apply_eq _ _ fun s _ => by rw [Set.eq_empty_of_isEmpty s]; simp)
  have hclosed : ∀ F : Set X, IsClosed F → limsup (fun n => (m n : Measure X) F) L ≤ (μ : Measure X) F := by
    intro F hF
    refine le_of_forall_gt fun c hc => ?_
    obtain ⟨s, h1, h2⟩ := measure_closed_eq hF (μ : Measure X) hc
    have h3 := HasOuterApproxClosed.tendsto_lintegral_apprSeq (testClosed_closed s) (μ : Measure X)
    obtain ⟨k, hk⟩ := (h3.eventually (gt_mem_nhds h2)).exists
    refine (limsup_le_limsup (Eventually.of_forall fun n => ?_)).trans_lt
      (lt_of_eq_of_lt (H (some (s, k))).limsup_eq hk)
    exact (measure_mono h1).trans (HasOuterApproxClosed.measure_le_lintegral (testClosed_closed s) _ k)
  refine FiniteMeasure.tendsto_of_tendsto_normalize_testAgainstNN_of_tendsto_mass ?_ hmass
  have hne : ∀ᶠ n in L, m n ≠ 0 := by
    filter_upwards [hmass.eventually_ne h0'] with n hn
    exact (m n).mass_nonzero_iff.1 hn
  refine tendsto_of_forall_isClosed_limsup_le' fun F hF => ?_
  have e : ∀ ν : FiniteMeasure X, ν ≠ 0 → (ν.normalize : Measure X) F = (ν.mass : ℝ≥0∞)⁻¹ * (ν : Measure X) F := fun ν hν => by
    rw [ν.toMeasure_normalize_eq_of_nonzero hν, ← ENNReal.coe_inv (ν.mass_nonzero_iff.2 hν)]
    rfl
  have h1 : Tendsto (fun n => ((m n).mass : ℝ≥0∞)⁻¹) L (𝓝 (μ.mass : ℝ≥0∞)⁻¹) :=
    (continuous_inv.tendsto _).comp (ENNReal.tendsto_coe.2 hmass)
  rw [limsup_congr (hne.mono fun n hn => e _ hn), e _ h0]
  have h2 : limsup (fun n => ((m n).mass : ℝ≥0∞)⁻¹) L = (μ.mass : ℝ≥0∞)⁻¹ := h1.limsup_eq
  refine (ENNReal.limsup_mul_le' (u := fun n => ((m n).mass : ℝ≥0∞)⁻¹) (v := fun n => (m n : Measure X) F)
    (Or.inl ?_) (Or.inl ?_)).trans ?_
  · rw [h2]; exact ENNReal.inv_ne_zero.2 ENNReal.coe_ne_top
  · rw [h2]; exact ENNReal.inv_ne_top.2 (ENNReal.coe_ne_zero.2 h0')
  · rw [h2]; exact mul_le_mul_right (hclosed F hF) _

end CriticalFK.P99
