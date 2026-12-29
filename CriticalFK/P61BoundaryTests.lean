import CriticalFK.P61BoundaryBasic

noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P61.Boundary
open S32

def TestIn (U : Set ℝ) (f : C(ℝ, ℝ)) : Prop := HasCompactSupport f ∧ tsupport f ⊆ U

def positive (f : C(ℝ, ℝ)) : C(ℝ, ℝ) := f ⊔ 0
def negative (f : C(ℝ, ℝ)) : C(ℝ, ℝ) := (-f) ⊔ 0

theorem positive_nonneg (f : C(ℝ, ℝ)) (x : ℝ) : 0 ≤ positive f x := le_max_right _ _
theorem negative_nonneg (f : C(ℝ, ℝ)) (x : ℝ) : 0 ≤ negative f x := le_max_right _ _

theorem positive_sub_negative (f : C(ℝ, ℝ)) (x : ℝ) :
    positive f x - negative f x = f x := by
  change max (f x) 0 - max (-f x) 0 = f x
  by_cases h : 0 ≤ f x
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring
  · have hn : f x ≤ 0 := le_of_not_ge h
    rw [max_eq_right hn, max_eq_left (neg_nonneg.mpr hn)]; ring

theorem positive_tsupport (f : C(ℝ, ℝ)) : tsupport (positive f) ⊆ tsupport f := by
  apply closure_mono
  intro x hx
  contrapose! hx
  simp only [Function.mem_support, not_not] at hx ⊢
  change max (f x) 0 = 0
  rw [hx, max_self]

theorem negative_tsupport (f : C(ℝ, ℝ)) : tsupport (negative f) ⊆ tsupport f := by
  apply closure_mono
  intro x hx
  contrapose! hx
  simp only [Function.mem_support, not_not] at hx ⊢
  change max (-f x) 0 = 0
  rw [hx, neg_zero, max_self]

theorem positive_test {U : Set ℝ} {f : C(ℝ, ℝ)} (hf : TestIn U f) :
    TestIn U (positive f) :=
  ⟨hf.1.of_isClosed_subset (isClosed_tsupport _) (positive_tsupport f),
    (positive_tsupport f).trans hf.2⟩

theorem negative_test {U : Set ℝ} {f : C(ℝ, ℝ)} (hf : TestIn U f) :
    TestIn U (negative f) :=
  ⟨hf.1.of_isClosed_subset (isClosed_tsupport _) (negative_tsupport f),
    (negative_tsupport f).trans hf.2⟩

theorem integrable_test {U : Set ℝ} {μ : Measure ℝ} (hμ : S04.LocalFiniteOn U μ)
    {f : C(ℝ, ℝ)} (hf : TestIn U f) : Integrable f μ :=
  MoT.S03A2.integrable_cc f.continuous hf.1 (Subset.refl _) (hμ.2 _ hf.1 hf.2)

theorem integral_test_sub {U : Set ℝ} {μ : Measure ℝ} (hμ : S04.LocalFiniteOn U μ)
    {f : C(ℝ, ℝ)} (hf : TestIn U f) :
    (∫ x, f x ∂μ) = (∫ x, positive f x ∂μ) - ∫ x, negative f x ∂μ := by
  rw [← integral_sub (integrable_test hμ (positive_test hf))
    (integrable_test hμ (negative_test hf))]
  exact integral_congr_ae (ae_of_all _ fun x => (positive_sub_negative f x).symm)


end CriticalFK.P61.Boundary
