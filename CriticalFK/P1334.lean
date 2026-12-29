import CriticalFK.P1630Plan
import CriticalFK.P881Plan

/-! P1334: `P881.Gap1` is the case of random size of `P1630.Gap1`: the same relation, written with
coefficient vectors in place of linear forms. -/
noncomputable section
open Set MeasureTheory Filter CriticalFK.F07
open scoped Classical BigOperators
namespace CriticalFK.P1334
open I01

/-- The linear form with given coefficients. -/
def form {N : ℕ} (α : IntVec N) : IntVec N →ₗ[ℤ] ℤ := ∑ i, α i • LinearMap.proj i

theorem form_apply {N : ℕ} (α y : IntVec N) : form α y = ∑ i, α i * y i := by
  simp [form, LinearMap.sum_apply]

theorem form_ne {N : ℕ} {α : IntVec N} (h : α ≠ 0) : form α ≠ 0 := by
  refine fun h0 => h (funext fun i => ?_)
  have := congrArg (fun f : IntVec N →ₗ[ℤ] ℤ => f (Pi.single i 1)) h0
  simpa [form_apply, Pi.single_apply] using this

/-- `P1630.Gap1` gives `P881.Gap1`. -/
theorem Gap1_of_affine (h : CriticalFK.P1630.Gap1) : CriticalFK.P881.Gap1 := by
  intro Ω _ p hp c hc bound
  filter_upwards [h Ω p (.inl hp) c hc bound] with z hz hs α γ κ hα hall
  obtain ⟨j, h1, h2⟩ := ((hz hs (form α) (form γ) κ (form_ne hα)).and hall).exists
  exact h1 (by simpa only [form_apply] using h2)

end CriticalFK.P1334
#print axioms CriticalFK.P1334.Gap1_of_affine
