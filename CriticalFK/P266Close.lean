import CriticalFK.P266Disc
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! P266: the closed disc with the points z, conj z of its boundary identified is the sphere:
z ↦ z + 1/z. -/
noncomputable section
open Set Topology Metric Filter
namespace CriticalFK.P266

def jouk (z : ℂ) : OnePoint ℂ := if z = 0 then OnePoint.infty else ((z + z⁻¹ : ℂ) : OnePoint ℂ)

theorem jouk_continuous : Continuous jouk := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z = 0
  · subst hz
    have h0 : jouk 0 = OnePoint.infty := ite_eq_left rfl
    rw [continuousAt_iff_punctured_nhds, h0]
    have h1 : Tendsto (fun z : ℂ => ((z + z⁻¹ : ℂ) : OnePoint ℂ)) (𝓝[≠] 0) (𝓝 OnePoint.infty) := by
      have h2 : Tendsto (fun z : ℂ => z + z⁻¹) (𝓝[≠] 0) (cocompact ℂ) := by
        rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
        have h3 : Tendsto (fun z : ℂ => ‖z⁻¹‖) (𝓝[≠] 0) atTop :=
          tendsto_norm_cobounded_atTop.comp Filter.tendsto_inv₀_nhdsNE_zero
        have h4 : Tendsto (fun z : ℂ => -‖z‖) (𝓝[≠] 0) (𝓝 0) := by
          have : Tendsto (fun z : ℂ => -‖z‖) (𝓝 0) (𝓝 (-‖(0 : ℂ)‖)) := (continuous_norm.neg).tendsto 0
          rw [norm_zero, neg_zero] at this
          exact this.mono_left nhdsWithin_le_nhds
        refine tendsto_atTop_mono (fun z => ?_) (h3.atTop_add h4)
        have := norm_sub_le (z + z⁻¹) z
        rw [add_sub_cancel_left] at this
        linarith
      exact (coclosedCompact_eq_cocompact (X := ℂ) ▸ OnePoint.tendsto_coe_infty :
        Tendsto ((↑) : ℂ → OnePoint ℂ) (cocompact ℂ) (𝓝 OnePoint.infty)).comp h2
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact (ite_eq_right hw).symm
  · have h1 : ContinuousAt (fun z : ℂ => ((z + z⁻¹ : ℂ) : OnePoint ℂ)) z :=
      OnePoint.continuous_coe.continuousAt.comp (continuousAt_id.add (continuousAt_inv₀ hz))
    refine h1.congr ?_
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw
    exact (ite_eq_right hw).symm

theorem jouk_eq {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) (h : jouk z = jouk w) :
    z = w ∨ (‖z‖ = 1 ∧ w = z⁻¹) := by
  unfold jouk at h
  split_ifs at h with h1 h2 h2
  · exact Or.inl (h1.trans h2.symm)
  · exact (OnePoint.infty_ne_coe _ h).elim
  · exact (OnePoint.coe_ne_infty _ h).elim
  · have h3 : z + z⁻¹ = w + w⁻¹ := OnePoint.coe_injective h
    have h4 : (z - w) * (z * w - 1) = 0 := by
      field_simp at h3
      linear_combination h3
    rcases mul_eq_zero.mp h4 with h5 | h5
    · exact Or.inl (sub_eq_zero.mp h5)
    · right
      have h6 : z * w = 1 := sub_eq_zero.mp h5
      have h7 : ‖z‖ * ‖w‖ = 1 := by rw [← norm_mul, h6, norm_one]
      refine ⟨?_, eq_inv_of_mul_eq_one_right h6⟩
      nlinarith [norm_nonneg z, norm_nonneg w]

theorem jouk_inv {z : ℂ} : jouk z⁻¹ = jouk z := by
  unfold jouk
  by_cases h : z = 0
  · simp [h]
  · rw [ite_eq_right h, ite_eq_right (inv_ne_zero h), inv_inv, add_comm]

theorem jouk_surjective (p : OnePoint ℂ) : ∃ z : ℂ, ‖z‖ ≤ 1 ∧ jouk z = p := by
  induction p using OnePoint.rec with
  | infty => exact ⟨0, by simp, ite_eq_left rfl⟩
  | coe a =>
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (a ^ 2 - 4) (n := 2) (by norm_num)
    have hmul : ((a + s) / 2) * ((a - s) / 2) = 1 := by linear_combination -hs / 4
    have key : ∀ z w : ℂ, z * w = 1 → z + w = a → ‖z‖ ≤ 1 → ∃ z : ℂ, ‖z‖ ≤ 1 ∧ jouk z = (a : OnePoint ℂ) := by
      intro z w h1 h2 h3
      have hz : z ≠ 0 := left_ne_zero_of_mul_eq_one h1
      refine ⟨z, h3, (ite_eq_right hz).trans ?_⟩
      rw [← eq_inv_of_mul_eq_one_right h1, h2]
    by_cases h : ‖(a + s) / 2‖ ≤ 1
    · exact key _ _ hmul (by ring) h
    · refine key _ _ ((mul_comm _ _).trans hmul) (by ring) ?_
      have h7 : ‖(a + s) / 2‖ * ‖(a - s) / 2‖ = 1 := by rw [← norm_mul, hmul, norm_one]
      push Not at h
      nlinarith [norm_nonneg ((a - s) / 2)]

/-- The 2-gon with its two sides glued is the sphere. -/
def closing (z : Dsk) : OnePoint ℂ := jouk z

theorem closing_continuous : Continuous closing := jouk_continuous.comp continuous_subtype_val

theorem closing_surjective : Function.Surjective closing := fun p => by
  obtain ⟨z, hz, h⟩ := jouk_surjective p
  exact ⟨⟨z, mem_closedBall_zero_iff.mpr hz⟩, h⟩

theorem ex_neg (x : ℝ) : ex (-x) = (ex x)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← ex_add, neg_add_cancel, ex_zero])

theorem closing_bd (x : ℝ) : closing (bd (-x)) = closing (bd x) := by
  change jouk (ex (-x)) = jouk (ex x)
  rw [ex_neg, jouk_inv]

theorem closing_eq {z w : Dsk} (h : closing z = closing w) : z = w ∨ ∃ x : ℝ, z = bd x ∧ w = bd (-x) := by
  rcases jouk_eq (mem_closedBall_zero_iff.mp z.2) (mem_closedBall_zero_iff.mp w.2) h with h | ⟨h1, h2⟩
  · exact Or.inl (Subtype.ext h)
  · obtain ⟨x, -, hx⟩ := exists_ex h1
    exact Or.inr ⟨x, Subtype.ext hx.symm, Subtype.ext (by rw [h2, ← hx, ← ex_neg]; rfl)⟩

end CriticalFK.P266
