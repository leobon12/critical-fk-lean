import CriticalFK.P464Value
import CriticalFK.S44StatementsField

/-! P464, part 4: the past of a stopping time, up to null sets. `Nul P m` is the sigma-algebra of the sets which differ from a set of `m` by a
null set; `Pst` is the past of `S07.signedStopPast`, on the space of fields. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P464
open S05 S44
open S07 (geometricMarks SignedRecord signedPast signedStopPast)

section Null
variable {Ω : Type} {m m' m0 : MeasurableSpace Ω} {P : Measure Ω}

/-- The sets which agree almost surely with a set of `m`. -/
abbrev Nul (P : Measure Ω) (m : MeasurableSpace Ω) : MeasurableSpace Ω := eventuallyMeasurableSpace m (ae P)

theorem nul_iff {A : Set Ω} : MeasurableSet[Nul P m] A ↔ ∃ B, MeasurableSet[m] B ∧ A =ᵐ[P] B := Iff.rfl

theorem le_nul : m ≤ Nul P m := le_eventuallyMeasurableSpace

theorem nul_congr {A B : Set Ω} (h : MeasurableSet[Nul P m] A) (e : B =ᵐ[P] A) : MeasurableSet[Nul P m] B := by
  obtain ⟨C, hC, h1⟩ := h
  exact ⟨C, hC, e.trans h1⟩

theorem nul_fun {β : Type*} [MeasurableSpace β] {f f' : Ω → β} (hf : Measurable[Nul P m] f) (e : f' =ᵐ[P] f) :
    Measurable[Nul P m] f' := fun S hS => by
  refine nul_congr (hf hS) ?_
  filter_upwards [e] with ω h
  show (f' ω ∈ S) = (f ω ∈ S)
  rw [h]

theorem nul_le (h : m ≤ Nul P m') : Nul P m ≤ Nul P m' := by
  rintro A ⟨B, hB, e⟩
  exact nul_congr (h _ hB) e

/-- Limits of real functions. -/
theorem nul_lim {f : ℕ → Ω → ℝ} {f' : Ω → ℝ} (hf : ∀ n, Measurable[Nul P m] (f n))
    (h : ∀ᵐ ω ∂P, Tendsto (fun n => f n ω) atTop (𝓝 (f' ω))) : Measurable[Nul P m] f' := by
  have h1 : Measurable[Nul P m] fun ω => limUnder atTop fun n => f n ω := by
    let := Nul P m
    exact measurable_limUnder hf
  refine nul_fun h1 ?_
  filter_upwards [h] with ω hω using hω.limUnder_eq.symm
end Null

/-- The first dyadic time after `r`. -/
def up (n : ℕ) (r : ℝ≥0) : ℝ≥0 := ((⌊r * 2 ^ n⌋₊ : ℝ≥0) + 1) / 2 ^ n

theorem lt_up (n : ℕ) (r : ℝ≥0) : r < up n r := by
  unfold up
  rw [lt_div_iff₀ (by positivity)]
  exact Nat.lt_floor_add_one _

theorem up_le (n : ℕ) (r : ℝ≥0) : up n r ≤ r + 1 / 2 ^ n := by
  unfold up
  rw [add_div]
  gcongr
  rw [div_le_iff₀ (by positivity)]
  exact Nat.floor_le zero_le

theorem up_tendsto (r : ℝ≥0) : Tendsto (fun n => up n r) atTop (𝓝[≥] r) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => (lt_up n r).le⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h := fun n : ℕ => r + 1 / 2 ^ n) ?_
    (fun n => (lt_up n r).le) fun n => up_le n r
  have h : Tendsto (fun n : ℕ => (1 / 2 : ℝ≥0) ^ n) atTop (𝓝 0) := by
    refine NNReal.tendsto_coe.1 ?_
    push_cast
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have := h.const_add r
  simpa [add_zero, div_pow] using this

theorem measurable_up (n : ℕ) : Measurable (up n) := by
  unfold up
  exact ((measurable_from_nat.comp (Nat.measurable_floor.comp (measurable_id.mul_const _))).add_const 1).div_const _

theorem up_range (n : ℕ) : (range (up n)).Countable :=
  (countable_range fun k : ℕ => ((k : ℝ≥0) + 1) / 2 ^ n).mono (by rintro _ ⟨r, rfl⟩; exact ⟨_, rfl⟩)

/-- A family of measurable maps at a measurable time with countably many values. -/
theorem meas_at {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β] {X : ℝ≥0 → Ω → β} {S : Ω → ℝ≥0}
    (hX : ∀ t, Measurable (X t)) (hS : Measurable S) (hc : (range S).Countable) : Measurable fun ω => X (S ω) ω := by
  intro A hA
  have e : (fun ω => X (S ω) ω) ⁻¹' A = ⋃ r ∈ range S, S ⁻¹' {r} ∩ X r ⁻¹' A := by
    ext ω
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff, exists_prop]
    exact ⟨fun h => ⟨_, ⟨ω, rfl⟩, rfl, h⟩, by rintro ⟨r, -, rfl, h⟩; exact h⟩
  rw [e]
  exact MeasurableSet.biUnion hc fun r _ => (hS (measurableSet_singleton r)).inter (hX r hA)

end CriticalFK.P464
