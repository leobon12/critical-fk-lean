import CriticalFK.S41StatementsBeads
import MoT.Pf.S02_C2iii

/-! P284: two general facts. (1) Finite measures on a countable power of `[0,1]` are determined by the mixed moments. (2) A Borel function on a
standard Borel space which is constant on the fibres of a Borel map `Y` (on a Borel set of full measure) is integrated through the law of `Y`
(Blackwell; Lusin separation). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal unitInterval

namespace CriticalFK.P284

/-- **Mixed moments** determine a finite measure on `[0,1]^ι`. -/
theorem cube_ext {ι : Type} [Countable ι] {μ ν : Measure (ι → I)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ l : List ι, ∫ x, (l.map fun i => (x i : ℝ)).prod ∂μ = ∫ x, (l.map fun i => (x i : ℝ)).prod ∂ν) : μ = ν := by
  let c : ι → C(ι → I, ℝ) := fun i => ⟨fun x => (x i : ℝ), by fun_prop⟩
  refine MoT.Pf.S02_C2iii.ext_of_monomials (range c) (fun x y hxy => ?_) μ ν fun g hg => ?_
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hxy
    exact ⟨c i, ⟨i, rfl⟩, fun e => hi (Subtype.ext e)⟩
  · have : ∃ l : List ι, ∀ x, g x = (l.map fun i => (x i : ℝ)).prod := by
      induction hg using Submonoid.closure_induction with
      | mem g hg => obtain ⟨i, rfl⟩ := hg; exact ⟨[i], fun x => by simp [c]⟩
      | one => exact ⟨[], fun x => by simp⟩
      | mul a b _ _ iha ihb =>
        obtain ⟨l, hl⟩ := iha
        obtain ⟨l', hl'⟩ := ihb
        exact ⟨l ++ l', fun x => by simp [hl, hl']⟩
    obtain ⟨l, hl⟩ := this
    simp only [hl]
    exact h l

/-- **Integration through a Borel map which separates the values.** -/
theorem lintegral_eq_of_factor {Ω Z : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Z] [StandardBorelSpace Z]
    {μ ν : Measure Ω} {A : Set Ω} (hA : MeasurableSet A) (hμ : ∀ᵐ x ∂μ, x ∈ A) (hν : ∀ᵐ x ∂ν, x ∈ A) {Y : Ω → Z} (hY : Measurable Y)
    (law : μ.map Y = ν.map Y) {Φ : Ω → ℝ≥0∞} (hΦ : Measurable Φ) (hf : ∀ x ∈ A, ∀ y ∈ A, Y x = Y y → Φ x = Φ y) :
    ∫⁻ x, Φ x ∂μ = ∫⁻ x, Φ x ∂ν := by
  have : StandardBorelSpace A := hA.standardBorel
  let f : A → Z := fun x => Y x
  have mf : Measurable f := hY.comp measurable_subtype_coe
  have mg : Measurable[MeasurableSpace.comap f inferInstance] fun x : A => Φ x := by
    intro B hB
    let S : Set Z := f '' ((fun x : A => Φ x) ⁻¹' B)
    have e : f ⁻¹' S = (fun x : A => Φ x) ⁻¹' B := by
      ext x
      refine ⟨?_, fun hx => ⟨x, hx, rfl⟩⟩
      rintro ⟨y, hy, hxy⟩
      show Φ x ∈ B
      rw [← hf y y.2 x x.2 hxy]; exact hy
    have h1 : MeasurableSet (f ⁻¹' S) := by rw [e]; exact (hΦ.comp measurable_subtype_coe) hB
    obtain ⟨t, ht, h2⟩ := (mf.measurableSet_preimage_iff_preimage_val).1 h1
    refine ⟨t, ht, ?_⟩
    rw [← e]
    ext x
    have := Set.ext_iff.1 h2 ⟨f x, x, rfl⟩
    exact this
  obtain ⟨h, mh, hh⟩ := mg.exists_eq_measurable_comp
  have key : ∀ ρ : Measure Ω, (∀ᵐ x ∂ρ, x ∈ A) → ∫⁻ x, Φ x ∂ρ = ∫⁻ z, h z ∂ρ.map Y := fun ρ hρ => by
    rw [lintegral_map mh hY]
    exact lintegral_congr_ae (hρ.mono fun x hx => congrFun hh ⟨x, hx⟩)
  rw [key μ hμ, key ν hν, law]

end CriticalFK.P284
