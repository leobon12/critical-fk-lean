import CriticalFK.S44Defs

/-! P462, 7: three general facts on measurability. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal Classical
namespace CriticalFK.P462

variable {Ω : Type} [MeasurableSpace Ω]

/-- A zero of a continuous function before the time `t` is an event. -/
theorem meas_zero {X : Ω → ℝ≥0 → ℝ} (hc : ∀ ω, Continuous (X ω)) (h0 : ∀ ω u, 0 ≤ X ω u)
    (hm : ∀ u, Measurable fun ω => X ω u) (t : ℝ≥0) : MeasurableSet {ω | ∃ u ≤ t, X ω u = 0} := by
  let d := TopologicalSpace.denseSeq ℝ≥0
  have e : {ω | ∃ u ≤ t, X ω u = 0} = ⋂ k : ℕ, ⋃ i : ℕ, {ω | X ω (min (d i) t) < 1 / ((k : ℝ) + 1)} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion]
    constructor
    · rintro ⟨u, hu, e⟩ k
      have hO : IsOpen {v | X ω (min v t) < 1 / ((k : ℝ) + 1)} :=
        isOpen_lt ((hc ω).comp (continuous_id.min continuous_const)) continuous_const
      have hu' : u ∈ {v | X ω (min v t) < 1 / ((k : ℝ) + 1)} := by
        show X ω (min u t) < _
        rw [min_eq_left hu, e]; positivity
      obtain ⟨v, hv, i, rfl⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).inter_open_nonempty _ hO ⟨u, hu'⟩
      exact ⟨i, hv⟩
    · intro H
      obtain ⟨u, hu, hmin⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_isMinOn ⟨0, le_rfl, bot_le⟩
        (hc ω).continuousOn
      refine ⟨u, hu.2, le_antisymm ?_ (h0 ω u)⟩
      refine le_of_forall_pos_lt_add fun ε hε => ?_
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      obtain ⟨i, hi⟩ := H k
      have := isMinOn_iff.1 hmin (min (d i) t) ⟨bot_le, min_le_right _ _⟩
      linarith
  rw [e]
  exact MeasurableSet.iInter fun k => MeasurableSet.iUnion fun i => measurableSet_lt (hm _) measurable_const

/-- A map given by countably many cases. -/
theorem meas_cases {β : Type*} [MeasurableSpace β] {f g : Ω → β} {E : ℕ → Set Ω} {F : ℕ → Ω → β}
    (hE : ∀ n, MeasurableSet (E n)) (hF : ∀ n, Measurable (F n)) (hg : Measurable g)
    (h1 : ∀ n, ∀ ω ∈ E n, f ω = F n ω) (h2 : ∀ ω, (∀ n, ω ∉ E n) → f ω = g ω) : Measurable f := by
  intro B hB
  have e : f ⁻¹' B = (⋃ n, E n ∩ F n ⁻¹' B) ∪ ((⋃ n, E n)ᶜ ∩ g ⁻¹' B) := by
    ext ω
    simp only [mem_union, mem_iUnion, mem_inter_iff, mem_compl_iff, mem_preimage, not_exists]
    by_cases H : ∃ n, ω ∈ E n
    · obtain ⟨n, hn⟩ := H
      constructor
      · intro k; exact Or.inl ⟨n, hn, h1 n ω hn ▸ k⟩
      · rintro (⟨m, hm, k⟩ | ⟨k, -⟩)
        · rw [h1 m ω hm]; exact k
        · exact absurd hn (k n)
    · push Not at H
      constructor
      · intro k; exact Or.inr ⟨H, h2 ω H ▸ k⟩
      · rintro (⟨m, hm, k⟩ | ⟨-, k⟩)
        · exact absurd hm (H m)
        · rw [h2 ω H]; exact k
  rw [e]
  exact (MeasurableSet.iUnion fun n => (hE n).inter (hF n hB)).union ((MeasurableSet.iUnion hE).compl.inter (hg hB))

/-- A continuous process at a random time. -/
theorem meas_at {ι β : Type*} [TopologicalSpace ι] [TopologicalSpace.MetrizableSpace ι] [MeasurableSpace ι]
    [SecondCountableTopology ι] [OpensMeasurableSpace ι] [TopologicalSpace β] [TopologicalSpace.PseudoMetrizableSpace β]
    [MeasurableSpace β] [BorelSpace β] {X : Ω → ι → β} (hc : ∀ ω, Continuous (X ω)) (hm : ∀ u, Measurable fun ω => X ω u)
    {τ : Ω → ι} (hτ : Measurable τ) : Measurable fun ω => X ω (τ ω) := by
  have h := measurable_uncurry_of_continuous_of_measurable (u := fun (u : ι) (ω : Ω) => X ω u) hc hm
  exact h.comp (hτ.prodMk measurable_id)

end CriticalFK.P462
