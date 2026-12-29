import CriticalFK.P539Clauses
import CriticalFK.P192Standard
import CriticalFK.I01StatementsOrdinaryWitness

/-! P539: one common sequence of maps gives an ordinary extraction on a standard Borel space, with its unit transport. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P539
open I01 S09 ST3

local instance : PolishSpace ST3.Loop := ST3.loop_polish
local instance : PolishSpace ST3.LoopCollection := ST3.collection_polish

instance palmSample_standard : StandardBorelSpace PalmSample := P192.sigma_standard

instance reading_standard : StandardBorelSpace Reading := by
  let : MetricSpace ST2.SphereProbability := TopologicalSpace.metrizableSpaceMetric _
  have : PolishSpace ST2.SphereProbability := by infer_instance
  infer_instance

variable {L : ST2.State × Loop → ℝ} {ρ : ST2.SphereProbability → ST2.State}

/-- What the construction gives, in the words of the ordinary model. -/
theorem redraw {j : ℕ → ℕ} {T : ℕ → ℝ} {Ω₀ : Type} [MeasurableSpace Ω₀] [StandardBorelSpace Ω₀] (hL : Measurable L)
    (c : Common j T Ω₀) (hj : StrictMono j) (hf : ∀ᵐ z ∂sphereMarkedLaw, z.2.2 = false → Facts L ρ z)
    (hA : c.law c.A ≠ 0) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (x : OrdinaryData Ω) (τ : ℤ → Ω ≃ᵐ Ω) (s : ℕ → ℕ),
      StrictMono s ∧ x.index = j ∘ s ∧ x.unit = T ∘ s ∧ IsProbabilityMeasure x.law ∧ Measurable x.limit ∧
      Measurable x.height ∧ x.law.map (fun ω => (x.limit ω,x.height ω)) ≪ ordinaryContinuumClass ∧
      ordinaryContinuumClass ≪ x.law.map (fun ω => (x.limit ω,x.height ω)) ∧
      (∀ i n, Measurable (x.finite i n) ∧ x.law.map (x.finite i n) = ordinaryLaw (per j i (s n))) ∧
      (∀ i, x.law.map (τ i) ≪ x.law ∧ x.law ≪ x.law.map (τ i)) ∧
      (∀ i ω, x.limit (τ i ω) = x.limit ω ∧ x.height (τ i ω) = x.height ω + -((i : ℝ) * Real.log 2)) ∧
      (∀ᵐ ω ∂x.law, ∀ i, ∀ᶠ n in atTop, x.finite 0 n (τ i ω) = x.finite i n ω) ∧
      (∀ᵐ ω ∂x.law, Facts L ρ (x.limit ω)) ∧
      ∀ᵐ ω ∂x.law, ∀ i, ∃ ω₁, Facts L ρ (c.sphere ω₁) ∧ Near (fun n => c.maps 0 n ω₁) (per j 0) (c.sphere ω₁) (c.height ω₁) ∧
        (∀ q k, ∃ v, Tendsto (fun n => P705.palmValue (T n) (c.maps 0 n ω₁) q k) atTop (𝓝 v)) ∧
        limitRead L (shiftBy i (x.limit ω,x.height ω)) = limitRead L (c.sphere ω₁,c.height ω₁) ∧
        ∀ᶠ n in atTop, x.finite i n ω = c.maps 0 (s n) ω₁ := by
  have hf' := c.ae hf
  obtain ⟨x, e1, e2, e3, e4, e5, e6, e7, e8⟩ := input_exists hL c hj hf' hA
  obtain ⟨Ω, m, hΩ, μ, q, X, τ, s, hs, hμ, hq, hql, hX, hτ, hτq, hτX, hG⟩ := x.build
  have hl : μ.map q = c.nu := by rw [hql, Input.limitLaw, e1, e2, e5]; rfl
  obtain ⟨n1, n2⟩ := c.nu_class hA
  rw [← hl] at n1 n2
  rw [e6] at hX
  rw [e8] at hτq hG
  rw [e7] at hτX
  have h1 := hG {ω | Facts L ρ (c.sphere ω) ∧ Near (fun n => c.maps 0 n ω) (per j 0) (c.sphere ω) (c.height ω) ∧
    ∀ q k, ∃ v, Tendsto (fun n => P705.palmValue (T n) (c.maps 0 n ω) q k) atTop (𝓝 v)}
    (by rw [e1]; filter_upwards [hf', c.near 0, c.values] with ω a b d using ⟨a, b, d⟩)
  rw [e2, e3, e4] at h1
  refine ⟨Ω, m, hΩ, ⟨μ, j ∘ s, T ∘ s, X, fun ω => (q ω).1, fun ω => (q ω).2⟩, τ, s, hs, rfl, rfl, hμ, hq.fst, hq.snd, n1, n2,
    hX, hτ, fun i ω => ?_, ae_all_iff.2 hτX, ?_, ?_⟩
  · have h2 := hτq i ω
    have h3 : (q (τ i ω)).1 = (shiftBy i (q ω)).1 := congrArg Prod.fst h2
    have h4 : (q (τ i ω)).2 = (shiftBy i (q ω)).2 := congrArg Prod.snd h2
    exact ⟨h3, h4⟩
  · have hm : MeasurableSet {z : SphereMarked | z.2.2 = false} := measurable_snd.snd (measurableSet_singleton false)
    have := P192.marked_sfinite
    have h2 : ∀ᵐ v ∂ordinaryContinuumClass, Facts L ρ v.1 := by
      refine Measure.quasiMeasurePreserving_fst.ae ((ae_restrict_iff' ends_measurable).2 ?_)
      exact hf.mono fun z h3 h4 => h3 h4.1
    exact ae_of_ae_map hq.aemeasurable (n1.ae_le h2)
  · exact h1.mono fun ω h2 i => by
      obtain ⟨ω₁, ⟨a1, a2, a3⟩, -, a4, a5⟩ := h2 i
      exact ⟨ω₁, a1, a2, a3, a4, a5⟩

theorem extraction {j : ℕ → ℕ} {T : ℕ → ℝ} {Ω₀ : Type} [MeasurableSpace Ω₀] [StandardBorelSpace Ω₀] (hL : Measurable L)
    (c : Common j T Ω₀) (hj : StrictMono j) (hT : ∀ n, 0 < T n)
    (hf : ∀ᵐ z ∂sphereMarkedLaw, z.2.2 = false → Facts L ρ z) (hA : c.law c.A ≠ 0) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (x : OrdinaryData Ω) (s : ℕ → ℕ),
      StrictMono s ∧ x.index = j ∘ s ∧ x.unit = T ∘ s ∧ IsOrdinaryExtraction x ∧ HasOrdinaryUnitTransport x := by
  obtain ⟨Ω, m, hΩ, x, τ, s, hs, e1, e2, hp, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := redraw hL c hj hf hA
  have hper (i n) : x.perimeter i n = per j i (s n) := by rw [OrdinaryData.perimeter, e1]; rfl
  refine ⟨Ω, m, hΩ, x, s, hs, e1, e2, ⟨e1 ▸ hj.comp hs, hp, fun n => by rw [e2]; exact hT _, h1, h2, h3, h4,
    fun i n => ⟨(h5 i n).1, by rw [hper]; exact (h5 i n).2⟩, ?_, ?_, ?_⟩, ?_⟩
  · filter_upwards [h9, h10] with ω a1 a2 i
    obtain ⟨ω₁, b1, b2, -, b3, b4⟩ := a2 i
    obtain ⟨d1, d2, d3⟩ := near_move hj hs (i := i) b1 a1 b2 b3 b4
    simp only [hper]
    exact ⟨d1, d2, d3⟩
  · exact fun ξ i n q k => (P705.palmValue_measurable _ q k).comp (h5 i n).1
  · intro ξ
    filter_upwards [h10] with ω a2 i q k
    obtain ⟨ω₁, -, -, b2, -, b4⟩ := a2 i
    obtain ⟨v, hv⟩ := b2 q k
    have hw := P705.weight_pos ξ i
    have h11 : Tendsto (fun n => (x.observations ξ i ω).value n q k) atTop
        (𝓝 (ENNReal.ofReal (S18.weight ξ i)⁻¹ * v)) := by
      refine (ENNReal.Tendsto.const_mul (hv.comp hs.tendsto_atTop) (.inr ENNReal.ofReal_ne_top)).congr' ?_
      filter_upwards [b4] with n hn
      rw [P705.ordinary_value, palmValue_scale hw, hn, e2]
      rfl
    rw [h11.liminf_eq]
    exact h11
  · intro ξ D hD
    refine ⟨τ, h6, fun i n => ?_, ?_⟩
    · change x.unit n * S18.weight ξ.val i = x.unit n * S18.weight ξ.val 0 * S18.weight ξ.val i
      rw [weight_zero, mul_one]
    · filter_upwards [h8] with ω a1 i
      have hw := P705.weight_pos ξ.val i
      have hc : ENNReal.ofReal (S18.weight ξ.val i)⁻¹ ≠ 0 := (ENNReal.ofReal_pos.2 (inv_pos.2 hw)).ne'
      have ha := passage_agree x ξ.val i (a1 i)
      exact ⟨metric_move x ξ D hD i (h7 i ω).1 (h7 i ω).2, fun p _ => upper_scale ha hc ENNReal.ofReal_ne_top p,
        fun K a b _ => lower_scale ha hc ENNReal.ofReal_ne_top K a b⟩

/-- `I01.OrdinaryStandardExtractionExists` from the family of free surfaces on a standard Borel space. -/
theorem standard_of_family (h1 : StandardFamily) (h2 : I01.P8_5_surface) (h3 : S01.P2_9) (h4 : S02.CLE4SphereLaw)
    (h5 : S08.P5_9) : I01.OrdinaryStandardExtractionExists := by
  intro j T hj hT
  obtain ⟨L, ρ, hL, -, hf⟩ := facts_ae h3 h4 h5
  obtain ⟨Ω₀, m₀, hΩ₀, r, hr, ⟨c⟩⟩ := common_exists h1 h2 hj hT
  obtain ⟨Ω, m, hΩ, x, s, hs, e1, e2, h6, h7⟩ := extraction hL c (hj.comp hr) (fun n => hT _) hf (c.A_pos h4 h5)
  exact ⟨Ω, m, hΩ, x, r ∘ s, hr.comp hs, e1, e2, h6, h7⟩

end CriticalFK.P539
