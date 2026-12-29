import CriticalFK.P1382Core
import Mathlib.MeasureTheory.Integral.Indicator

/-! P1382: **neutral recoupling**, for every sample space. A subsequence of stages is coupled with one limit sample.
Each stage has its own copy of countably many limit events; the copies agree in the end with the limit; countably many
bits of the stages settle; and given the tree the embedded part of the limit is independent of all finite maps. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Classical unitInterval
namespace CriticalFK.P1382

/-- The value in the end. -/
def lim (x : ℕ → Bits) : Bits := fun n => decide (∀ᶠ j in atTop, x j n = true)

theorem Settles.lim {x : ℕ → Bits} (h : Settles x) (n : ℕ) : ∀ᶠ j in atTop, x j n = lim x n := by
  obtain ⟨b, hb⟩ := h n
  cases b
  · have : ¬ ∀ᶠ j in atTop, x j n = true := fun h2 => by
      obtain ⟨j, h3, h4⟩ := (hb.and h2).exists
      simp [h3] at h4
    simp [P1382.lim, this, hb]
  · simp [P1382.lim, hb]

theorem measurable_lim {S : Type} [MeasurableSpace S] {x : ℕ → S → Bits}
    (hx : ∀ j, Measurable (x j)) : Measurable fun s => lim fun j => x j s := by
  refine measurable_pi_iff.2 fun n => measurable_to_bool ?_
  have : (fun s => lim (fun j => x j s) n) ⁻¹' {true} =
      ⋃ k, ⋂ j, ⋂ (_ : k ≤ j), {s | x j s n = true} := by
    ext s; simp [lim, eventually_atTop]
  rw [this]
  exact MeasurableSet.iUnion fun k => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    ((measurable_pi_apply n).comp (hx j)) (measurableSet_singleton true)

theorem pre_eventually {x : ℕ → Bits} {y : Bits} (h : ∀ n, ∀ᶠ j in atTop, x j n = y n) (n : ℕ) :
    ∀ᶠ j in atTop, pre n (x j) = pre n y := by
  induction n with
  | zero => exact Eventually.of_forall fun _ => rfl
  | succ n ih => filter_upwards [ih, h n] with j h1 h2; simp only [pre, h1, h2]

/-- Probabilities of words pass to the limit, inside a fixed event. -/
theorem tendsto_word {S : Type} [MeasurableSpace S] {N : Measure S} [IsProbabilityMeasure N]
    {x : ℕ → S → Bits} (hx : ∀ j, Measurable (x j)) {y : S → Bits} (hy : Measurable y)
    (h : ∀ᵐ s ∂N, ∀ n, ∀ᶠ j in atTop, x j s n = y s n) {D : Set S} (hD : MeasurableSet D)
    (w : List Bool) : Tendsto (fun j => N (D ∩ {s | pre w.length (x j s) = w})) atTop
      (𝓝 (N (D ∩ {s | pre w.length (y s) = w}))) := by
  refine tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop
    (hD.inter (hy (measurableSet_word w))) (fun j => hD.inter (hx j (measurableSet_word w))) ?_
  filter_upwards [h] with s hs
  filter_upwards [pre_eventually hs w.length] with j hj
  simp only [mem_inter_iff, mem_ofPred_eq, hj]

theorem lim_law {S : Type} [MeasurableSpace S] {N : Measure S} [IsProbabilityMeasure N]
    {x : ℕ → S → Bits} (hx : ∀ j, Measurable (x j)) {y : S → Bits} (hy : Measurable y)
    (h : ∀ᵐ s ∂N, ∀ n, ∀ᶠ j in atTop, x j s n = y s n) {μ : Measure Bits}
    (hl : ∀ j, N.map (x j) = μ) : N.map y = μ := by
  have : IsProbabilityMeasure (N.map y) :=
    (Measure.isProbabilityMeasure_map_iff hy.aemeasurable).2 inferInstance
  refine ext_words fun w => ?_
  rw [Measure.map_apply hy (measurableSet_word w)]
  have h1 := tendsto_word hx hy h MeasurableSet.univ w
  simp only [univ_inter] at h1
  refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun j => ?_)
  rw [← hl j, Measure.map_apply (hx j) (measurableSet_word w)]
  rfl

theorem exists_code (X : Type) [MeasurableSpace X] [StandardBorelSpace X] :
    ∃ e : X → Bits, MeasurableEmbedding e := by
  obtain ⟨e, h1, h2⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated X
  exact ⟨e, h1.measurableEmbedding h2⟩

variable {Ω : Type} [MeasurableSpace Ω]

section Kernel
variable {T E B : Type} [MeasurableSpace T] [MeasurableSpace E] [MeasurableSpace B]
  [StandardBorelSpace E] [Nonempty E]

/-- One stage of the neutrality clause. -/
theorem neutral_stage {P : Measure Ω} [IsProbabilityMeasure P] {t : Ω → T} {e : Ω → E}
    {β : ℕ → Ω → B} (ht : Measurable t) (he : Measurable e) (hβ : ∀ j, Measurable (β j))
    {q : Kernel T E} [IsMarkovKernel q]
    (hq : P.map (fun ω => ((t ω, fun j => β j ω), e ω)) =
      P.map (fun ω => (t ω, fun j => β j ω)) ⊗ₘ q.comap Prod.fst measurable_fst) (j : ℕ) :
    P.map (fun ω => ((t ω, β j ω), e ω)) =
      P.map (fun ω => (t ω, β j ω)) ⊗ₘ q.comap Prod.fst measurable_fst := by
  have h1 : Measurable fun ω => (t ω, fun j => β j ω) := ht.prodMk (measurable_pi_iff.2 hβ)
  have : IsProbabilityMeasure (P.map fun ω => (t ω, fun j => β j ω)) :=
    (Measure.isProbabilityMeasure_map_iff h1.aemeasurable).2 inferInstance
  have hφ : Measurable fun p : T × (ℕ → B) => (p.1, p.2 j) :=
    measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd)
  have h2 := compProd_comap_map (P.map fun ω => (t ω, fun j => β j ω)) hφ
    (q.comap Prod.fst (measurable_fst : Measurable (Prod.fst : T × B → T)))
  rw [Measure.map_map hφ h1] at h2
  have h3 : ((q.comap Prod.fst measurable_fst).comap (fun p : T × (ℕ → B) => (p.1, p.2 j)) hφ) =
      q.comap Prod.fst measurable_fst := rfl
  have h4 : Measurable fun z : (T × (ℕ → B)) × E => ((z.1.1, z.1.2 j), z.2) :=
    (hφ.comp measurable_fst).prodMk measurable_snd
  have h5 : Measurable fun ω => ((t ω, fun j => β j ω), e ω) := h1.prodMk he
  rw [h3, ← hq, Measure.map_map h4 h5] at h2
  exact h2

/-- The conditional law of the bits of the embedded part reads the tree only. -/
theorem condDistrib_neutral {P : Measure Ω} [IsProbabilityMeasure P] {t : Ω → T} {e : Ω → E}
    {β : Ω → B} (ht : Measurable t) (he : Measurable e) (hβ : Measurable β)
    {q : Kernel T E} [IsMarkovKernel q]
    (hq : P.map (fun ω => ((t ω, β ω), e ω)) =
      P.map (fun ω => (t ω, β ω)) ⊗ₘ q.comap Prod.fst measurable_fst)
    {x : Ω → Bits} (hx : Measurable x) {c : E → Bits} (hc : Measurable c)
    (hxe : ∀ ω, evn (x ω) = c (e ω)) :
    ∀ᵐ u ∂P.map (fun ω => (t ω, β ω)), ∀ F, MeasurableSet F →
      condDistrib x (fun ω => (t ω, β ω)) P u (evn ⁻¹' F) = q u.1 (c ⁻¹' F) := by
  have hg : Measurable fun ω => (t ω, β ω) := ht.prodMk hβ
  have h1 := condDistrib_ae_eq_of_measure_eq_compProd hg.aemeasurable he.aemeasurable hq
  have h2 := condDistrib_comp (μ := P) hg.aemeasurable hx.aemeasurable measurable_evn
  have h3 := condDistrib_comp (μ := P) hg.aemeasurable he.aemeasurable hc
  have h4 : evn ∘ x = c ∘ e := funext hxe
  rw [h4] at h2
  filter_upwards [h1, h2, h3] with u a1 a2 a3 F hF
  have a4 := congrArg (fun μ : Measure Bits => μ F) (a2.symm.trans a3)
  simp only [Kernel.map_apply _ measurable_evn, Kernel.map_apply _ hc,
    Measure.map_apply measurable_evn hF, Measure.map_apply hc hF, a1] at a4
  exact a4

end Kernel

/-- Equality of laws on a product, tested on words of a code of the second factor. -/
theorem ext_prod_words {Y E : Type} [MeasurableSpace Y] [MeasurableSpace E] {c : E → Bits}
    (hc : MeasurableEmbedding c) {μ ν : Measure (Y × E)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ D, MeasurableSet D → ∀ w : List Bool,
      μ (D ×ˢ (c ⁻¹' {x | pre w.length x = w})) = ν (D ×ˢ (c ⁻¹' {x | pre w.length x = w}))) :
    μ = ν := by
  refine Measure.ext_prod fun {D F} hD hF => ?_
  have hm : Measurable fun z : Y × E => c z.2 := hc.measurable.comp measurable_snd
  have e : (μ.restrict (D ×ˢ univ)).map (fun z => c z.2) =
      (ν.restrict (D ×ˢ univ)).map (fun z => c z.2) := by
    refine ext_words fun w => ?_
    rw [Measure.map_apply hm (measurableSet_word w), Measure.map_apply hm (measurableSet_word w),
      Measure.restrict_apply (hm (measurableSet_word w)),
      Measure.restrict_apply (hm (measurableSet_word w))]
    have : (fun z : Y × E => c z.2) ⁻¹' {x | pre w.length x = w} ∩ D ×ˢ univ =
        D ×ˢ (c ⁻¹' {x | pre w.length x = w}) := by ext z; simp [and_comm]
    rw [this]
    exact h D hD w
  have hF' := hc.measurableSet_image.2 hF
  have := congrArg (fun μ : Measure Bits => μ (c '' F)) e
  simp only [Measure.map_apply hm hF', Measure.restrict_apply (hm hF')] at this
  have e2 : (fun z : Y × E => c z.2) ⁻¹' (c '' F) ∩ D ×ˢ univ = D ×ˢ F := by
    ext z; simp [hc.injective.mem_set_image, and_comm]
  rwa [e2] at this

end CriticalFK.P1382
