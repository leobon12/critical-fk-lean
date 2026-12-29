import CriticalFK.P884Bias
import CriticalFK.P597Plan
import CriticalFK.P562RecipeSupport
import CriticalFK.P967Disks
import CriticalFK.P314Scales
import CriticalFK.P884Fiber

/-! P884: uniform integrability of the atomic likelihood (Gap3 of P597). Outside an event of small
probability under the NEW raw law the likelihood is bounded: the counts are of the order of their
scales, and the lattice products of the completion are of order P uniformly in the fiber. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P884
open I01 P597

attribute [local irreducible] compiledProgram compiledLayout

/-- Which rows are retained does not depend on the sample. -/
theorem row_none {c : ℕ} (l : ReferenceLayout c)
    (a a' : ReferenceRaw l.sweeps.length l.chunks.length) (k : S12.LocalRowKind) :
    localRetainedRow l a k = none ↔ localRetainedRow l a' k = none := by
  cases k <;> simp [localRetainedRow]

/-- All fibers of a block are cosets of one lattice. -/
theorem one_lattice {n c B : ℕ} {dim : Fin B → ℕ} (p : S12.LocalProjection n c B dim) (b : Fin B)
    (l : ReferenceLayout c) : ∃ L : Submodule ℤ (Fin (dim b) → ℤ), ∀ a,
      Inv L (localReferenceFiber p b l a) ∧
      ∀ o ∈ localReferenceFiber p b l a, ∀ o' ∈ localReferenceFiber p b l a, o' - o ∈ L := by
  let a₀ := referenceCemetery l.sweeps.length l.chunks.length
  let J : {i // localRetainedRow l a₀ (p.rowKind b i) ≠ none} → Fin (dim b) := Subtype.val
  obtain ⟨L, hL, -⟩ := P1302.kernel_rank (p.lattice b) J
  refine ⟨L, fun a => ⟨fun o ho v hv => ⟨?_, fun i z hz => ?_⟩, fun o ho o' ho' => ?_⟩⟩
  · have h : o + v - (p.C (localDiscrepancy l a) b + p.c b) =
        o - (p.C (localDiscrepancy l a) b + p.c b) + v := by abel
    rw [h]
    exact (p.lattice b).add_mem ho.1 ((hL v).1 hv).1
  · have hi : localRetainedRow l a₀ (p.rowKind b i) ≠ none := fun k => by
      rw [(row_none l a₀ a _).1 k] at hz; cases hz
    have := ((hL v).1 hv).2 ⟨i, hi⟩
    rw [Pi.add_apply, ho.2 i z hz, show v i = 0 from this, add_zero]
  · refine (hL _).2 ⟨?_, fun i => ?_⟩
    · have h : o' - o = o' - (p.C (localDiscrepancy l a) b + p.c b) -
          (o - (p.C (localDiscrepancy l a) b + p.c b)) := by abel
      rw [h]
      exact (p.lattice b).sub_mem ho'.1 ho.1
    · obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 fun k => i.2 ((row_none l a₀ a _).2 k)
      change o' i.1 - o i.1 = 0
      rw [ho.2 _ z hz, ho'.2 _ z hz, sub_self]

/-- Two sizes above two, with sweep clocks above two, whose ratios are at most M. -/
def Near (M P P' : ℝ) : Prop :=
  2 ≤ P ∧ 2 ≤ P' ∧ 2 ≤ F05.peelingTime P ∧ 2 ≤ F05.peelingTime P' ∧ P ≤ M * P' ∧ P' ≤ M * P ∧
    F05.peelingTime P ≤ M * F05.peelingTime P' ∧ F05.peelingTime P' ≤ M * F05.peelingTime P

/-- **The raw block laws at comparable sizes are comparable off a small event of the new law.** -/
theorem block_compare (c : FiniteChartCode) (b : Fin c.blocks) {M δ : ℝ} (hM : 0 < M) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ P P' : ℝ, Near M P P' → ∃ G : Set (BlockAtom c b),
      referenceBlockLaw c b P' Gᶜ ≤ ENNReal.ofReal δ ∧
      ∀ a ∈ G, referenceBlockLaw c b P' {a} ≤ ENNReal.ofReal C * referenceBlockLaw c b P {a} := by
  let l := compiledLayout c b
  let r := localReferenceRecipe (compiledProgram c) b l
  obtain ⟨L, hL⟩ := one_lattice (compiledProgram c).compile b l
  obtain ⟨K₁, hK₁, h1⟩ := bias_counts l (half_pos hδ)
  obtain ⟨K₂, hK₂, h2⟩ := tube_law (basisVec L) (half_pos hδ)
  obtain ⟨C₁, hC₁, h3⟩ := bias_compare l hK₁ hM
  obtain ⟨C₂, hC₂, h4⟩ := law_compare L hK₂ hM
  refine ⟨C₂ * C₁, by positivity, fun P P' hn => ?_⟩
  obtain ⟨hP, hP', hT, hT', e1, e2, e3, e4⟩ := hn
  let A := counts l.sweeps.length l.chunks.length K₁ P'
  let T := tube (basisVec L) K₂ P'
  refine ⟨{a | a.1.1 ∈ A ∧ a.1.2 ∈ T}, ?_, ?_⟩
  · have : IsProbabilityMeasure (S13.firstLaw r P') := S13.normalizeOr_probability _ _
    have := S13.kernelOrZero_markov (S13.completionLaw r P') (measurable_of_countable _)
      (fun _ => S13.normalizeOr_probability _ _)
    let κ := S13.kernelOrZero (fun z : ReferenceRaw l.sweeps.length l.chunks.length ×
      (Fin (c.dim b) → ℤ) => S13.terminalLaw r z.2)
    have hκ : IsMarkovKernel κ := S13.kernelOrZero_markov _
      (measurable_of_countable _) (fun _ => S13.normalizeOr_probability _ _)
    let ρ := S13.firstLaw r P' ⊗ₘ S13.kernelOrZero (S13.completionLaw r P')
    have hfst : (referenceBlockLaw c b P').map Prod.fst = ρ := by
      change (ρ ⊗ₘ κ).map Prod.fst = ρ
      exact Measure.fst_compProd ρ κ
    have hsub : ({a : BlockAtom c b | a.1.1 ∈ A ∧ a.1.2 ∈ T})ᶜ ⊆
        Prod.fst ⁻¹' ((Aᶜ ×ˢ univ) ∪ (univ ×ˢ Tᶜ)) := by
      intro a ha
      by_cases h : a.1.1 ∈ A
      · exact Or.inr ⟨mem_univ _, fun k => ha ⟨h, k⟩⟩
      · exact Or.inl ⟨h, mem_univ _⟩
    have hA : MeasurableSet Aᶜ := (Set.to_countable _).measurableSet
    have hTm : MeasurableSet Tᶜ := (Set.to_countable _).measurableSet
    refine (measure_mono hsub).trans ?_
    rw [← Measure.map_apply measurable_fst (Set.to_countable _).measurableSet, hfst]
    refine (measure_union_le _ _).trans ?_
    rw [← add_halves δ, ENNReal.ofReal_add (half_pos hδ).le (half_pos hδ).le]
    refine add_le_add ?_ ?_
    · rw [Measure.compProd_apply_prod hA .univ]
      simp only [measure_univ, lintegral_const, one_mul, Measure.restrict_apply_univ]
      exact h1 P' hP' hT'
    · rw [Measure.compProd_apply_prod .univ hTm, Measure.restrict_univ]
      calc _ ≤ ∫⁻ _, ENNReal.ofReal (δ / 2) ∂S13.firstLaw r P' := by
            refine lintegral_mono fun x => ?_
            rw [S13.kernelOrZero_apply _ (measurable_of_countable _)]
            exact h2 L (fun a => (Module.finBasis ℤ L a).2) P' (by linarith) _ (hL x).1
        _ = _ := by simp
  · rintro ⟨⟨x, o⟩, d⟩ ⟨hx, ho⟩
    have e (Q : ℝ) := P562.referenceExperiment_atom r Q x o d
    change S13.referenceExperiment r P' _ ≤ _ * S13.referenceExperiment r P _
    rw [e, e, ENNReal.ofReal_mul hC₂.le]
    have g1 : S13.firstLaw r P' {x} ≤ ENNReal.ofReal C₁ * S13.firstLaw r P {x} :=
      h3 P P' hP hP' hT hT' e1 e2 e3 e4 x hx
    have g2 : S13.completionLaw r P' x {o} ≤ ENNReal.ofReal C₂ * S13.completionLaw r P x {o} :=
      h4 P P' (by linarith) (by linarith) e1 e2 _ (hL x).1 (hL x).2 o ho
    calc _ ≤ S13.terminalLaw r o {d} * ((ENNReal.ofReal C₂ * S13.completionLaw r P x {o}) *
          (ENNReal.ofReal C₁ * S13.firstLaw r P {x})) := by gcongr
      _ = _ := by ring

/-- The weight of large values of the lifted likelihood is at most a probability under the new law. -/
theorem lift_tail (d : ReferenceProblem) (hF : d.F.Borel) (j : ℕ) (C : ℝ) :
    (∫⁻ z in {z : Pair × ℝ | C < z.2}, ENNReal.ofReal z.2 ∂d.lift j) ≤
      referenceBlockLaw d.c d.b (d.P' j) {a | C < rawLikelihood d.c d.b (d.P j) (d.P' j) a} := by
  let μ := referenceBlockLaw d.c d.b (d.P j)
  let ν := referenceBlockLaw d.c d.b (d.P' j)
  let R := rawLikelihood d.c d.b (d.P j) (d.P' j)
  have hs := P551.blockSeeds_probability
  have hμ : IsProbabilityMeasure μ := P529.D7_14_actual_of d.c d.b (d.P j)
  have hR : Measurable R := measurable_of_countable _
  have hr : Measurable fun z : BlockAtom d.c d.b × BlockSeeds =>
      ((blockParameter z.1 (d.P j), blockPayload z.1 z.2 (d.P j) (d.F j d.c d.b)), R z.1) :=
    (P967.readout_borel.1 d.c d.b (d.P j) _ (hF j d.c d.b)).prodMk (hR.comp measurable_fst)
  have hC : MeasurableSet {z : Pair × ℝ | C < z.2} := measurableSet_lt measurable_const measurable_snd
  have hw : Measurable fun z : Pair × ℝ => ENNReal.ofReal z.2 :=
    ENNReal.measurable_ofReal.comp measurable_snd
  let f : BlockAtom d.c d.b → ℝ≥0∞ := {a | C < R a}.indicator fun a => ENNReal.ofReal (R a)
  have hf : Measurable f := measurable_of_countable _
  rw [ReferenceProblem.lift, setLIntegral_map hC hw hr,
    ← lintegral_indicator (hr hC)]
  have e : (∫⁻ z, f z.1 ∂μ.prod blockSeedsLaw) = ∫⁻ a, f a ∂μ := by
    have h := lintegral_prod (μ := μ) (ν := blockSeedsLaw) _ (hf.comp measurable_fst).aemeasurable
    simp only [Function.comp_apply, lintegral_const, measure_univ, mul_one] at h
    exact h
  calc _ = ∫⁻ z, f z.1 ∂μ.prod blockSeedsLaw := rfl
    _ = ∑' a, f a * μ {a} := by rw [e, lintegral_countable']
    _ ≤ ∑' a, {a | C < R a}.indicator (fun a => ν {a}) a := by
        refine ENNReal.tsum_le_tsum fun a => ?_
        by_cases h : C < R a
        · simp only [f]
          rw [indicator_of_mem (show a ∈ {a | C < R a} from h),
            indicator_of_mem (show a ∈ {a | C < R a} from h)]
          exact (mul_le_mul' ENNReal.ofReal_toReal_le le_rfl).trans
            (ENNReal.mul_le_of_le_div le_rfl)
        · simp only [f]
          rw [indicator_of_notMem (show a ∉ {a | C < R a} from h), zero_mul]; exact zero_le
    _ = ν {a | C < R a} := by
        rw [← lintegral_indicator_one (Set.to_countable _).measurableSet, lintegral_countable']
        refine tsum_congr fun a => ?_
        by_cases h : C < R a <;> simp [indicator, h]

theorem clock_tendsto : Tendsto F05.peelingTime atTop atTop := by
  refine tendsto_atTop_mono' atTop (f₁ := fun P => Real.sqrt P) ?_ Real.tendsto_sqrt_atTop
  filter_upwards [eventually_gt_atTop 1] with P hP
  have h0 : 0 < P := by linarith
  have h1 := Real.sqrt_pos.2 h0
  have h2 : 0 < Real.log P := Real.log_pos hP
  have h3 : Real.log P ≤ 2 * Real.sqrt P := by
    have h := Real.log_le_self h1.le
    rw [Real.log_sqrt h0.le] at h
    linarith
  have h4 : 4 ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  unfold F05.peelingTime
  rw [le_div_iff₀ h2]
  calc _ ≤ Real.sqrt P * (2 * Real.sqrt P) := by gcongr
    _ = 2 * P := by linear_combination 2 * Real.mul_self_sqrt h0.le
    _ ≤ _ := by gcongr; linarith

theorem near_eventually {P P' : ℕ → ℝ} {r : ℝ} (hr : 0 < r) (hP : Tendsto P atTop atTop)
    (hP' : Tendsto P' atTop atTop) (h : Tendsto (fun j => P' j / P j) atTop (𝓝 r)) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ j in atTop, Near M (P j) (P' j) := by
  have hT := P314.peelingTime_ratio hr hP hP' h
  have hi : r / 2 < r := half_lt_self hr
  have hs : r < 2 * r := by linarith
  have hc := clock_tendsto.comp hP
  have hc' := clock_tendsto.comp hP'
  refine ⟨2 * r + 2 / r, by positivity, ?_⟩
  have key : ∀ x y : ℝ, 0 < x → 0 < y → r / 2 < y / x → y / x < 2 * r →
      x ≤ (2 * r + 2 / r) * y ∧ y ≤ (2 * r + 2 / r) * x := by
    intro x y hx hy h1 h2
    rw [lt_div_iff₀ hx] at h1
    rw [div_lt_iff₀ hx] at h2
    constructor
    · have h3 : x = 2 / r * (r / 2 * x) := by field_simp
      calc x = 2 / r * (r / 2 * x) := h3
        _ ≤ 2 / r * y := by gcongr
        _ ≤ _ := by nlinarith [mul_pos hr hy]
    · have : 0 < 2 / r * x := by positivity
      nlinarith
  filter_upwards [hP.eventually_ge_atTop 2, hP'.eventually_ge_atTop 2, hc.eventually_ge_atTop 2,
    hc'.eventually_ge_atTop 2, h.eventually (lt_mem_nhds hi), h.eventually (gt_mem_nhds hs),
    hT.eventually (lt_mem_nhds hi), hT.eventually (gt_mem_nhds hs)] with j a1 a2 a3 a4 a5 a6 a7 a8
  simp only [Function.comp_apply] at a3 a4
  obtain ⟨b1, b2⟩ := key _ _ (by linarith) (by linarith) a5 a6
  obtain ⟨b3, b4⟩ := key _ _ (by linarith) (by linarith) a7 a8
  exact ⟨a1, a2, a3, a4, b1, b2, b3, b4⟩

/-- Tail control without the Gaussian limit theorem. -/
theorem tail_control (d : ReferenceProblem) (hd : d.Valid) : TailControl d.lift := by
  intro ε hε
  obtain ⟨hr, hP, hP', hratio, hF, -⟩ := hd
  obtain ⟨M, hM, hnear⟩ := near_eventually hr hP hP' hratio
  obtain ⟨C, hC, h⟩ := block_compare d.c d.b hM hε
  refine ⟨C, hC, hnear.mono fun j hj => ?_⟩
  obtain ⟨G, hG, hle⟩ := h _ _ hj
  refine (lift_tail d hF j C).trans ((measure_mono fun a ha haG => ?_).trans hG)
  exact not_lt.2 (ENNReal.toReal_le_of_le_ofReal hC.le (ENNReal.div_le_of_le_mul (hle a haG)))
    (show C < rawLikelihood d.c d.b (d.P j) (d.P' j) a from ha)

theorem Gap3_of : CriticalFK.P597.Gap3 := fun _ d hd => tail_control d hd

end CriticalFK.P884
