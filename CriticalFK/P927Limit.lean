import CriticalFK.P927Assembly
import CriticalFK.P106Limit

/-! The total limit along a jointly Borel random set of times is measurable up to
null sets: bottom filters, convergent and nonconvergent filters are separated. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Classical
namespace CriticalFK.P927
open S05

theorem exists_tendsto_iff {F : Filter ℝ≥0} [F.NeBot] (f : ℝ≥0 → ℂ) :
    (∃ z, Tendsto f F (𝓝 z)) ↔
      ∀ k : ℕ, ∃ q : ℕ, ∀ᶠ u in F, dist (f u) (TopologicalSpace.denseSeq ℂ q) < 1 / ((k : ℝ) + 1) := by
  constructor
  · rintro ⟨z, hz⟩ k
    have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) / 2 := by positivity
    obtain ⟨q, hq⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).exists_dist_lt z hk
    refine ⟨q, ?_⟩
    filter_upwards [hz.eventually (Metric.ball_mem_nhds z hk)] with u hu
    have hu' : dist (f u) z < 1 / ((k : ℝ) + 1) / 2 := hu
    linarith [dist_triangle (f u) z (TopologicalSpace.denseSeq ℂ q)]
  · intro h
    have hc : Cauchy (map f F) := by
      rw [Metric.cauchy_iff]
      refine ⟨inferInstance, fun ε hε => ?_⟩
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hε)
      obtain ⟨q, hq⟩ := h k
      refine ⟨{z | dist z (TopologicalSpace.denseSeq ℂ q) < 1 / ((k : ℝ) + 1)}, hq, fun x hx y hy => ?_⟩
      have hx' : dist x (TopologicalSpace.denseSeq ℂ q) < 1 / ((k : ℝ) + 1) := hx
      have hy' : dist y (TopologicalSpace.denseSeq ℂ q) < 1 / ((k : ℝ) + 1) := hy
      linarith [dist_triangle_right x y (TopologicalSpace.denseSeq ℂ q)]
    exact cauchy_iff_exists_le_nhds.1 hc

section
variable {X : Type} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
  {I : X → Set ℝ≥0} {σ : X → ℝ≥0}

theorem eventually_null (hI : MeasurableSet {p : X × ℝ≥0 | p.2 ∈ I p.1})
    (hσ : Measurable σ) (hlt : ∀ x s, s ∈ I x → s < σ x) (hpos : ∀ x, 0 < σ x)
    {A : X → ℝ≥0 → Prop} (hA : MeasurableSet {p : X × ℝ≥0 | A p.1 p.2}) :
    NullMeasurableSet {x | ∀ᶠ u in 𝓝[I x] (σ x), A x u} μ := by
  have he : {x | ∀ᶠ u in 𝓝[I x] (σ x), A x u} =
      ⋃ n : ℕ, {x | rationalTime n < σ x} ∩
        {x | ∀ u, u ∈ I x → rationalTime n < u → A x u} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    exact P106.ev_iff (hlt x) (hpos x)
  rw [he]
  refine NullMeasurableSet.iUnion fun n =>
    (measurableSet_lt measurable_const hσ).nullMeasurableSet.inter ?_
  have h1 : MeasurableSet {p : X × ℝ≥0 | rationalTime n < p.2} :=
    measurableSet_lt measurable_const measurable_snd
  exact P106.null_forall μ (E := fun x u => u ∈ I x → rationalTime n < u → A x u)
    (hI.imp (h1.imp hA))

theorem aemeasurable_const_on {S : Set X} (hS : NullMeasurableSet S μ) {L : X → ℂ} {c : ℂ}
    (h : ∀ x ∈ S, L x = c) : AEMeasurable L (μ.restrict S) := by
  apply (aemeasurable_const (b := c)).congr
  filter_upwards [ae_restrict_mem₀ hS] with x hx using (h x hx).symm
end

theorem convergent_aemeasurable {X : Type} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    {I : X → Set ℝ≥0} {σ : X → ℝ≥0} {f : X → ℝ≥0 → ℂ} {L : X → ℂ}
    (hI : MeasurableSet {p : X × ℝ≥0 | p.2 ∈ I p.1}) (hσ : Measurable σ)
    (hf : Measurable (Function.uncurry f)) (hlt : ∀ x s, s ∈ I x → s < σ x)
    (hn : ∀ x, (𝓝[I x] (σ x)).NeBot)
    (ht : ∀ x, Tendsto (f x) (𝓝[I x] (σ x)) (𝓝 (L x))) : AEMeasurable L μ := by
  have hre : AEMeasurable (fun x => (L x).re) μ :=
    P106.limit_meas μ (I := fun x s => s ∈ I x) (f := fun x s => (f x s).re) hI hσ
      (Complex.measurable_re.comp hf) hlt hn
      fun x => (Complex.continuous_re.tendsto _).comp (ht x)
  have him : AEMeasurable (fun x => (L x).im) μ :=
    P106.limit_meas μ (I := fun x s => s ∈ I x) (f := fun x s => (f x s).im) hI hσ
      (Complex.measurable_im.comp hf) hlt hn
      fun x => (Complex.continuous_im.tendsto _).comp (ht x)
  exact Complex.measurableEquivRealProd.symm.measurable.comp_aemeasurable (hre.prodMk him)

theorem totalIncomingLimit : TotalIncomingLimit := by
  intro X _ μ hμ I σ f hI hσ hf hlt hpos
  letI := hμ
  let L : X → ℂ := fun x => limUnder (𝓝[I x] (σ x)) (f x)
  let B : Set X := {x | ∀ᶠ u in 𝓝[I x] (σ x), False}
  let C : Set X := {x | ∀ k : ℕ, ∃ q : ℕ,
    ∀ᶠ u in 𝓝[I x] (σ x), dist (f x u) (TopologicalSpace.denseSeq ℂ q) < 1 / ((k : ℝ) + 1)}
  have hB : NullMeasurableSet B μ :=
    eventually_null μ hI hσ hlt hpos (A := fun _ _ => False) MeasurableSet.empty
  have hC : NullMeasurableSet C μ := by
    have he : C = ⋂ k : ℕ, ⋃ q : ℕ, {x | ∀ᶠ u in 𝓝[I x] (σ x),
        dist (f x u) (TopologicalSpace.denseSeq ℂ q) < 1 / ((k : ℝ) + 1)} := by
      ext x; simp only [C, mem_iInter, mem_iUnion, mem_ofPred_eq]
    rw [he]
    refine NullMeasurableSet.iInter fun k => NullMeasurableSet.iUnion fun q => ?_
    exact eventually_null μ hI hσ hlt hpos
      (A := fun x u => dist (f x u) (TopologicalSpace.denseSeq ℂ q) < 1 / ((k : ℝ) + 1))
      (measurableSet_lt (hf.dist measurable_const) measurable_const)
  have hbot (x : X) : x ∈ B ↔ 𝓝[I x] (σ x) = ⊥ := by
    change (∀ᶠ u in 𝓝[I x] (σ x), False) ↔ _
    exact eventually_false_iff_eq_bot
  have h1 : AEMeasurable L (μ.restrict B) := by
    refine aemeasurable_const_on μ hB (c := lim (⊥ : Filter ℂ)) fun x hx => ?_
    change lim (map (f x) (𝓝[I x] (σ x))) = _
    rw [(hbot x).1 hx, Filter.map_bot]
  have h2 : AEMeasurable L (μ.restrict (Bᶜ ∩ Cᶜ)) := by
    refine aemeasurable_const_on μ (hB.compl.inter hC.compl)
      (c := Classical.choice (inferInstance : Nonempty ℂ)) fun x hx => ?_
    haveI : (𝓝[I x] (σ x)).NeBot := ⟨fun h => hx.1 ((hbot x).2 h)⟩
    exact limUnder_of_not_tendsto fun h => hx.2 ((exists_tendsto_iff (f x)).1 h)
  have h3 : AEMeasurable L (μ.restrict (Bᶜ ∩ C)) := by
    obtain ⟨S, hSs, hSm, hSe⟩ := (hB.compl.inter hC).exists_measurable_subset_ae_eq
    rw [← Measure.restrict_congr_set hSe]
    apply (aemeasurable_restrict_iff_comap_subtype hSm).2
    have hn (x : S) : (𝓝[I x.val] (σ x.val)).NeBot :=
      ⟨fun h => (hSs x.property).1 ((hbot x.val).2 h)⟩
    have ht (x : S) : Tendsto (f x.val) (𝓝[I x.val] (σ x.val)) (𝓝 (L x.val)) := by
      haveI := hn x
      exact tendsto_nhds_limUnder ((exists_tendsto_iff (f x.val)).2 (hSs x.property).2)
    have hp : Measurable fun p : S × ℝ≥0 => (p.1.val, p.2) :=
      (measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd
    exact convergent_aemeasurable (μ.comap ((↑) : S → X)) (I := fun x : S => I x.val)
      (σ := fun x : S => σ x.val) (f := fun x : S => f x.val) (L := fun x : S => L x.val)
      (hp hI) (hσ.comp measurable_subtype_coe) (hf.comp hp) (fun x => hlt x.val) hn ht
  have hu : B ∪ ((Bᶜ ∩ Cᶜ) ∪ (Bᶜ ∩ C)) = univ := by
    ext x; by_cases hx : x ∈ B <;> by_cases hy : x ∈ C <;> simp [hx, hy]
  have h := aemeasurable_union_iff.2 ⟨h1, aemeasurable_union_iff.2 ⟨h2, h3⟩⟩
  rw [hu, Measure.restrict_univ] at h
  exact h

end CriticalFK.P927
