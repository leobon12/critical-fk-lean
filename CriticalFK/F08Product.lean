import CriticalFK.F08Operations

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace CriticalFK.F08

section Blocks
variable {ι X : Type} [Fintype ι] [MeasurableSpace X]
    {S U I G : ι → Type} [∀ i, MeasurableSpace (S i)]
    [∀ i, MeasurableSpace (U i)] [∀ i, MeasurableSpace (I i)]
    [∀ i, MeasurableSpace (G i)] [∀ i, StandardBorelSpace (U i)]
    [∀ i, Nonempty (U i)] [∀ i, StandardBorelSpace (G i)]

theorem measurable_readings (g : ∀ i, U i × I i → G i)
    (hg : ∀ i, Measurable (g i)) (e : ∀ i, X → I i) (he : ∀ i, Measurable (e i)) :
    Measurable (readings g e) :=
  measurable_pi_iff.2 fun i => (hg i).comp
    (((measurable_pi_apply i).comp measurable_snd).prodMk ((he i).comp measurable_fst))

/-- The separate projections may be arbitrary measurable functions; their ranges can
encode entire continuation trees and countably many labels. -/
theorem blockwise_disintegration
    (μ : ∀ i, Measure (S i × U i)) [∀ i, IsFiniteMeasure (μ i)]
    (ρ : Measure X) [SFinite ρ]
    (p : ∀ i, X → S i) (hp : ∀ i, Measurable (p i))
    (e : ∀ i, X → I i) (he : ∀ i, Measurable (e i))
    (g : ∀ i, U i × I i → G i) (hg : ∀ i, Measurable (g i)) :
    reveal (ρ ⊗ₘ priorKernel μ p hp) (readings g e) =
      (reveal (ρ ⊗ₘ priorKernel μ p hp) (readings g e)).fst ⊗ₘ
        posteriorKernel μ g hg p hp e he := by
  apply reveal_disintegration ρ (priorKernel μ p hp) (readings g e)
    (measurable_readings g hg e he) (posteriorKernel μ g hg p hp e he)
  intro x
  let ν (i : ι) := (μ i).condKernel (p i x)
  let f (i : ι) (u : U i) := g i (u, e i x)
  have hf (i : ι) : Measurable (f i) := (hg i).comp (measurable_id.prodMk measurable_const)
  let η (i : ι) := (blockPosterior μ g hg i).comap
    (fun y => ((p i x, e i x), y)) measurable_prodMk_left
  have hη (i : ι) : (ν i).map (fun u => (f i u, u)) = (ν i).map (f i) ⊗ₘ η i :=
    parametric_disintegration ((μ i).condKernel.comap Prod.fst measurable_fst)
      (fun z => g i (z.2, z.1.2))
      ((hg i).comp (measurable_snd.prodMk measurable_fst.snd)) (p i x, e i x)
  have h := product_disintegration ν f hf η hη
  have hm : (priorKernel μ p hp x).map (fun u => readings g e (x, u)) =
      Measure.pi (fun i => (ν i).map (f i)) :=
    Measure.pi_map_pi (fun i => (hf i).aemeasurable)
  rw [hm]
  convert h using 1
  · rfl
  · congr 1
end Blocks

theorem product_rule {ι X Z : Type} [Fintype ι] [MeasurableSpace X]
    [MeasurableSpace Z] {S U I G : ι → Type}
    [∀ i, MeasurableSpace (S i)] [∀ i, MeasurableSpace (U i)]
    [∀ i, MeasurableSpace (I i)] [∀ i, MeasurableSpace (G i)]
    [∀ i, StandardBorelSpace (U i)] [∀ i, Nonempty (U i)]
    [∀ i, StandardBorelSpace (G i)]
    (μ : ∀ i, Measure (S i × U i)) [∀ i, IsFiniteMeasure (μ i)]
    (ρ : Measure X) [IsProbabilityMeasure ρ]
    (p : ∀ i, X → S i) (hp : ∀ i, Measurable (p i))
    (e : ∀ i, X → I i) (he : ∀ i, Measurable (e i))
    (g : ∀ i, U i × I i → G i) (hg : ∀ i, Measurable (g i))
    (w : X → ℝ≥0∞) (hw : Measurable w)
    (hw0 : (∫⁻ x, w x ∂ρ) ≠ 0) (hwfin : (∫⁻ x, w x ∂ρ) ≠ ∞)
    (q : Kernel X Z) [IsMarkovKernel q] :
    let P := extend (tilt (ρ ⊗ₘ priorKernel μ p hp) (fun z => w z.1)) q
    let J := reveal P (readings g (fun i z => e i z.1))
    J = J.fst ⊗ₘ posteriorKernel μ g hg
      (fun i z => p i z.1) (fun i => (hp i).comp measurable_fst)
      (fun i z => e i z.1) (fun i => (he i).comp measurable_fst) := by
  dsimp only
  rw [tilt_compProd ρ (priorKernel μ p hp) w hw hwfin]
  letI := tilt_probability ρ w hw0 hwfin
  rw [extend_compProd]
  exact blockwise_disintegration μ ((tilt ρ w) ⊗ₘ q)
    (fun i z => p i z.1) (fun i => (hp i).comp measurable_fst)
    (fun i z => e i z.1) (fun i => (he i).comp measurable_fst) g hg

theorem conditioning_independent_blocks {ι C Z : Type} [Fintype ι]
    [MeasurableSpace C] [MeasurableSpace Z] {S U I G : ι → Type}
    [∀ i, MeasurableSpace (S i)] [∀ i, MeasurableSpace (U i)]
    [∀ i, MeasurableSpace (I i)] [∀ i, MeasurableSpace (G i)]
    [∀ i, StandardBorelSpace (U i)] [∀ i, Nonempty (U i)]
    [∀ i, StandardBorelSpace (G i)]
    (μ : ∀ i, Measure (S i × U i)) [∀ i, IsProbabilityMeasure (μ i)]
    (q : Kernel (∀ i, S i) C) [IsMarkovKernel q]
    (e : ∀ i, ((∀ i, S i) × C) → I i) (he : ∀ i, Measurable (e i))
    (g : ∀ i, U i × I i → G i) (hg : ∀ i, Measurable (g i))
    (w : ((∀ i, S i) × C) → ℝ≥0∞) (hw : Measurable w)
    (hw0 : (∫⁻ x, w x ∂((Measure.pi (fun i => (μ i).fst)) ⊗ₘ q)) ≠ 0)
    (hwfin : (∫⁻ x, w x ∂((Measure.pi (fun i => (μ i).fst)) ⊗ₘ q)) ≠ ∞)
    (r : Kernel ((∀ i, S i) × C) Z) [IsMarkovKernel r] :
    let R := (Measure.pi μ).map (fun z => ((fun i => (z i).1), fun i => (z i).2))
    let P := extend (tilt (extend R q) (fun z => w z.1)) r
    let J := reveal P (readings g (fun i z => e i z.1))
    J = J.fst ⊗ₘ posteriorKernel μ g hg
      (fun i z => z.1.1 i) (fun i => (measurable_pi_apply i).comp measurable_fst.fst)
      (fun i z => e i z.1) (fun i => (he i).comp measurable_fst) := by
  dsimp only
  rw [independent_pairs μ, extend_compProd]
  exact product_rule μ ((Measure.pi (fun i => (μ i).fst)) ⊗ₘ q)
    (fun i z => z.1 i) (fun i => (measurable_pi_apply i).comp measurable_fst)
    e he g hg w hw hw0 hwfin r

end CriticalFK.F08
