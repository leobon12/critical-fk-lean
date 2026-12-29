import CriticalFK.P1894Draws
import CriticalFK.P1894Side

/-! P1894: the law of finitely many pools which show fair coins: together they are independent of what the coins are independent of. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1894
open CriticalFK.I01 P1759

variable {X V I : Type} [MeasurableSpace X] [MeasurableSpace V] [Fintype I] {H : V → I × SeedKey → ℕ → Prop} {ref : V → ℕ → Bool}

/-- **The law of pools which show fair coins.** -/
theorem pool_law (μ : Measure X) [IsProbabilityMeasure μ] {g : X → V} (hg : Measurable g) (D : I → Kernel X Seeds) [∀ i, IsMarkovKernel (D i)]
    {P Q : I → SeedKey → X → Prop} (hP : ∀ i k, MeasurableSet {x | P i k x}) (hQ : ∀ i k, MeasurableSet {x | Q i k x})
    (hD : ∀ i x, D i x = seedsLaw.map fun s => tilted (P i) (Q i) (x,s))
    (hH : ∀ q n, MeasurableSet {v | H v q n}) (hr : ∀ n, Measurable fun v => ref v n)
    (h1 : ∀ v q n m, H v q n → H v q m → n = m) (h2 : ∀ v q q' n, H v q n → H v q' n → q = q')
    {c : X × (ℕ → Bool) → ℕ → Bool} (hc : AEMeasurable (fun r => (g r.1,c r)) (μ.prod coins))
    (hl : (μ.prod coins).map (fun r => (g r.1,c r)) = (μ.map g).prod coins)
    (hs : ∀ᵐ x ∂μ, ∀ b i k, (P i k x ↔ ∃ n, H (g x) (i,k) n ∧ c (x,b) n = ref (g x) n) ∧ (Q i k x ↔ ∃ n, H (g x) (i,k) n ∧ c (x,b) n ≠ ref (g x) n)) :
    (μ ⊗ₘ piKernel D).map (fun r => (g r.1,r.2)) = (μ.map g).prod (Measure.pi fun _ => seedsLaw) := by
  have ig : IsProbabilityMeasure (μ.map g) := (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).2 inferInstance
  let ν : Measure (I → Seeds) := Measure.pi fun _ => seedsLaw
  have m2 : Measurable fun r : X × (I → Seeds) => (r.1,tiltedAll P Q r) := measurable_fst.prodMk (tiltedAll_measurable hP hQ)
  have mΦ := showAll_measurable hH hr
  have mg : Measurable fun r : X × (I → Seeds) => (g r.1,r.2) := (hg.comp measurable_fst).prodMk measurable_snd
  have m3 : Measurable fun r : (X × (ℕ → Bool)) × (I → Seeds) => (r.1.1,r.2) := measurable_fst.fst.prodMk measurable_snd
  have s3 : μ.prod ν = ((μ.prod coins).prod ν).map fun r => (r.1.1,r.2) := by
    have h := Measure.map_prod_map (μ.prod coins) ν (f := Prod.fst) (g := id) measurable_fst measurable_id
    rw [Measure.map_id, Measure.map_fst_prod, measure_univ, one_smul] at h
    exact h
  let B := hc.mk _
  have mB : Measurable B := hc.measurable_mk
  have eB : ∀ᵐ r ∂(μ.prod coins).prod ν, (g r.1.1,c r.1) = B r.1 := Measure.quasiMeasurePreserving_fst.ae hc.ae_eq_mk
  have eS := (Measure.quasiMeasurePreserving_fst (μ := μ.prod coins) (ν := ν)).ae ((Measure.quasiMeasurePreserving_fst (μ := μ) (ν := coins)).ae hs)
  have s4 : ((μ.prod coins).prod ν).map (fun r => (g r.1.1,tiltedAll P Q (r.1.1,r.2))) = ((μ.prod coins).prod ν).map fun r => showAll H ref (B r.1,r.2) := by
    refine Measure.map_congr ?_
    filter_upwards [eB, eS] with r e1 e2
    rw [← e1]
    refine Prod.ext rfl ?_
    funext i k
    have h3 := e2 r.1.2 i k
    simp only [tiltedAll, showAll, tilted, fromCoins, h3.1, h3.2]
  have s6 : ((μ.prod coins).prod ν).map (fun r => (B r.1,r.2)) = ((μ.map g).prod coins).prod ν := by
    have h := Measure.map_prod_map (μ.prod coins) ν (f := B) (g := id) mB measurable_id
    rw [Measure.map_id, ← Measure.map_congr hc.ae_eq_mk, hl] at h
    exact h.symm
  have mB' : Measurable fun r : (X × (ℕ → Bool)) × (I → Seeds) => (B r.1,r.2) := (mB.comp measurable_fst).prodMk measurable_snd
  rw [draws_law μ D hP hQ hD, Measure.map_map mg m2]
  change (μ.prod ν).map _ = _
  rw [s3, Measure.map_map (mg.comp m2) m3]
  refine s4.trans ?_
  rw [← side_law (μ.map g) hH hr h1 h2, ← s6, Measure.map_map mΦ mB']
  rfl

end CriticalFK.P1894
