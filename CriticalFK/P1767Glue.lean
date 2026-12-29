import CriticalFK.P192Push
import Mathlib.MeasureTheory.Measure.WithDensityFinite
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-! P1767, pure measure theory: **a local kernel from domination** (`local_kernel`). X is drawn by ν, then v by κ X; φ X is seen, and loc (φ X) is its local
part. For countably many a there is an event D a and a reading τ a. If the readings over X are dominated by those over other points with the same φ, a kernel
which reads only the local part draws the reading, up to null sets. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P1767

variable {X V F M C A : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X] [MeasurableSpace V] [MeasurableSpace F]
  [MeasurableSpace M] [StandardBorelSpace M] [MeasurableSpace C] [Countable A] [MeasurableSpace A] [DiscreteMeasurableSpace A]

/-- All readings together, with finite mass and the right null sets. -/
theorem exists_total (κ : Kernel X V) [IsMarkovKernel κ] {D : A → Set V} (hD : ∀ a, MeasurableSet (D a)) {τ : A → V → C} (hτ : ∀ a, Measurable (τ a)) :
    ∃ σ : Kernel X C, IsFiniteKernel σ ∧ ∀ x B, MeasurableSet B → (σ x B = 0 ↔ ∀ a, κ x (D a ∩ τ a ⁻¹' B) = 0) := by
  let p : Measure A := (Measure.count : Measure A).toFinite
  have hp : ∀ a, p {a} ≠ 0 := fun a h => by
    have := absolutelyContinuous_toFinite (Measure.count : Measure A) h
    simp at this
  let E : Set (A × V) := {q | q.2 ∈ D q.1}
  have hE : MeasurableSet E := by
    have : E = ⋃ a, {a} ×ˢ D a := by ext ⟨a,v⟩; simp [E]
    rw [this]; exact .iUnion fun a => (measurableSet_singleton a).prod (hD a)
  have hT : Measurable fun q : A × V => τ q.1 q.2 := measurable_from_prod_countable_right fun a => hτ a
  let σ : Kernel X C := ((Kernel.const X p ×ₖ κ).restrict hE).map fun q => τ q.1 q.2
  refine ⟨σ,inferInstance,fun x B hB => ?_⟩
  have e : σ x B = (p.prod (κ x)) (E ∩ (fun q : A × V => τ q.1 q.2) ⁻¹' B) := by
    rw [Kernel.map_apply' _ hT _ hB, Kernel.restrict_apply, Measure.restrict_apply (hT hB), Kernel.prod_apply, Kernel.const_apply, inter_comm]
  rw [e, Measure.measure_prod_null (hE.inter (hT hB))]
  constructor
  · intro h a
    by_contra hc
    exact hp a (measure_mono_null (singleton_subset_iff.2 hc) (ae_iff.1 h))
  · exact fun h => ae_of_all _ h

theorem local_kernel {ν : Measure X} [IsProbabilityMeasure ν] (κ : Kernel X V) [IsMarkovKernel κ] {D : A → Set V} (hD : ∀ a, MeasurableSet (D a))
    {τ : A → V → C} (hτ : ∀ a, Measurable (τ a)) {φ : X → F} (hφ : Measurable φ) {loc : F → M} (hloc : Measurable loc) {G : Set X} (hG : ∀ᵐ x ∂ν, x ∈ G)
    (h1 : ∀ G0 : Set X, (∀ᵐ x ∂ν, x ∈ G0) → ∀ᵐ x ∂ν, ∀ x1 ∈ G, loc (φ x1) = loc (φ x) → ∀ B, MeasurableSet B →
      (∀ x' ∈ G0, φ x' = φ x → ∀ a, κ x' (D a ∩ τ a ⁻¹' B) = 0) → ∀ a, κ x1 (D a ∩ τ a ⁻¹' B) = 0)
    {W : F → Prop} (h2 : ∀ G0 : Set X, (∀ᵐ x ∂ν, x ∈ G0) → ∀ᵐ x ∂ν, W (φ x) → ∃ x' ∈ G0, φ x' = φ x ∧ ∃ a, κ x' (D a) ≠ 0) :
    ∃ ι : Kernel M C, IsFiniteKernel ι ∧ (∀ᵐ x ∂ν, W (φ x) → ι (loc (φ x)) ≠ 0) ∧
      ∀ B : Set (F × C), MeasurableSet B → (∀ a, (ν ⊗ₘ κ) {p | p.2 ∈ D a ∧ (φ p.1,τ a p.2) ∈ B} = 0) → (ν.map φ ⊗ₘ ι.comap loc hloc) B = 0 := by
  obtain ⟨σ,hσ,hσ0⟩ := exists_total κ hD hτ
  let m : X → M := fun x => loc (φ x)
  have hm : Measurable m := hloc.comp hφ
  let q : Kernel M X := condDistrib id m ν
  have hq : (ν.map m) ⊗ₘ q = ν.map fun x => (m x,x) := compProd_map_condDistrib (X := m) (Y := id) hm.aemeasurable measurable_id.aemeasurable
  let ι : Kernel M C := σ ∘ₖ q
  have hι : ∀ l B, MeasurableSet B → (ι l B = 0 ↔ ∀ᵐ x ∂q l, σ x B = 0) := fun l B hB => by
    rw [Kernel.comp_apply' _ _ _ hB, lintegral_eq_zero_iff (Kernel.measurable_coe σ hB)]; rfl
  have hpr : Measurable fun x => (m x,x) := hm.prodMk measurable_id
  refine ⟨ι,inferInstance,?_,fun B hB h0 => ?_⟩
  · -- mass
    have mD : MeasurableSet {l | ι l univ = 0} := (Kernel.measurable_coe ι .univ) (measurableSet_singleton 0)
    have mP : MeasurableSet {p : M × X | ι p.1 univ = 0 → σ p.2 univ = 0} := by
      have e : {p : M × X | ι p.1 univ = 0 → σ p.2 univ = 0} = {p | ι p.1 univ = 0}ᶜ ∪ {p | σ p.2 univ = 0} := by
        ext p; simp only [mem_ofPred_eq, mem_union, mem_compl_iff]; tauto
      rw [e]
      exact (measurable_fst mD).compl.union (measurable_snd ((Kernel.measurable_coe σ .univ) (measurableSet_singleton 0)))
    have a1 : ∀ᵐ p ∂(ν.map m) ⊗ₘ q, ι p.1 univ = 0 → σ p.2 univ = 0 := (Measure.ae_compProd_iff mP).2 (ae_of_all _ fun l => by
      by_cases h : ι l univ = 0
      · exact ((hι l univ .univ).1 h).mono fun x hx _ => hx
      · exact ae_of_all _ fun x h' => absurd h' h)
    rw [hq] at a1
    have a2 : ∀ᵐ x ∂ν, x ∈ {x | ι (m x) univ = 0 → σ x univ = 0} := ae_of_ae_map hpr.aemeasurable a1
    filter_upwards [h2 _ a2] with x hx hW h
    obtain ⟨x',b1,b2,a,b3⟩ := hx hW
    have b4 : ι (m x') univ = 0 := by
      change ι (loc (φ x')) univ = 0
      rw [b2, h]; rfl
    have := (hσ0 x' univ .univ).1 (b1 b4) a
    rw [preimage_univ, inter_univ] at this
    exact b3 this
  · -- null sets
    have mB : ∀ f, MeasurableSet (Prod.mk f ⁻¹' B) := fun f => measurable_prodMk_left hB
    have b1 : ∀ᵐ x ∂ν, x ∈ {x | ∀ a, κ x (D a ∩ τ a ⁻¹' (Prod.mk (φ x) ⁻¹' B)) = 0} := by
      refine ae_all_iff.2 fun a => ?_
      have mA : MeasurableSet {p : X × V | p.2 ∈ D a ∧ (φ p.1,τ a p.2) ∈ B} :=
        (measurable_snd (hD a)).inter (((hφ.comp measurable_fst).prodMk ((hτ a).comp measurable_snd)) hB)
      have h := (Measure.compProd_apply mA).symm.trans (h0 a)
      exact (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left mA)).1 h
    obtain ⟨N,hN,hNm,hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hG)
    have b2 : ∀ᵐ x ∂ν, ∀ᵐ x1 ∂q (m x), x1 ∈ G ∧ m x1 = m x := by
      have mP : MeasurableSet {p : M × X | p.2 ∉ N ∧ m p.2 = p.1} := (measurable_snd hNm.compl).inter (measurableSet_eq_fun (hm.comp measurable_snd) measurable_fst)
      have c1 : ∀ᵐ p ∂(ν.map m) ⊗ₘ q, p.2 ∉ N ∧ m p.2 = p.1 := by
        rw [hq]
        exact (ae_map_iff hpr.aemeasurable mP).2 ((measure_eq_zero_iff_ae_notMem.1 hN0).mono fun x hx => ⟨hx,rfl⟩)
      exact (ae_of_ae_map hm.aemeasurable (Measure.ae_ae_of_ae_compProd c1)).mono fun x hx => hx.mono fun x1 h => ⟨by_contra fun hc => h.1 (hN hc),h.2⟩
    have mI : Measurable fun f => (ι.comap loc hloc) f (Prod.mk f ⁻¹' B) := Kernel.measurable_kernel_prodMk_left hB
    rw [Measure.compProd_apply hB, lintegral_eq_zero_iff mI]
    refine (ae_map_iff hφ.aemeasurable (mI (measurableSet_singleton 0))).2 ?_
    filter_upwards [h1 _ b1, b2] with x c1 c2
    change ι (m x) (Prod.mk (φ x) ⁻¹' B) = 0
    refine (hι _ _ (mB _)).2 (c2.mono fun x1 h => (hσ0 x1 _ (mB _)).2 ?_)
    exact c1 x1 h.1 h.2 _ (mB _) fun x' hx' e a => by
      have := hx' a
      rwa [e] at this

end CriticalFK.P1767
#print axioms CriticalFK.P1767.local_kernel
