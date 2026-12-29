import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Composition.Prod

/-! Universe-polymorphic version of the proved coupling-lifting lemma
`MoT.S06P6.exists_glue` (public source `MoT/S06P6A.lean`). The proof is the
same disintegration construction, retained here because that declaration is
restricted to universe zero whereas our compact spaces are universe-polymorphic.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.F13

/-- **Gluing.** A coupling of two images comes from a coupling. -/
theorem lift_coupling {X Y G : Type*} [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
    [MeasurableSpace G] [StandardBorelSpace G] {P : Measure X} {R : Measure Y} [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    {g : X → G} {h : Y → G} (mg : Measurable g) (mh : Measurable h) {l : Measure (G × G)} [IsProbabilityMeasure l]
    (h1 : l.map Prod.fst = P.map g) (h2 : l.map Prod.snd = R.map h) :
    ∃ q : Measure (X × Y), IsProbabilityMeasure q ∧ q.map Prod.fst = P ∧ q.map Prod.snd = R ∧ q.map (Prod.map g h) = l := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure P
  have : Nonempty Y := nonempty_of_isProbabilityMeasure R
  let K₁ := condDistrib id g P
  let K₂ := condDistrib id h R
  let Θ : Kernel (G × G) (X × Y) := (K₁.comap Prod.fst measurable_fst) ×ₖ (K₂.comap Prod.snd measurable_snd)
  set J := l ⊗ₘ Θ with hJ
  have eΘ : ∀ u, Θ u = (K₁ u.1).prod (K₂ u.2) := fun u => by
    show ((K₁.comap Prod.fst measurable_fst) ×ₖ (K₂.comap Prod.snd measurable_snd)) u = _
    rw [Kernel.prod_apply, Kernel.comap_apply, Kernel.comap_apply]
  have m1 : Measurable fun p : (G × G) × (X × Y) => (p.1.1, p.2.1) := measurable_fst.fst.prodMk measurable_snd.fst
  have m2 : Measurable fun p : (G × G) × (X × Y) => (p.1.2, p.2.2) := measurable_fst.snd.prodMk measurable_snd.snd
  have c1 : J.map (fun p => (p.1.1, p.2.1)) = P.map fun x => (g x, x) := by
    rw [show (P.map fun x => (g x, x)) = (P.map g) ⊗ₘ K₁ from (compProd_map_condDistrib mg.aemeasurable aemeasurable_id).symm, ← h1]
    refine Measure.ext_of_lintegral _ fun F mF => ?_
    have i1 : Measurable fun u => ∫⁻ x, F (u, x) ∂K₁ u := mF.lintegral_kernel_prod_right'
    have mFm : Measurable fun p : (G × G) × (X × Y) => F (p.1.1, p.2.1) := mF.comp m1
    rw [lintegral_map mF m1, hJ, Measure.lintegral_compProd mFm, Measure.lintegral_compProd mF, lintegral_map i1 measurable_fst]
    refine lintegral_congr fun u => ?_
    have mF' : Measurable fun x => F (u.1, x) := mF.comp measurable_prodMk_left
    rw [eΘ, ← lintegral_map (f := fun x => F (u.1, x)) (g := Prod.fst) mF' measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
  have c2 : J.map (fun p => (p.1.2, p.2.2)) = R.map fun x => (h x, x) := by
    rw [show (R.map fun x => (h x, x)) = (R.map h) ⊗ₘ K₂ from (compProd_map_condDistrib mh.aemeasurable aemeasurable_id).symm, ← h2]
    refine Measure.ext_of_lintegral _ fun F mF => ?_
    have i1 : Measurable fun u => ∫⁻ x, F (u, x) ∂K₂ u := mF.lintegral_kernel_prod_right'
    have mFm : Measurable fun p : (G × G) × (X × Y) => F (p.1.2, p.2.2) := mF.comp m2
    rw [lintegral_map mF m2, hJ, Measure.lintegral_compProd mFm, Measure.lintegral_compProd mF, lintegral_map i1 measurable_snd]
    refine lintegral_congr fun u => ?_
    have mF' : Measurable fun x => F (u.2, x) := mF.comp measurable_prodMk_left
    rw [eΘ, ← lintegral_map (f := fun x => F (u.2, x)) (g := Prod.snd) mF' measurable_snd, Measure.map_snd_prod, measure_univ, one_smul]
  have mg' : Measurable fun x => (g x, x) := mg.prodMk measurable_id
  have mh' : Measurable fun x => (h x, x) := mh.prodMk measurable_id
  have a1 : ∀ᵐ p ∂J, p.1.1 = g p.2.1 := by
    refine ae_of_ae_map m1.aemeasurable (p := fun q : G × X => q.1 = g q.2) ?_
    rw [c1]
    exact (ae_map_iff (mg.prodMk measurable_id).aemeasurable (measurableSet_eq_fun measurable_fst (mg.comp measurable_snd))).2
      (Eventually.of_forall fun _ => rfl)
  have a2 : ∀ᵐ p ∂J, p.1.2 = h p.2.2 := by
    refine ae_of_ae_map m2.aemeasurable (p := fun q : G × Y => q.1 = h q.2) ?_
    rw [c2]
    exact (ae_map_iff (mh.prodMk measurable_id).aemeasurable (measurableSet_eq_fun measurable_fst (mh.comp measurable_snd))).2
      (Eventually.of_forall fun _ => rfl)
  refine ⟨J.map Prod.snd, inferInstance, ?_, ?_, ?_⟩
  · have h3 := congrArg (Measure.map Prod.snd) c1
    rw [Measure.map_map measurable_snd m1, Measure.map_map measurable_snd mg'] at h3
    rw [Measure.map_map measurable_fst measurable_snd]
    exact h3.trans Measure.map_id
  · have h3 := congrArg (Measure.map Prod.snd) c2
    rw [Measure.map_map measurable_snd m2, Measure.map_map measurable_snd mh'] at h3
    rw [Measure.map_map measurable_snd measurable_snd]
    exact h3.trans Measure.map_id
  · rw [Measure.map_map (mg.prodMap mh) measurable_snd]
    have h3 : (Prod.map g h ∘ Prod.snd) =ᵐ[J] Prod.fst := by
      filter_upwards [a1, a2] with p h4 h5
      exact (Prod.ext h4 h5).symm
    rw [Measure.map_congr h3]
    exact Measure.fst_compProd l Θ


end CriticalFK.F13
